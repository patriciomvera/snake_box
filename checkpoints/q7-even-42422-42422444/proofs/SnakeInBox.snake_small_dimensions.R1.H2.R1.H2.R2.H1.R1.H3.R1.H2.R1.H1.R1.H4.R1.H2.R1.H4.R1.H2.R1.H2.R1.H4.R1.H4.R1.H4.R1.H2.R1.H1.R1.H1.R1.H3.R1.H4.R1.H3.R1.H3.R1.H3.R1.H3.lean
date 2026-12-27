import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s25991 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 3154436111) (lf 8855274920576303972398) (lf 3154436111) (lf 3154436111)) (node (lf 7583965263) (lf 1157560360137310318) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 9224471026222716846154) (lf 16846315731) (lf 16846315731))) (node (node (lf 2080514063) (lf 7527055287578597376016) (lf 2080514063) (lf 2080514063)) (node (lf 12416639143) (lf 9150539933640156676168) (lf 12416639143) (lf 12416639143)) (node (lf 5973401673) (lf 5682263785514463297550) (lf 5973401673) (lf 5973401673)) (lf 69827377979451)) (node (node (lf 14362787998) (lf 7895918118056491204636) (lf 14362787998) (lf 14362787998)) (node (lf 4228309023) (lf 725164211931660302) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 9076536755975767752724) (lf 6376087583) (lf 6376087583)) (lf 3408145)) (node (node (lf 270361) (lf 8043564129339985739806) (lf 270361) (lf 270361)) (node (lf 57729796874309) (lf 945846087204503585) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 8560036937906308562980) (lf 1925227) (lf 1925227)) (lf 3342661))) (node (node (node (lf 11342651525) (lf 3473789) (lf 11342651525) (lf 11342651525)) (node (lf 8781505959783715618958) (lf 9150548926545760272430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399313) (lf 6124985642184786214924) (lf 14027399313) (lf 14027399313)) (lf 136905641074869)) (node (node (lf 783713206245908618) (lf 9372026932528314974224) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825541145) (lf 9150666037728258162766) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 9224065669270903930894) (lf 16711884953) (lf 16711884953)) (lf 2072701)) (node (node (lf 87421711769739) (lf 6862972507520915324956) (lf 87421711769739) (lf 87421711769739)) (node (lf 516153) (lf 1107974028549603342) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 8781596016378737475604) (lf 17114587295) (lf 17114587295)) (lf 3375389)) (node (node (lf 98967590576260) (lf 9371783745845017919518) (lf 98967590576260) (lf 98967590576260)) (node (lf 1663051) (lf 945847192018108454) (lf 1663051) (lf 1663051)) (node (lf 16980467917) (lf 8781596025174830497828) (lf 16980467917) (lf 16980467917)) (lf 3440975))) (node (node (node (lf 13624270987) (lf 7526956208386795044880) (lf 13624270987) (lf 13624270987)) (node (lf 16174686381) (lf 9372080995515052818484) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 9076491715581447454732) (lf 64327135158341) (lf 64327135158341)) (lf 1684415537855774774)) (node (node (lf 11879456909) (lf 6420178589958019465240) (lf 11879456909) (lf 11879456909)) (node (lf 8254873627) (lf 88520082333708) (lf 8254873627) (lf 8254873627)) (node (lf 120410684874907) (lf 7453367389375915655182) (lf 120410684874907) (lf 120410684874907)) (lf 69827243663423)) (node (node (lf 33537051025429) (lf 8043618171436002656284) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105535) (lf 1098959680723755028) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 8781397861293667696666) (lf 1827025) (lf 1827025)) (lf 3408169)) (node (node (lf 11342766245) (lf 7600842277067709333544) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 1157552660737228868) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856700463) (lf 9224281855247157641254) (lf 62129856700463) (lf 62129856700463)) (lf 3440993))) (node (node (node (lf 86321394720901) (lf 6420178585559972954128) (lf 86321394720901) (lf 86321394720901)) (node (lf 11363716799950966136852) (lf 9298077849736501100602) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8117540287063797563540) (lf 7748515293456293724172) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 66528440393817)) (node (node (lf 117108525670533) (lf 9297996766251510611992) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107741) (lf 1157516373094875148) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 9003083042754686468110) (lf 8389369933) (lf 8389369933)) (lf 2105597)) (node (node (lf 8117414157133615939724) (lf 9372062967922403770396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178126521434181) (lf 1044923634571608090) (lf 178126521434181) (lf 178126521434181)) (node (lf 66528037642313) (lf 9224281848650087874586) (lf 66528037642313) (lf 66528037642313)) (lf 3424565)) (node (node (lf 163834346553388) (lf 7822203208151649861676) (lf 163834346553388) (lf 163834346553388)) (node (lf 61028197556239) (lf 1157562556744679498) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 8781596042767016542276) (lf 1974385) (lf 1974385)) (lf 3285391)))) (node (node (node (node (lf 1351813) (lf 3506553) (lf 1351813) (lf 1351813)) (node (lf 61026049777679) (lf 9150485876150976970798) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 1126035157578367094) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 9224416987425234813010) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154370575) (lf 9371765723749927010320) (lf 3154370575) (lf 3154370575)) (node (lf 1499303) (lf 9372026963314640552008) (lf 1499303) (lf 1499303)) (node (lf 8120901717) (lf 7748299121773691174926) (lf 8120901717) (lf 8120901717)) (lf 13946306041455445885018)) (node (node (lf 1261056277933719577) (lf 9297870667660967264284) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341855) (lf 1157516373229092878) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 7748380189865518874644) (lf 8523604047) (lf 8523604047)) (lf 3522833)) (node (node (lf 1319065) (lf 8043591150937750011934) (lf 1319065) (lf 1319065)) (node (lf 12101532535098593321028) (lf 1157555957124677668) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 8255266891) (lf 9224119724561060380708) (lf 8255266891) (lf 8255266891)) (lf 3457353))) (node (node (node (lf 13490135185) (lf 3383707) (lf 13490135185) (lf 13490135185)) (node (lf 7583703087) (lf 9371927869829187059758) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157846528083) (lf 8559955859918876213260) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9298276040563618382004)) (node (node (lf 927837191354310794) (lf 6198808653873847435288) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639145) (lf 9372026969911710318676) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905947) (lf 7748371179367729233934) (lf 52232909905947) (lf 52232909905947)) (lf 14020102025499227619388)) (node (node (lf 120407060603019) (lf 8043564128240474112028) (lf 120407060603019) (lf 120407060603019)) (node (lf 499761) (lf 738671705165406228) (lf 499761) (lf 499761)) (node (lf 778273) (lf 9224443974938138624020) (lf 778273) (lf 778273)) (lf 3522845)) (node (node (lf 3691323431) (lf 8043708244528061857822) (lf 3691323431) (lf 3691323431)) (node (lf 1486246157188972619) (lf 1071947978161569825) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16980517037) (lf 9003083054849314373668) (lf 16980517037) (lf 16980517037)) (lf 3227987))) (node (node (node (lf 24740957921293) (lf 8043465042451602014224) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550856885) (lf 9371864823832450269238) (lf 12550856885) (lf 12550856885)) (node (lf 64327135043605) (lf 8781388846397831544844) (lf 64327135043605) (lf 64327135043605)) (lf 140204444672215)) (node (node (lf 29139004497941) (lf 7526983234382605828120) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325083) (lf 134151224172660) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029675162) (lf 9002893891570336563214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138711701987074490430)) (node (node (lf 85837127663781805736280084) (lf 9371783744745506291740) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 738675003700289562) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 7453367395972985421850) (lf 1810641) (lf 1810641)) (lf 3522857)) (node (node (lf 12416524455) (lf 9371729708147047514152) (lf 12416524455) (lf 12416524455)) (node (lf 12249052440094493409292) (lf 1157560357318737988) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507192090831) (lf 9076743931454231822374) (lf 132507192090831) (lf 132507192090831)) (lf 3539297))) (node (node (node (lf 112710479126669) (lf 7526983229984559317008) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685058213) (lf 9298086856935755857978) (lf 12685058213) (lf 12685058213)) (node (lf 9003002018649834291348) (lf 9224254819355742208012) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 113643749955258445950943320)) (node (node (lf 954848893111279748) (lf 9371927857734559154200) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16980091067) (lf 909815644810723340) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 6051225691885624573972) (lf 14832853197) (lf 14832853197)) (lf 3252619)) (node (node (lf 52231030431771) (lf 6862963501421172195358) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747289221) (lf 1098966830100152346) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621361844068098120) (lf 9076743924857162055706) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3350935)) (node (node (lf 3288702989) (lf 8043735273822407524396) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 1098993766457311314) (lf 16040730831) (lf 16040730831)) (node (lf 111225898279995991730552880) (lf 9224444001326417690692) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3457393)))) (node (node (node (node (lf 13221601413) (lf 3244411) (lf 13221601413) (lf 13221601413)) (node (lf 105015105872015) (lf 8043708253324154880046) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 6124958620587021942796) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768852) (lf 9224480037820018114642) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 96216999387275) (lf 9371783738148436525072) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577454263) (lf 9371873843126332932172) (lf 16577454263) (lf 16577454263)) (node (lf 8120901657) (lf 6051225688587089690638) (lf 8120901657) (lf 8120901657)) (lf 140204713140467)) (node (node (lf 1269787) (lf 9371702679952213475356) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 909815644944941070) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 7453367392674450538516) (lf 14967070927) (lf 14967070927)) (lf 3408153)) (node (node (lf 160531650773029) (lf 7527109338470707314718) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646789) (lf 1157562554194542628) (lf 1646789) (lf 1646789)) (node (lf 2056427) (lf 9002893903664964468772) (lf 2056427) (lf 2056427)) (lf 3195211))) (node (node (node (lf 109961364504708) (lf 3539327) (lf 109961364504708) (lf 109961364504708)) (node (lf 7583703081) (lf 9372062977818008420398) (lf 7583703081) (lf 7583703081)) (node (lf 133605092925651) (lf 6051225687487578062860) (lf 133605092925651) (lf 133605092925651)) (lf 2023543)) (node (node (lf 10035389081661512728588) (lf 6862891440528599253016) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16711622837) (lf 9298239996915272777818) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 9224110705267177717774) (lf 50033349713947) (lf 50033349713947)) (lf 16980599029)) (node (node (lf 120409073868939) (lf 8043591149838238384156) (lf 120409073868939) (lf 120409073868939)) (node (lf 1056825) (lf 1157532866306408468) (lf 1056825) (lf 1056825)) (node (lf 729169) (lf 7453223280784909303834) (lf 729169) (lf 729169)) (lf 3490079)) (node (node (lf 12215189671) (lf 8855419026968287068190) (lf 12215189671) (lf 12215189671)) (node (lf 1053962173398221003) (lf 1098969579348983846) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 138554573144236) (lf 8560172046994641551398) (lf 138554573144236) (lf 138554573144236)) (lf 3424597))) (node (node (node (lf 1206988891270283277) (lf 6420169578360718196752) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12483739828) (lf 9298140897932261146678) (lf 12483739828) (lf 12483739828)) (node (lf 117112149942421) (lf 7453232280287582666764) (lf 117112149942421) (lf 117112149942421)) (lf 140204310421687)) (node (node (lf 1243039678521868309) (lf 8855148807692109463576) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094124077) (lf 725157614727577612) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 9002920913168100835342) (lf 1810525) (lf 1810525)) (lf 9445881521099197104318)) (node (node (lf 121506572230805) (lf 7822347314543632957468) (lf 121506572230805) (lf 121506572230805)) (node (lf 1450145) (lf 882790193923629082) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 9002893898167406329882) (lf 1777825) (lf 1777825)) (lf 3260715)) (node (node (lf 15637749925) (lf 9371846801737359360040) (lf 15637749925) (lf 15637749925)) (node (lf 14832738507) (lf 1157552661139882058) (lf 14832738507) (lf 14832738507)) (node (lf 140203773485263) (lf 9076897053841562697766) (lf 140203773485263) (lf 140203773485263)) (lf 3260771))) (node (node (node (lf 112711552835717) (lf 8043492064049366286352) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443154597) (lf 9150566947541339553850) (lf 16443154597) (lf 16443154597)) (node (lf 1540295950055702615) (lf 9076707888363561631756) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 136905775554793)) (node (node (lf 12282224793) (lf 6346391615862070296604) (lf 12282224793) (lf 12282224793)) (node (lf 12684992669) (lf 1157540562351046668) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 9002704743684521541652) (lf 16980353237) (lf 16980353237)) (lf 3449251)) (node (node (lf 86441664369572614550798350) (lf 7895981169550786134046) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 116561655931012) (lf 1125984577425514522) (lf 116561655931012) (lf 116561655931012)) (node (lf 136905372803241) (lf 9076870025646728658970) (lf 136905372803241) (lf 136905372803241)) (lf 3473729)) (node (node (lf 11879686309) (lf 9372062976718496792620) (lf 11879686309) (lf 11879686309)) (node (lf 13893197967) (lf 1126015366369067090) (lf 13893197967) (lf 13893197967)) (node (lf 9445818464106941382832) (lf 8781596046065551425610) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3178869)))) (node (node (node (node (lf 319503) (lf 3375485) (lf 319503) (lf 319503)) (node (lf 855780697969049742) (lf 9371873826633658515502) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 8781289767206029213708) (lf 14027432137) (lf 14027432137)) (lf 139104664576181)) (node (node (lf 96217938911371) (lf 8043708236831480463376) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639543) (lf 9372062994310682837068) (lf 8120639543) (lf 8120639543)) (node (lf 14564368585) (lf 7748326143371455447054) (lf 14564368585) (lf 14564368585)) (lf 9372081034555501134010)) (node (node (lf 50031738740763) (lf 7822194192156302082076) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 1071945231530573838) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 8781559987581718446100) (lf 17114587351) (lf 17114587351)) (lf 3522841)) (node (node (lf 99517413499013) (lf 8043618172535514284062) (lf 99517413499013) (lf 99517413499013)) (node (lf 1908937) (lf 1157532867514368038) (lf 1908937) (lf 1908937)) (node (lf 16846250187) (lf 8781559996377811468324) (lf 16846250187) (lf 16846250187)) (lf 3342667))) (node (node (node (lf 9597722763) (lf 6346364587667236257808) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 8043681235024925491252) (lf 11879702673) (lf 11879702673)) (node (lf 133055538446547) (lf 7748326142271943819276) (lf 133055538446547) (lf 133055538446547)) (lf 69826975031351)) (node (node (lf 9731956877) (lf 8855139800492854706200) (lf 9731956877) (lf 9731956877)) (node (lf 67624059232283) (lf 9372081016405773746266) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961242) (lf 8781397854696597929998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345000124)) (node (node (lf 981886983818403978) (lf 7379535384781250838556) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564861) (lf 945844442366623764) (lf 1564861) (lf 1564861)) (node (lf 663585) (lf 9224110711864247484442) (lf 663585) (lf 663585)) (lf 3309861)) (node (node (lf 10920724719606218145828) (lf 9372026940224896368670) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1053962173398212746) (lf 1157562554328760358) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1957999) (lf 9224254833649393369126) (lf 1957999) (lf 1957999)) (lf 3490139))) (node (node (node (lf 112709673787531) (lf 8043483056850111528976) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 9372080996614564446262) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 9002758782482003574796) (lf 134705007206597) (lf 134705007206597)) (lf 1144050661371592886)) (node (node (lf 117108525703317) (lf 6420241640352802766872) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074909) (lf 1157506477490077708) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 9002956941965119864846) (lf 6241869853) (lf 6241869853)) (lf 1056893)) (node (node (lf 121508719730837) (lf 9150566931048665137180) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 1157536165243994138) (lf 1613893) (lf 1613893)) (node (lf 2900074) (lf 8560199061995336056858) (lf 2900074) (lf 2900074)) (lf 3457325)) (node (node (lf 3959808045) (lf 9372026945722454507560) (lf 3959808045) (lf 3959808045)) (node (lf 8117504253868195217548) (lf 1157559258209747018) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374702) (lf 9002920942854914785348) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3211625))) (node (node (node (lf 7527046280383705464964) (lf 7600833256674315042832) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 9372026955618059157562) (lf 1499191) (lf 1499191)) (node (lf 16577650899) (lf 9002956940865608237068) (lf 16577650899) (lf 16577650899)) (lf 9445854497302006923448)) (node (node (lf 12215107736) (lf 7379409283991684235292) (lf 12215107736) (lf 12215107736)) (node (lf 4228341807) (lf 1157559254048997388) (lf 4228341807) (lf 4228341807)) (node (lf 16980353181) (lf 7231862348601457147924) (lf 16980353181) (lf 16980353181)) (lf 3383707)) (node (node (lf 8191210140627843104910) (lf 6862972508620426952734) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1687752) (lf 747687708901818404) (lf 1687752) (lf 1687752)) (node (lf 136355549880488) (lf 9224480007033692536858) (lf 136355549880488) (lf 136355549880488)) (lf 3178821)) (node (node (lf 1433647) (lf 9150404811357684154414) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 1157559260223012968) (lf 16040714383) (lf 16040714383)) (node (lf 2007283) (lf 9224416983027188301898) (lf 2007283) (lf 2007283)) (lf 3211639))))) (node (node (node (node (node (lf 1130628) (lf 3424633) (lf 1130628) (lf 1130628)) (node (lf 7449468967) (lf 9297996778346138517550) (lf 7449468967) (lf 7449468967)) (node (lf 5436465169) (lf 1157562559160598638) (lf 5436465169) (lf 5436465169)) (node (lf 2056435) (lf 9224480033421971603530) (lf 2056435) (lf 2056435))) (node (node (lf 25840603766799) (lf 8043564121643404345360) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515703) (lf 9150566955237920948296) (lf 1515703) (lf 1515703)) (node (lf 8120901719) (lf 6051198666989325418510) (lf 8120901719) (lf 8120901719)) (lf 68727732002907)) (node (node (lf 1253401) (lf 8043492070646436053020) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 1157509776159227918) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 9224110708565712601108) (lf 6376054863) (lf 6376054863)) (lf 3440913)) (node (node (lf 270353) (lf 8855220868584682405918) (lf 270353) (lf 270353)) (node (lf 57730333745221) (lf 945846092506480676) (lf 57730333745221) (lf 57730333745221)) (node (lf 8255299691) (lf 8781397866791225835556) (lf 8255299691) (lf 8255299691)) (lf 3375433))) (node (node (node (lf 13490135173) (lf 3506557) (lf 13490135173) (lf 13490135173)) (node (lf 1071961176664227982) (lf 9371909855430677545006) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948497) (lf 7231790286609372577804) (lf 16174948497) (lf 16174948497)) (lf 139104664330421)) (node (node (lf 927828394321764490) (lf 9372062961325334003728) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639529) (lf 9298239990318203011150) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 6125057700878335901710) (lf 1794139) (lf 1794139)) (lf 68727732084829)) (node (node (lf 102815008792731) (lf 7527055294175667142684) (lf 102815008792731) (lf 102815008792731)) (node (lf 516145) (lf 1157560353694859278) (lf 516145) (lf 516145)) (node (lf 778333) (lf 9224317874148572020756) (lf 778333) (lf 778333)) (lf 3391773)) (node (node (lf 1368103) (lf 8043681222930297585694) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 945847189870624806) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980467885) (lf 9002956954059747770404) (lf 16980467885) (lf 16980467885)) (lf 3457359))) (node (node (node (lf 13624369291) (lf 7600743184681767469072) (lf 13624369291) (lf 13624369291)) (node (lf 11879653521) (lf 8043618185729653817398) (lf 11879653521) (lf 11879653521)) (node (lf 46734814781461) (lf 9224065668171392303116) (lf 46734814781461) (lf 46734814781461)) (lf 140204444672243)) (node (node (lf 14026940557) (lf 6641539518842936737816) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751533025091610) (lf 88521021857818) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003407790235) (lf 7748515294555805351950) (lf 138003407790235) (lf 138003407790235)) (lf 69826975227999)) (node (node (lf 51129237069845) (lf 8855274910680699322396) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548473) (lf 1157559254585868308) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 9002758790178584969242) (lf 2105567) (lf 2105567)) (lf 3424553)) (node (node (lf 128104447402149) (lf 7895990182247599030312) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 1157555959272161348) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 8560235097389424853030) (lf 69826438094895) (lf 69826438094895)) (lf 3473761))) (node (node (node (lf 95117487743109) (lf 6641539514444890226704) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593222676) (lf 9371864826031473524794) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406036) (lf 8560172032700990390284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528440393785)) (node (node (lf 117110136348821) (lf 9371783742546483036184) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107381) (lf 882782497342234636) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 9224443971639603740686) (lf 6241755165) (lf 6241755165)) (lf 2105593)) (node (node (lf 8117414157133615890572) (lf 9372080982320913285148) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 178126521466949) (lf 1157552657918656538) (lf 178126521466949) (lf 178126521466949)) (node (lf 66528037642281) (lf 8560235090792355086362) (lf 66528037642281) (lf 66528037642281)) (lf 3424567)) (node (node (lf 163834346553390) (lf 9371765739143089799212) (lf 163834346553390) (lf 163834346553390)) (node (lf 61029271330831) (lf 1157552661676752978) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129856913489) (lf 9002956971651933814852) (lf 62129856913489) (lf 62129856913489)) (lf 3309935)))) (node (node (node (node (lf 1613957) (lf 3539321) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122137102) (lf 9371846805035894243374) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965257) (lf 1157562559697469558) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 9003083080138081812562) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 7527109330774125920272) (lf 5301985295) (lf 5301985295)) (node (lf 16577388711) (lf 9298276015816687157320) (lf 16577388711) (lf 16577388711)) (node (lf 5973385241) (lf 8781316789903305113614) (lf 5973385241) (lf 5973385241)) (lf 13946306041455445884986)) (node (node (lf 10330573028833030774804) (lf 9371657643955939688476) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325111) (lf 882783596853862414) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 8781397857995132813332) (lf 6375989279) (lf 6375989279)) (lf 3178773)) (node (node (lf 1319057) (lf 6863008537417445982238) (lf 1319057) (lf 1319057)) (node (lf 14027399365) (lf 1098968476816801825) (lf 14027399365) (lf 14027399365)) (node (lf 1007723) (lf 7453367401470543560740) (lf 1007723) (lf 1007723)) (lf 3490121))) (node (node (node (lf 13490266257) (lf 3441023) (lf 13490266257) (lf 13490266257)) (node (lf 3288702993) (lf 9150666020136072118318) (lf 3288702993) (lf 3288702993)) (node (lf 185823237144659) (lf 8781316788803793485836) (lf 185823237144659) (lf 185823237144659)) (lf 1117027414004367540)) (node (node (lf 1187857) (lf 6346382606463792283672) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 9372081013107238862932) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195851) (lf 8781388847497343172622) (lf 67626341195851) (lf 67626341195851)) (lf 114852675792889672658288700)) (node (node (lf 102815008776331) (lf 8855220867485170778140) (lf 102815008776331) (lf 102815008776331)) (node (lf 499745) (lf 747686058761961492) (lf 499745) (lf 499745)) (node (lf 761945) (lf 9224470996535902896148) (lf 761945) (lf 761945)) (lf 3359007)) (node (node (lf 1324087980348211239) (lf 8043735266125826129950) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 113813212455051) (lf 1071947981584711718) (lf 113813212455051) (lf 113813212455051)) (node (lf 16174915757) (lf 9224443983734231646244) (lf 16174915757) (lf 16174915757)) (lf 3277139))) (node (node (node (lf 42333143965709) (lf 8855121781696298680336) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308953269) (lf 9371873831031705026614) (lf 16308953269) (lf 16308953269)) (node (lf 102762974726248130400632852) (lf 9002749775282748817420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204444672183)) (node (node (lf 46731190542357) (lf 7600770210677578252312) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845856923) (lf 141303753916449) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029609626) (lf 9224254820455253835790) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 140204578824383)) (node (node (lf 85837127663781805736280076) (lf 9371846795140289593372) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 738678859909857306) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 7748515301152875118618) (lf 2105565) (lf 2105565)) (lf 3162411)) (node (node (lf 128105521160359) (lf 9371765736944066543656) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027432139) (lf 1157562556342026308) (lf 14027432139) (lf 14027432139)) (node (lf 140203907735759) (lf 9224317884044176670758) (lf 140203907735759) (lf 140203907735759)) (lf 3162467))) (node (node (node (lf 112711552868493) (lf 7600770206279531741200) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058197) (lf 9371873833230728282170) (lf 12685058197) (lf 12685058197)) (node (lf 1761367) (lf 7748542315054057996300) (lf 1761367) (lf 1761367)) (lf 113643749955258445950812216)) (node (node (lf 954862087519273109) (lf 9372026936926361485336) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685058221) (lf 1157536164304470028) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 7231817312605183361044) (lf 16980353243) (lf 16980353243)) (lf 3285391)) (node (node (lf 10551816850933027127310) (lf 7379472335485979164702) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 116561924391109) (lf 1157559254988521498) (lf 116561924391109) (lf 116561924391109)) (node (lf 1621357445551554600) (lf 9224317877447106904090) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375425)) (node (node (lf 4094009381) (lf 8855419034664868462636) (lf 4094009381) (lf 4094009381)) (node (lf 14027448463) (lf 1157559258746617938) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161131920359472) (lf 9224471022924181962820) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3482023)))) (node (node (node (node (lf 11074183301) (lf 3277179) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 8855364992568851546158) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448521) (lf 7231763265011608305676) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768820) (lf 9224444021117626990696) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 113809185431691) (lf 9371846788543219826704) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577388711) (lf 9371900864724097204300) (lf 16577388711) (lf 16577388711)) (node (lf 14564384981) (lf 6125012664882062114830) (lf 14564384981) (lf 14564384981)) (lf 140204578857179)) (node (node (lf 32437673631771) (lf 6420241642551826022428) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 1157536164438687758) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 7748515297854340235284) (lf 17114587355) (lf 17114587355)) (lf 3424537)) (node (node (lf 160532187643941) (lf 7600896314765679738910) (lf 160532187643941) (lf 160532187643941)) (node (lf 15638077641) (lf 882796790993436705) (lf 15638077641) (lf 15638077641)) (node (lf 1925323) (lf 9076680879959936892964) (lf 1925323) (lf 1925323)) (lf 3244363))) (node (node (node (lf 109962438246532) (lf 5756068777307456864272) (lf 109962438246532) (lf 109962438246532)) (node (lf 7583703057) (lf 9372080992216517935150) (lf 7583703057) (lf 7583703057)) (node (lf 119861130461395) (lf 6125012663782550487052) (lf 119861130461395) (lf 119861130461395)) (lf 69827109511255)) (node (node (lf 82209907429036952849072140) (lf 7379400274593406222360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 9372026973210245202010) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 7231871352502177021966) (lf 67626072694811) (lf 67626072694811)) (lf 139105067245757)) (node (node (lf 837756402579759242) (lf 6863008536317934354460) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 401441) (lf 909808493555621908) (lf 401441) (lf 401441)) (node (lf 1056857) (lf 7748371185964799000602) (lf 1056857) (lf 1056857)) (lf 3178789)) (node (node (lf 12215238823) (lf 9150566932148176764958) (lf 12215238823) (lf 12215238823)) (node (lf 981897982156300426) (lf 1157559255793827878) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131957100478636) (lf 8781532975879558823974) (lf 131957100478636) (lf 131957100478636)) (lf 3539285))) (node (node (node (lf 1207006484530167821) (lf 6862891436130552741904) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16241836212) (lf 9371927874227233570870) (lf 16241836212) (lf 16241836212)) (node (lf 134704470319253) (lf 7748380185467472363532) (lf 134704470319253) (lf 134704470319253)) (lf 140204310192311)) (node (node (lf 1243039680132481045) (lf 9150296712871999160344) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094124061) (lf 639588121557712908) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 9224281842053018107918) (lf 6241869909) (lf 6241869909)) (lf 9445881518900173848766)) (node (node (lf 121506572230797) (lf 8043708243428550230044) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105521) (lf 909811792090505242) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 9076680874462378754074) (lf 2105553) (lf 2105553)) (lf 3309867)) (node (node (lf 15637815465) (lf 9371864816135868874792) (lf 15637815465) (lf 15637815465)) (node (lf 13758980237) (lf 1071967769371164705) (lf 13758980237) (lf 13758980237)) (node (lf 140203773485231) (lf 9224471006431507546150) (lf 140203773485231) (lf 140203773485231)) (lf 3309923))) (node (node (node (lf 112711552966797) (lf 9297870661063897497616) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443154581) (lf 9298140900131284402234) (lf 16443154581) (lf 16443154581)) (node (lf 1777879) (lf 9224281840953506480140) (lf 1777879) (lf 1777879)) (lf 9445854497302812360920)) (node (node (lf 14429708441) (lf 6420178592157042720796) (lf 14429708441) (lf 14429708441)) (node (lf 16980091053) (lf 1157552656979132428) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 9076491719979493965844) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 10551960982613844549646) (lf 8043555122140730982430) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 116561924366468) (lf 1125988427864424474) (lf 116561924366468) (lf 116561924366468)) (node (lf 132506789159081) (lf 9224443978236673507354) (lf 132506789159081) (lf 132506789159081)) (lf 3506497)) (node (node (lf 12684992677) (lf 9372080991117006307372) (lf 12684992677) (lf 12684992677)) (node (lf 131405532717199) (lf 1157562557281550418) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 9002956974950468698186) (lf 16577896691) (lf 16577896691)) (lf 3277173)))) (node (node (node (node (lf 10268844165) (lf 3391869) (lf 10268844165) (lf 10268844165)) (node (lf 1071961176731410598) (lf 9150539919346505515054) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948557) (lf 9002650696090946486284) (lf 16174948557) (lf 16174948557)) (lf 134706483601589)) (node (node (lf 113810124955787) (lf 8043735258429244735504) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639465) (lf 9372081008709192351820) (lf 3825639465) (lf 3825639465)) (node (lf 16711885013) (lf 8559982882616152113166) (lf 16711885013) (lf 16711885013)) (lf 9372081034554964132026)) (node (node (lf 1270046982769180699) (lf 8043555121041219354652) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325167) (lf 1157555955648282638) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 9002920916466635718676) (lf 14967038111) (lf 14967038111)) (lf 3244315)) (node (node (lf 810742502202318980) (lf 8855274911780210950174) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107132035269) (lf 909818394999078950) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980517099) (lf 9002920925262728740900) (lf 16980517099) (lf 16980517099)) (lf 3391821))) (node (node (node (lf 10403029131) (lf 6420151563962208682000) (lf 10403029131) (lf 10403029131)) (node (lf 16174686383) (lf 9371864822732938641460) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 8559982881516640485388) (lf 1744981) (lf 1744981)) (lf 1684415537923154006)) (node (node (lf 97316511015053) (lf 9371648634557661675544) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341787) (lf 9372063014101892137072) (lf 4228341787) (lf 4228341787)) (node (lf 138003542139083) (lf 9002758783581515202574) (lf 138003542139083) (lf 138003542139083)) (lf 2089087)) (node (node (lf 981886983952621706) (lf 7527109337371195686940) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564857) (lf 1157540562887917588) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 7231871359099246788634) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326245)) (node (node (lf 10920940896786848227366) (lf 9372080983420424912926) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1679437) (lf 1157536168062566468) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 7748542329347709157414) (lf 69826572574827) (lf 69826572574827)) (lf 3318163))) (node (node (node (lf 95118293049483) (lf 9371648630159615164432) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538661720085) (lf 8043681238323460374586) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330671253) (lf 9076545758776975998988) (lf 121510330671253) (lf 121510330671253)) (lf 1144050111280234678)) (node (node (lf 99516071190661) (lf 9371729699350954491928) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389107765) (lf 725164211797442572) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 9076743918260092289038) (lf 6241820749) (lf 6241820749)) (lf 1056889)) (node (node (lf 6936696433977169445004) (lf 9298140883638609985564) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734412161093) (lf 945840589646340122) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 8781559990880253329434) (lf 1990891) (lf 1990891)) (lf 3506477)) (node (node (lf 7181033517) (lf 9372062974519473537064) (lf 7181033517) (lf 7181033517)) (node (lf 1695823) (lf 1157560357721391178) (lf 1695823) (lf 1695823)) (node (lf 1080995317913600174) (lf 9076707919149887209540) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3309929))) (node (node (node (lf 7527046286980976582794) (lf 7822194185559232315408) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424767508519) (lf 9298276008120105762874) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827031) (lf 9076743917160580661260) (lf 1827031) (lf 1827031)) (lf 9445854496202495295672)) (node (node (lf 14362591384) (lf 7526983236581629083676) (lf 14362591384) (lf 14362591384)) (node (lf 4228341791) (lf 1125988426924900364) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 7748371182666264117268) (lf 6376087639) (lf 6376087639)) (lf 3244301)) (node (node (lf 1318945) (lf 7379481342685233922078) (lf 1318945) (lf 1318945)) (node (lf 1753288) (lf 882795691481792545) (lf 1753288) (lf 1753288)) (node (lf 131957033337000) (lf 7231871364596804927524) (lf 131957033337000) (lf 131957033337000)) (lf 3195205)) (node (node (lf 3288719399) (lf 9371765740242601426990) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297806) (lf 1157560359734657128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846348531) (lf 9003083075740035301450) (lf 16846348531) (lf 16846348531)) (lf 3252619))))) (node (node (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 7449600047) (lf 9371783754641110941742) (lf 7449600047) (lf 7449600047)) (node (lf 5436448841) (lf 1157560360539963508) (lf 5436448841) (lf 5436448841)) (node (lf 1990867) (lf 8781695129655400267858) (lf 1990867) (lf 1990867))) (node (node (lf 43432789811215) (lf 8855220860888101011472) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639143) (lf 9298140907827865796680) (lf 12416639143) (lf 12416639143)) (node (lf 5973401625) (lf 6124985643284297842702) (lf 5973401625) (lf 5973401625)) (lf 68727731871803)) (node (node (lf 1261038684137005076) (lf 8855148809891132719132) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 4228243487) (lf 738678859104550926) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 7231871355800711905300) (lf 8523604055) (lf 8523604055)) (lf 3457297)) (node (node (lf 1319071) (lf 9371729702649489375262) (lf 1319071) (lf 1319071)) (node (lf 1477229061658452036) (lf 1157552658589745188) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 7449960523) (lf 9002758795676143108132) (lf 7449960523) (lf 7449960523)) (lf 3408201))) (node (node (node (lf 13490266245) (lf 3539325) (lf 13490266245) (lf 13490266245)) (node (lf 3288719401) (lf 8855419035764380090414) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 7453151215494289850380) (lf 1728595) (lf 1728595)) (lf 1135043461982863572)) (node (node (lf 927837190414786698) (lf 9372080975723843518480) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639513) (lf 9372026966613175435342) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278171) (lf 7231862345302922264590) (lf 51133398278171) (lf 51133398278171)) (lf 68727732084797)) (node (node (lf 120407194837147) (lf 7600842270470639566876) (lf 120407194837147) (lf 120407194837147)) (node (lf 516129) (lf 1157562552718147598) (lf 516129) (lf 516129)) (node (lf 778329) (lf 8781695095570539806740) (lf 778329) (lf 778329)) (lf 3473693)) (node (node (lf 30239724216359) (lf 7600977379558972555294) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486246156383649867) (lf 1157540564095877158) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15772262573) (lf 9076743930354720194596) (lf 15772262573) (lf 15772262573)) (lf 3162451))) (node (node (node (lf 909811796654784651) (lf 7822104113566684741648) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16174686377) (lf 9371783759039157452854) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158293) (lf 6125057699778824273932) (lf 64327135158293) (lf 64327135158293)) (lf 136905775538391)) (node (node (lf 7674638256168252850316) (lf 6862900447727854010392) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107355) (lf 141302814277665) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956933029675210) (lf 8560172033800502018062) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457138711704186634616894)) (node (node (lf 33537051025421) (lf 9150422815860589019164) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548465) (lf 1157560354097512468) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 9076545766473557393434) (lf 1826977) (lf 1826977)) (lf 3457321)) (node (node (lf 11879653543) (lf 8855220874082240544808) (lf 11879653543) (lf 11879653543)) (node (lf 12249052440094493458500) (lf 1098986069003108385) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13503584177088541573166) (lf 8781596026274342125606) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3490145))) (node (node (node (lf 112709673787525) (lf 6862900443329807499280) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416622757) (lf 8043708259921224646714) (lf 12416622757) (lf 12416622757)) (node (lf 9002984002601856041108) (lf 8781532961585907662860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306077785)) (node (node (lf 117110136283269) (lf 9371864807339775852568) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107373) (lf 882794047046451212) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 9224470993237368012814) (lf 8389369885) (lf 8389369885)) (lf 2105585)) (node (node (lf 34636696870927) (lf 6862945487022662680606) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 1071945232335880218) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 8781596019677272358938) (lf 62129453998121) (lf 62129453998121)) (lf 3359035)) (node (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 12322920488879407095822) (lf 1157555960211685458) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 62129856913457) (lf 9224317900536851087428) (lf 62129856913457) (lf 62129856913457)) (lf 3408241)))) (node (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 97318524477583) (lf 9371864819434403758126) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416017) (lf 5460875833932270125068) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 9224444009022999085138) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 43433863667727) (lf 8043618164838932889616) (lf 43433863667727) (lf 43433863667727)) (node (lf 2023607) (lf 9372062992111659581512) (lf 2023607) (lf 2023607)) (node (lf 8120901705) (lf 9002677718788222386190) (lf 8120901705) (lf 8120901705)) (lf 13946297033705294348346)) (node (node (lf 1253525) (lf 6862945485923151052828) (lf 1253525) (lf 1253525)) (node (lf 12819325103) (lf 882794047180668942) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 9002758786880050085908) (lf 8523603999) (lf 8523603999)) (lf 3277077)) (node (node (lf 1351717) (lf 8043600158137004769310) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 1157559255659610148) (lf 14564270277) (lf 14564270277)) (node (lf 876619) (lf 7748515306650433257508) (lf 876619) (lf 876619)) (lf 3539273))) (node (node (node (lf 13490266265) (lf 3473791) (lf 13490266265) (lf 13490266265)) (node (lf 7583703085) (lf 9298239972726016966702) (lf 7583703085) (lf 7583703085)) (node (lf 185823505580115) (lf 9002677717688710758412) (lf 185823505580115) (lf 185823505580115)) (lf 1135041812513849524)) (node (node (lf 26939175854093) (lf 6420169582758764707864) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622839) (lf 9372026971011221946454) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195803) (lf 9002749776382260445198) (lf 67626341195803) (lf 67626341195803)) (lf 14020102025499227422780)) (node (node (lf 120407194820747) (lf 9371729701549977747484) (lf 120407194820747) (lf 120407194820747)) (node (lf 466993) (lf 1157516373631746068) (lf 466993) (lf 466993)) (node (lf 761937) (lf 6125057707475405668378) (lf 761937) (lf 761937)) (lf 3408159)) (node (node (lf 100617059377319) (lf 9150539910550412492830) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410282221707) (lf 1071947979437228070) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980222125) (lf 7453367402570055188518) (lf 16980222125) (lf 16980222125)) (lf 3293523))) (node (node (node (lf 42334217707533) (lf 9297843639466133225488) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308986037) (lf 9150539923744552026166) (lf 16308986037) (lf 16308986037)) (node (lf 102762974726248130400518164) (lf 9224110704167666089996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905775308983)) (node (node (lf 46732801155093) (lf 7822131139562495524888) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004373065261210) (lf 137449759055994) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224362949183415074970) (lf 7748542316153569624078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 9445881521099734106334)) (node (node (lf 85837127663781805736230924) (lf 8043699236229295472668) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 747686059164614682) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 8560172040397571784730) (lf 1810593) (lf 1810593)) (lf 3195179)) (node (node (lf 15637749927) (lf 8043618178033072422952) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849541) (lf 945866977925742625) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735727) (lf 9003083055948826001446) (lf 140203907735727) (lf 140203907735727)) (lf 3195235))) (node (node (node (lf 95118293049477) (lf 7822131135164449013776) (lf 95118293049477) (lf 95118293049477)) (node (lf 16443220149) (lf 8043735281518988918842) (lf 16443220149) (lf 16443220149)) (node (lf 65426915254355) (lf 8781559983183671934988) (lf 65426915254355) (lf 65426915254355)) (lf 113643749955258445145505848)) (node (node (lf 954862087250813060) (lf 9372080980121890029592) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685058205) (lf 945832893064945676) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 7453178241490100633620) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 10551960966121102983182) (lf 7527046288075924013086) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 954875284611965060) (lf 1107974029354909722) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1621361843598065704) (lf 8781695098869074690074) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408193)) (node (node (lf 3020201997) (lf 9371927868729675431980) (lf 3020201997) (lf 3020201997)) (node (lf 14966972619) (lf 1157560358258262098) (lf 14966972619) (lf 14966972619)) (node (lf 16175194345) (lf 9224480030123436720196) (lf 16175194345) (lf 16175194345)) (lf 3506545)))) (node (node (node (node (lf 13221666949) (lf 3309947) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 9150512897748741242926) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948559) (lf 7453124193896525578252) (lf 16174948559) (lf 16174948559)) (node (lf 1675405039931916340) (lf 9224480056511715786868) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113810124972175) (lf 7600977371862391160848) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655861) (lf 9371927886321861476428) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 7231817309306648477710) (lf 14564384969) (lf 14564384969)) (lf 140204578791611)) (node (node (lf 50029859676187) (lf 6862963500321660567580) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 945844441963970574) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 9224254823753788719124) (lf 14967070879) (lf 14967070879)) (lf 3473689)) (node (node (lf 160532187676709) (lf 7822257243650597011486) (lf 160532187676709) (lf 160532187676709)) (node (lf 15638143177) (lf 882796797234806822) (lf 15638143177) (lf 15638143177)) (node (lf 16846282987) (lf 9224254832549881741348) (lf 16846282987) (lf 16846282987)) (lf 3260747))) (node (node (node (lf 109962438312068) (lf 5829855753602429288464) (lf 109962438312068) (lf 109962438312068)) (node (lf 11879702701) (lf 9371765743541136310324) (lf 11879702701) (lf 11879702701)) (node (lf 133055269994707) (lf 7231817308207136849932) (lf 133055269994707) (lf 133055269994707)) (lf 69827109511223)) (node (node (lf 10035389090458612408334) (lf 7600761203478323494936) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1531963) (lf 9298276025712291807322) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 7453232281387094294542) (lf 67626072629275) (lf 67626072629275)) (lf 16980598973)) (node (node (lf 981871590655615114) (lf 8043600157037493141532) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1056817) (lf 1157536164841340948) (lf 1056817) (lf 1056817)) (node (lf 729121) (lf 8781388854094412939290) (lf 729121) (lf 729121)) (lf 3227941)) (node (node (lf 1384489) (lf 9298140884738121613342) (lf 1384489) (lf 1384489)) (node (lf 1053955576194228362) (lf 1157560355305472038) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 138554170245292) (lf 9002893904764476096550) (lf 138554170245292) (lf 138554170245292)) (lf 3359063))) (node (node (node (lf 86321394720907) (lf 7600761199080276983824) (lf 86321394720907) (lf 86321394720907)) (node (lf 16241868980) (lf 9372026953419035902006) (lf 16241868980) (lf 16241868980)) (node (lf 134704738771141) (lf 8560036924712169029644) (lf 134704738771141) (lf 134704738771141)) (lf 1144050661371822294)) (node (node (lf 1243039680132513813) (lf 9297870665461944008728) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107771) (lf 1157503178955145228) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 8560235084195285319694) (lf 6241869901) (lf 6241869901)) (lf 2105473)) (node (node (lf 121508719730843) (lf 8043735265026314502172) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105505) (lf 909815645750247450) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 9224254827052323602458) (lf 1712289) (lf 1712289)) (lf 3326251)) (node (node (lf 15637881001) (lf 9298140890235679752232) (lf 15637881001) (lf 15637881001)) (node (lf 13758931085) (lf 1157555959674814538) (lf 13758931085) (lf 13758931085)) (node (lf 140203773255855) (lf 7748542345840383574084) (lf 140203773255855) (lf 140203773255855)) (lf 3342691))) (node (node (node (lf 6346382602072256233604) (lf 6420241635954756255760) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973625493) (lf 9371927876426256826426) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650899) (lf 8560235083095773691916) (lf 16577650899) (lf 16577650899)) (lf 9445854497302812360888)) (node (node (lf 14429905049) (lf 6641539521041959993372) (lf 14429905049) (lf 14429905049)) (node (lf 16980091037) (lf 1157555955514064908) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 9224065672569438814228) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 10671579279) (lf 9297933719155262193694) (lf 10671579279) (lf 10671579279)) (node (lf 14430101705) (lf 1125984577896005658) (lf 14430101705) (lf 14430101705)) (node (lf 136904835670185) (lf 9076897047244492931098) (lf 136904835670185) (lf 136904835670185)) (lf 3522881)) (node (node (lf 11611185293) (lf 9371756733043346669614) (lf 11611185293) (lf 11611185293)) (node (lf 16040845519) (lf 1071984262045827105) (lf 16040845519) (lf 16040845519)) (node (lf 16846332147) (lf 9076743951245441122378) (lf 16846332147) (lf 16846332147)) (lf 3309941)))) (node (node (node (node (lf 11342585989) (lf 3416479) (lf 11342585989) (lf 11342585989)) (node (lf 1071953480082833550) (lf 9371900848231422787630) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432081) (lf 9076437672385918910476) (lf 14027432081) (lf 14027432081)) (lf 139104933028053)) (node (node (lf 113811198697611) (lf 9298140877041540218896) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825639449) (lf 9298140911126400680014) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 9002704740385986658318) (lf 14564368537) (lf 14564368537)) (lf 9298289549712696230074)) (node (node (lf 1270064576834273307) (lf 9297933718055750565916) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325151) (lf 1098966829294845966) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 9076707892761608142868) (lf 17114587343) (lf 17114587343)) (lf 3293467)) (node (node (lf 94569275629700) (lf 9150422816960100646942) (lf 94569275629700) (lf 94569275629700)) (node (lf 14564270277) (lf 1157536166049300518) (lf 14564270277) (lf 14564270277)) (node (lf 16175161549) (lf 9076707901557701165092) (lf 16175161549) (lf 16175161549)) (lf 3457357))) (node (node (node (lf 13624254603) (lf 6641512492847125954576) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 9371927873127721943092) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369429) (lf 8781343810401557757964) (lf 48933972369429) (lf 48933972369429)) (lf 1684415537923153974)) (node (node (lf 11879456911) (lf 6198817661073102192664) (lf 11879456911) (lf 11879456911)) (node (lf 8254906427) (lf 9372081028500401651824) (lf 8254906427) (lf 8254906427)) (node (lf 121510733373595) (lf 9076545759876487626766) (lf 121510733373595) (lf 121510733373595)) (lf 69827243729007)) (node (node (lf 1286173) (lf 7600896313666168111132) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 1157552657516003348) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 7453232287984164061210) (lf 1827037) (lf 1827037)) (lf 3211559)) (node (node (lf 10920940896786848227364) (lf 6715398561528040243240) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 44535388921925) (lf 945863679390810145) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574799) (lf 8781559997477323096102) (lf 69826572574799) (lf 69826572574799)) (lf 3375457))) (node (node (node (lf 112710479093899) (lf 6198817656675055681552) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325524299797) (lf 9150485882748046737466) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470204565) (lf 9224119711366920847372) (lf 134704470204565) (lf 134704470204565)) (lf 2039929)) (node (node (lf 117110136316053) (lf 9371765728147973521432) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009373) (lf 1157509776025010188) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 9224317870850037137422) (lf 8389369941) (lf 8389369941)) (lf 1056881)) (node (node (lf 8117288054694580748428) (lf 9371927859933582409756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459212463857270853) (lf 945844442769276954) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1982698) (lf 9002920919765170602010) (lf 1982698) (lf 1982698)) (lf 3359023)) (node (node (lf 1342130966965370924) (lf 9372080988917983051816) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 61028331806795) (lf 1126010965704917025) (lf 61028331806795) (lf 61028331806795)) (node (lf 1144046262788145326) (lf 9224281871739832057924) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3211631))) (node (node (node (lf 7527046286980976582788) (lf 9371720687753653223440) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65425170161703) (lf 9372062984415078187066) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023639) (lf 9224317869750525509644) (lf 2023639) (lf 2023639)) (lf 2056315)) (node (node (lf 14362787992) (lf 7600770212876601507868) (lf 14362787992) (lf 14362787992)) (node (lf 8523341883) (lf 1157562552583929868) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 8781388850795878055956) (lf 6376087631) (lf 6376087631)) (lf 3326221)) (node (node (lf 270367) (lf 7527055295275178770462) (lf 270367) (lf 270367)) (node (lf 1753294) (lf 1157532867380150308) (lf 1753294) (lf 1753294)) (node (lf 136355079848104) (lf 7453232293481722200100) (lf 136355079848104) (lf 136355079848104)) (lf 3260741)) (node (node (lf 7449485359) (lf 7600896323561772761134) (lf 7449485359) (lf 7449485359)) (node (lf 5436465229) (lf 1157562558757945448) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 9224444004624952574026) (lf 16577880275) (lf 16577880275)) (lf 3277175))))) (node (node (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 7449468943) (lf 8855337970971087274030) (lf 7449468943) (lf 7449468943)) (node (lf 7583965261) (lf 1157562559563251828) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 9003056058540317540434) (lf 2007157) (lf 2007157))) (node (node (lf 43433863553039) (lf 9297942718657935556624) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564855) (lf 9371927884122838220872) (lf 1564855) (lf 1564855)) (node (lf 5973385289) (lf 7231790287708884205582) (lf 5973385289) (lf 5973385289)) (lf 69827243499579)) (node (node (lf 10330573028833030774804) (lf 9150296715071022415900) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341871) (lf 747686058359308302) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 7453232284685629177876) (lf 6376054815) (lf 6376054815)) (lf 3490065)) (node (node (lf 1319069) (lf 6862999530218191224862) (lf 1319069) (lf 1319069)) (node (lf 1477237858288402505) (lf 1071946878649925665) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 909419) (lf 9076545771971115532324) (lf 909419) (lf 909419)) (lf 3424585))) (node (node (node (lf 11342651537) (lf 3359103) (lf 11342651537) (lf 11342651537)) (node (lf 3288719377) (lf 9298140893534214635566) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 7748299120674179547148) (lf 50033618231379) (lf 50033618231379)) (lf 1135043461982863540)) (node (node (lf 927837191354318991) (lf 5829873772398985314328) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639157) (lf 9372062995410194464846) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978123) (lf 7453223274187839537166) (lf 67626206978123) (lf 67626206978123)) (lf 14020102025499227619420)) (node (node (lf 102814874558603) (lf 7822203199355556839452) (lf 102814874558603) (lf 102814874558603)) (node (lf 499769) (lf 725164212334313492) (lf 499769) (lf 499769)) (node (lf 778321) (lf 9003083046053221351444) (lf 778321) (lf 778321)) (lf 3490077)) (node (node (lf 3154452519) (lf 8043699237328807100446) (lf 3154452519) (lf 3154452519)) (node (lf 1486246157188956235) (lf 1157552658723962918) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16980517069) (lf 9224317882944665042980) (lf 16980517069) (lf 16980517069)) (lf 3195219))) (node (node (node (lf 1155085) (lf 7895891089861657165840) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 9371846809433940754486) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 7748371178268217606156) (lf 48933972254741) (lf 48933972254741)) (lf 136905775538359)) (node (node (lf 1220629) (lf 7379409281792660979736) (lf 1220629) (lf 1220629)) (node (lf 16845873339) (lf 141303619682337) (lf 16845873339) (lf 16845873339)) (node (lf 8191345281055680184474) (lf 8781532962685419290638) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 115457138711704186097745982)) (node (node (lf 51129237069837) (lf 9297996768450533867548) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548449) (lf 1125988427461771284) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 9224119719063502241818) (lf 1810649) (lf 1810649)) (lf 3506473)) (node (node (lf 128104984289447) (lf 9150368779262130241576) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249052440094493458444) (lf 1157559257807093828) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13503584176538449985582) (lf 9002956955159259398182) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 7379409277394614468624) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443187381) (lf 8855364999165921312826) (lf 16443187381) (lf 16443187381)) (node (lf 9003002017000365523092) (lf 9002893890470824935436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528306077753)) (node (node (lf 810733705035423876) (lf 9298140881439586730008) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12685107357) (lf 1157532865769537548) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 9224480000436622770190) (lf 14832853205) (lf 14832853205)) (lf 3187075)) (node (node (lf 52228882915343) (lf 8043537107742221467678) (lf 52228882915343) (lf 52228882915343)) (node (lf 112713432342661) (lf 1157555956453589018) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500509225) (lf 9002956948562189631514) (lf 66527500509225) (lf 66527500509225)) (lf 3391803)) (node (node (lf 3288703013) (lf 9371783753541599313964) (lf 3288703013) (lf 3288703013)) (node (lf 14027448523) (lf 1098993765584617505) (lf 14027448523) (lf 14027448523)) (node (lf 13577380161132323012656) (lf 9224416979728653418564) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3441009)))) (node (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221927) (lf 7822347324439237607470) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965201) (lf 5682236762817187397644) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 9224471030620763357266) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87420906365067) (lf 9297996761853464100880) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819292327) (lf 9372081006510169096264) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 9224038647673139658766) (lf 5973286937) (lf 5973286937)) (lf 13946306040904549089338)) (node (node (lf 1777817) (lf 8043537106642709839900) (lf 1777817) (lf 1777817)) (node (lf 12819325087) (lf 1157532865903755278) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 9224119715764967358484) (lf 14967070935) (lf 14967070935)) (lf 3326229)) (node (node (lf 29140078370853) (lf 7379535385880762466334) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 1125990077601628196) (lf 15638012101) (lf 15638012101)) (node (lf 1958123) (lf 8781532974780047196196) (lf 1958123) (lf 1958123)) (lf 3162443))) (node (node (node (lf 92369178460292) (lf 3506559) (lf 92369178460292) (lf 92369178460292)) (node (lf 3288670225) (lf 9372026949020989390894) (lf 3288670225) (lf 3288670225)) (node (lf 185823505596499) (lf 9224038646573628030988) (lf 185823505596499) (lf 185823505596499)) (lf 1135043461982617780)) (node (node (lf 44531361898509) (lf 6641530511643681980440) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416622761) (lf 9372081014206750490710) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 9076536752677232869390) (lf 67626072694859) (lf 67626072694859)) (lf 14020102025498824769596)) (node (node (lf 120409073901723) (lf 6862999529118679597084) (lf 120409073901723) (lf 120409073901723)) (node (lf 466977) (lf 882786895388745748) (lf 466977) (lf 466977)) (node (lf 761889) (lf 7231862351899992031258) (lf 761889) (lf 761889)) (lf 3440927)) (node (node (lf 11678318759) (lf 8043744273325080887326) (lf 11678318759) (lf 11678318759)) (node (lf 129206375243915) (lf 1157555957258895398) (lf 129206375243915) (lf 129206375243915)) (node (lf 138554573144268) (lf 7748515307749944885286) (lf 138554573144268) (lf 138554573144268)) (lf 3342675))) (node (node (node (lf 42334217805837) (lf 5829873768000938803216) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308986039) (lf 9371900852629469298742) (lf 16308986039) (lf 16308986039)) (node (lf 134704470319301) (lf 7231871351402665394188) (lf 134704470319301) (lf 134704470319301)) (lf 140204310421719)) (node (node (lf 46732801187861) (lf 8043492068447412797464) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 639588115115261964) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956382669815962) (lf 8781559984283183562766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445881521099733975230)) (node (node (lf 86322065875085) (lf 9371864809538799108124) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105529) (lf 1157516374034399258) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 8781532969282489057306) (lf 2105561) (lf 2105561)) (lf 3244331)) (node (node (lf 11879653541) (lf 9297996775047603634216) (lf 11879653541) (lf 11879653541)) (node (lf 13758980293) (lf 1157540566511796298) (lf 13758980293) (lf 13758980293)) (node (lf 132507191861423) (lf 9224443984833743274022) (lf 132507191861423) (lf 132507191861423)) (lf 3228003))) (node (node (node (lf 112710479093893) (lf 7895918111459421437968) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148056213) (lf 8855419042361449857082) (lf 12148056213) (lf 12148056213)) (node (lf 65427317907539) (lf 9002920912068589207564) (lf 65427317907539) (lf 65427317907539)) (lf 113643749955257345633878072)) (node (node (lf 954862087519248516) (lf 6198817663272125448220) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16980091061) (lf 945844441829752844) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 7748326146669990330388) (lf 14832804045) (lf 14832804045)) (lf 3416479)) (node (node (lf 10551960982613844549658) (lf 7822194193255813709854) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 112163609419908) (lf 1157560354500165658) (lf 112163609419908) (lf 112163609419908)) (node (lf 136905372803273) (lf 9224416956638909235226) (lf 136905372803273) (lf 136905372803273)) (lf 3440961)) (node (node (lf 11068316686594672459788) (lf 9372026947921477763116) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040714443) (lf 1126015363751493665) (lf 16040714443) (lf 16040714443)) (node (lf 16175194289) (lf 8560235117180634153034) (lf 16175194289) (lf 16175194289)) (lf 3539313)))) (node (node (node (node (lf 13221798021) (lf 3342715) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 9298086850338686091310) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448465) (lf 7748272099076415275020) (lf 14027448465) (lf 14027448465)) (lf 1675407238955171892)) (node (node (lf 113811198713999) (lf 9371864802941729341456) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 9372026965513663807564) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 7453178238191565750286) (lf 16711885015) (lf 16711885015)) (lf 9372081034555501134042)) (node (node (lf 50031738724379) (lf 7527046286976412385308) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 1157552657113350158) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 7748542319452104507412) (lf 14967038159) (lf 14967038159)) (lf 3490073)) (node (node (lf 99517413531813) (lf 7896044219945569435678) (lf 99517413531813) (lf 99517413531813)) (node (lf 1777865) (lf 882796795087323174) (lf 1777865) (lf 1777865)) (node (lf 16040943819) (lf 7748542328248197529636) (lf 16040943819) (lf 16040943819)) (lf 3293515))) (node (node (node (lf 109962438312080) (lf 6198790635077291409424) (lf 109962438312080) (lf 109962438312080)) (node (lf 11879702697) (lf 8043618184630142189620) (lf 11879702697) (lf 11879702697)) (node (lf 133055538430163) (lf 7453178237092054122508) (lf 133055538430163) (lf 133055538430163)) (lf 66528440148023)) (node (node (lf 10035389090458612408332) (lf 8043483061248158040088) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8254890043) (lf 9372063002007264231514) (lf 8254890043) (lf 8254890043)) (node (lf 104576584825608357357961290) (lf 7748380186566983991310) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16980549821)) (node (node (lf 981886983952629915) (lf 9371765730346996776988) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 945837291111456788) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056849) (lf 9002749782979330211866) (lf 1056849) (lf 1056849)) (lf 3260709)) (node (node (lf 57727112241189) (lf 9371927861033094037534) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173263995018) (lf 1125991177113255974) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 138554572898476) (lf 9076680881059448520742) (lf 138554572898476) (lf 138554572898476)) (lf 3359067))) (node (node (node (lf 95117487743115) (lf 7895909104260166680592) (lf 95117487743115) (lf 95117487743115)) (node (lf 16241868982) (lf 9372062982216054931510) (lf 16241868982) (lf 16241868982)) (node (lf 119311307415701) (lf 8781397853597086302220) (lf 119311307415701) (lf 119311307415701)) (lf 1144050661371822262)) (node (node (lf 99516339658901) (lf 9371657641756916432920) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074925) (lf 725160913262510092) (lf 4094074925) (lf 4094074925)) (node (lf 8389369947) (lf 8781596013080202592270) (lf 8389369947) (lf 8389369947)) (lf 1056895)) (node (node (lf 103914386137229) (lf 8855419025868775440412) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445588753034933305504) (lf 909811795781828634) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9445732885817342951584) (lf 7748542322750639390746) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391789)) (node (node (lf 8560118009301034123428) (lf 9150666016837537234984) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832738445) (lf 1098989367538040865) (lf 14832738445) (lf 14832738445)) (node (lf 1144046262788374734) (lf 8781560013969997512772) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3178857))) (node (node (node (lf 7526974222789667537028) (lf 7527046280379342618640) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424645268) (lf 9298239979323086733370) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761491) (lf 8781596011980690964492) (lf 1761491) (lf 1761491)) (lf 9445854497302812229816)) (node (node (lf 14429905055) (lf 6862900449926877265948) (lf 14429905055) (lf 14429905055)) (node (lf 4228341815) (lf 1098966829160628236) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 6125057704176870785044) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 105014032031887) (lf 9371720695450234617886) (lf 105014032031887) (lf 105014032031887)) (node (lf 14362984648) (lf 1157562553523453978) (lf 14362984648) (lf 14362984648)) (node (lf 136355549880520) (lf 9224470999834437779482) (lf 136355549880520) (lf 136355549880520)) (lf 3547567)) (node (node (lf 846773498580074636) (lf 7896026214343152943150) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972559) (lf 1157555961688080488) (lf 14966972559) (lf 14966972559)) (node (lf 16443662547) (lf 9224317903835385970762) (lf 16443662547) (lf 16443662547)) (lf 3342709)))) (node (node (node (node (lf 13490069637) (lf 3441021) (lf 13490069637) (lf 13490069637)) (node (lf 1071961176731410574) (lf 8855401021365870575662) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948553) (lf 9224011624975863758860) (lf 16174948553) (lf 16174948553)) (lf 139104933028021)) (node (node (lf 113811198828687) (lf 9371927853336512643088) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639541) (lf 9371927887421373104206) (lf 8120639541) (lf 8120639541)) (node (lf 16711885001) (lf 9076491716680959082510) (lf 16711885001) (lf 16711885001)) (lf 9372076526007534436538)) (node (node (lf 1270064576834289691) (lf 9371720694350722990108) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 516157) (lf 1157559254183215118) (lf 516157) (lf 516157)) (node (lf 14966972575) (lf 9224281845351552991252) (lf 14966972575) (lf 14966972575)) (lf 3326235)) (node (node (lf 98967322140804) (lf 9297996769550045495326) (lf 98967322140804) (lf 98967322140804)) (node (lf 15638012101) (lf 945847186716147745) (lf 15638012101) (lf 15638012101)) (node (lf 16175161517) (lf 9224281854147646013476) (lf 16175161517) (lf 16175161517)) (lf 3490125))) (node (node (node (lf 10403045515) (lf 6862873421732043227152) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 9372026952319524274228) (lf 11879686289) (lf 11879686289)) (node (lf 51132995624981) (lf 9002704739286475030540) (lf 51132995624981) (lf 51132995624981)) (lf 1684412239320891446)) (node (node (lf 14026940559) (lf 6346391613663047041048) (lf 14026940559) (lf 14026940559)) (node (lf 67624193450011) (lf 9372081032898448162936) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356811) (lf 9224119712466432475150) (lf 138003676356811) (lf 138003676356811)) (lf 69827243663455)) (node (node (lf 15944730714125) (lf 7822257242551085383708) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564833) (lf 1157555956050935828) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 7748380193164053757978) (lf 1827033) (lf 1827033)) (lf 3326247)) (node (node (lf 101716168335525) (lf 7379481348182792060968) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458688581) (lf 1157540566109143108) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826572574767) (lf 9002920926362240368678) (lf 69826572574767) (lf 69826572574767)) (lf 3408225))) (node (node (node (lf 112711552835723) (lf 6346391609265000529936) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 8043699252721969889338) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 7453367388276404027404) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528440393833)) (node (node (lf 99516339626117) (lf 8043618169236979400728) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107757) (lf 747686058225090572) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 9224416950041839468558) (lf 6241820701) (lf 6241820701)) (lf 2105599)) (node (node (lf 8117414157133615939732) (lf 9372026939125384740892) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 178125984563269) (lf 1157540563290570778) (lf 178125984563269) (lf 178125984563269)) (node (lf 1908841) (lf 9076707896060143026202) (lf 1908841) (lf 1908841)) (lf 3391797)) (node (node (lf 163834346455084) (lf 7527055302971760164908) (lf 163834346455084) (lf 163834346455084)) (node (lf 61029271330891) (lf 1126010966175072330) (lf 61029271330891) (lf 61029271330891)) (node (lf 1144045712696787118) (lf 8560235113882099269700) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3244399))) (node (node (node (lf 1171471) (lf 6862972500923845558288) (lf 1171471) (lf 1171471)) (node (lf 11437512784544570728486) (lf 9372080998813587701818) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973401685) (lf 9224470992137856385036) (lf 5973401685) (lf 5973401685)) (lf 69827377979483)) (node (node (lf 117659959279768) (lf 7822131141761518780444) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228309039) (lf 725160913396727822) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 9002749779680795328532) (lf 8523604059) (lf 8523604059)) (lf 3375377)) (node (node (lf 270365) (lf 7822203200455068467230) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 1157536165915082788) (lf 1646665) (lf 1646665)) (node (lf 1117024664621220008) (lf 7748380198661611896868) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3293509)) (node (node (lf 4228243495) (lf 8043618181331607306286) (lf 4228243495) (lf 4228243495)) (node (lf 5436465225) (lf 1157559260625666158) (lf 5436465225) (lf 5436465225)) (node (lf 2023667) (lf 9076897073632771997770) (lf 2023667) (lf 2023667)) (lf 3309943))))))
set_option maxRecDepth 524288 in
private def p25991 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7c77286250b261b7c52b86e514aa154c2a5854306a60d240fb8a4b0b6e0f6475a844f148e13142b08a530eaf2ff45e884af17c50b7e36f86e30ab616442c9858f14ae1b8452c83490682291416f86070c123b9c5278e5504ae0b344f1875717ee3b144fd47578dbe1b8452c86e314ae0b7c3048a4f0c0e3b9c52285930dca29542a985630ac2272c3ab8a4694932d1432f8b3c93c7164c37286e30dc2154c2bc85770eaf065c75a85b685bf29240c685930dbe1b9452a86e114b21b5402381f513c608b416f81ef0eae1d6437786f30fca2084357852d0bce3b4671989fa94931d847248888948b1d842ad86df0dc6295c3708a59146a189c3058ee711111d8636f86e314ae1b8452c86d5018e29140c680131da228d40d0860b05b60a7c2d2826314921d8427086f1103e1aba768c26f148b031c36f86e314ae1b8452c86d51da2291451a860b05b60a7c76d85a5149213843578ee1903e1bc43b082609db71b7c3718a570dc229647688a45146a182c2ad8627001a16043728a550b6e3b6c1dd83d517f215847704ed18b26156c37286e30dc2154c2a58353069207dc2db83d91da211743124ed19dde3b42522c5930b1e156c37186e1001a29143128eef17fe38c44fd4a45801a16442c986e10dbe29642a5854306920d04071893715ce0b342658a4514a63bce08b8ef18d0a2dda777c0c70b22156c36f86e314ae1b8452c8349068218243058a4f146a0374071825711ba24dc1668181054a124427282e102220524776c7230dde3bae388810a9dcf3b9c00681f51dd309bc0d04ee78ab6011c36f86e314ae1b9452a86e114b21b542a7854b1dca06340fa89e30b6e08b416f81ef07aa1d6423486f3149e208430484dd0d5d3b961a7834904ee094a771c05b00da000a76dca4b0dc21b942d8855b0b223b6a770cbc71dbf0d7c3bcc5590ef23b7640687ca9db70d241a0825715ce0b32525c6df0dc6295c3708a590dca154c2a58353069207dc2d885b70ab6164c2bb83d906ca189452786091da127ee36f86e514aa154c2a18353068216e410f83fb13f6170452548898dbe0d242a5835502c624dc57c8b43027e22245b54ed3800e000a563c10d01f1222636f854b06aa0d245638163126e222400180091da32be436f835306923b4c5c6488995f21b7c2a9835506a60d24768803f018a06c444481c1009207dc4f14ac782221b7c3708a59158e1b540638ed5126e3b6627282e102923b5e39386f510461aba76ac0070dc21b7c52c83530682000c75c8ed1007e04a45228a5303661a1410f8c070b2a1a6a769c1f703da278a768cbb30dbe0d4c1a0803f163e086410089fa9d9f180c16582569c9317e47244ecd807e04ea765c6e50dc2163c2d74ec9859604ca71ec3c11c793b1e23b837c9d8b00fc0014ec384be0652760c1e51c450c3e276812902c104ae187812b02f13afe2b8867a923b3afc16a82d112393afe48a82df128d3af636d848309f614ea754cea902993aee1a0854302f13ae609380029d6f061c173830b06ad2b9e01d800295cb2b9457383569d6b0d9427783d89d671db419b4e238ab2388c0ef4eb184aa18142fc84629d5f17fc12a4ead8dee1f22755c6f110053aa629d8723103a1efa753c18709ee01cc0b047c58dea1f1429d479f85be13840f783c90eb61f1c3cf48279052209a752cda70962367a751c81d0ebd3a8624f86788e371fec38d4e9f8aea19ea74ec8d50c16234a74dc23d05d6065c0fb4b8f971e2e441ab4e99900a1d82596c5910ab92cae37a877284eb2cac5968356837f09d40df819e9d2f09bc0734e95874a391e72381e09d271e4c3d448158f762052747c2e11d1d1d9641487649d2316542ae46c98dae1b22747c6d909ca0cdc0a6876d1d1b20743914e8b8dba17a4744c3370fd21fac3b84e878f523a163fd88108f6b20a43da47cd8f9a156271bc5fd1c6d3a0e371854f0a96181c234844915013a061ed8e408ddb1bb43aa4e7f8b1a39f61d48e4703c51cfe376873e8fa3004c00147938ff61e4a3d5c39106f51d3e3a781910dd21cd239dc4411cd11bae376873a8dcf161c71641dd9c4a0772314c6e30dc215643e587d10dce1bac39987ab032610b412c843b0c5139ee2c88e798c06157272ec6e50dc2397273bc6e70e66065273ac3631ce738ec3d24e71901a1c2a737c13f023939b607280029cd711ac21747ad8f761eb2733ce670ab139a62ac842d1ccf1f44732c7e10f55398e1c785769cc30dfc1bc4e5f802a000a72ec3cf0b5d396e0db81929cb318042ae4e578022000a72ac54f0a96004c00b846881ab04fc06a4e538fa21562728c80d0e65393e71087929c9b38940f04e4b8ac62f4231cc6391461392637186e104e2189a720ce41075138f61d38e3d06bd391e3a98e458f761e5a721ce41074d386e0088e3093b7161c70d49d78dca1b8c36f89db13ae16fc4e34e419c521e4a71fc3a706c638f63c78e3b901a1de271cc03901720292080c5530a8611dc1bd837d01fa04041fd809b0046000a71bc6e30dbe11e432a4e358dca1b7c5128a290b7a0ea2719c0051c6300e40014e2f8e9e0782716c5591c46078a715c7fb0e9d38a637487cf8f9e1562713c46b06f9386e70d8e258ab2388e3a78e218ff61f3a39ec80f0e79387e1018e1d8b0e078a70dc20303c538661018bf69c2f102c11885650bd1) (q (ReplayFast.packedGroup 6 0xd4c1a0807f040208645174f2f8302042c05b8f278e26201438146f99552038c51f46f5808e001437286df0dc22af436a80030df22c0c063895f02fe13941708f1d0e4e1bd441186af0dc21b7c3728abd0dc62aec304860b1552037451f46f9800a011c37286df0a96150c1aa8003007200ec01e8b031d76257c4dc8f291e5a009407a8aad0a0e3c9c37c4721840e2eba37cc6e10dbe1b9455e82e109ca05fc36a83490682052c39087270df21bd4395882302de1aac17d867d059a29e2796c6e10dbe1b9455e82e109ca05fc36a854b0a860c04796814b0e421c9c37c86f50e56208c0b786ab0a0219f42658ab29e5b1b7c372854b0a863c9a795c6df0dca0d5475d89b90a96150c5b58f27822a3c9c5594f298dbe1b943708abd0dc62aec2a7854b0a86181c3048aa908c6181423b84391e4f39ec2654b038dc21b9402e805b0b6d2a9637286df0aa6152c1aa835306920f641d6804100860eac55980c502c23aec55288a112be26e4042811516053c9636a881b0d5d3c8e3e387169c3338645d34b999786080c5cc4f218082000a78fc58f0bad3c76170814c9db7182c76d4e2f8dca1b8c37086250ab616c24e8c6e50dbe27442b08e2e93a31b9436f89d115113c6e37286e30aed3c6629d81711e2f3c3c3de4f158a763c4e38988050f813c4602e80028de71bcc3824f0f90521caa096c12d00053c362c785d89e1704344764f09802a0dca783c10b1df205323fcc80f0ff13c160e0819e9e071b8c36f8efc9e0309cc4a74eff80763aea77ec47d0ca93bd608680fc9c9f1b8c37085f904e6189a717c56713b127462b189d095331b8c37080d901ae18ba54bcbd9095e301a4fdc9fb03251bde37b87088dd31ba47174a938dc61b842a7854b0c4e18bc2fb84609523124408541c38dca1b8c0e1857894771de41b147cb8f961562506c4830cdd274e2ac8e4f0749239637286e106a60d242db88e513a6278e72481f693a7239437086e50b6e0d4c1a48ef503ee1b7c3718a990dc22a6c3048a931476239437285b7152e1b541a98341031a065c4e985af1d960a8c11885630b22278c5628bf717fa1a940de87430de21dbc3f383370bd60814200840f141a2a4444b8097043d3bd651d88e50dc21b942db86df0dc62a6454b8efb032e274c2b1857917f128ee4728ef50dc21b7c3718a99153628ec4a7860b1df63b2c0cf81c117fe1b7c1a9834104362ecc1018a0c9df71b843728eeb0b6d298e1af89fb0321253e37286e30dc2189c2ad85ae91cb011c37086e50b6e07d447286df152e1b542a9854306a60d042d78ecb0b22164c531894f00ce225c0c18233081e02dc7198707043e0fec37a8a0d15221fb42e085e691cb1b8c36f8a990dc22a6c1a783490c0e182c3048a3b152609dc06380e301ba253c472817f09ca0b840a68491054a3bb277cc723103a1c42531c6df0dc22a6c36a854b0a860d241a0817f09ca0b8435788230dea1c9c0a58111059a132c531811715293bde37987e89deb1b8437285b7000a0024775c353069207da772c6e50dc615e401685769dab1b943718bf9171a2f3e0e8857e900f19bc1c488070fd61e2252bc00f0005294e0028002949f0d4c1a781d7148f00240014a3586b2272e0638468926f1bdc3a448dd801a000a444c03d00051226021800285bf02dc38186f10e260422039c05f0005009616f86df0dc6295c37286e10a9e152c2d78889004a12242468491149e291c46e8365021a1182012c8890dca1b8416f85af0dbe1b8c52b8a590daa153c2a5854300e6031c01286070c12182c5278a3508be037407183cf11ba24dc0c084e505c2272c3778723103605243568111098e294c2598a55896a2f3a4e5c6df0dc6295c15281811dd5009601286df0dc6295c3728a550dc2296436a8ed5139624da76ac073018e009436f86e314ae1b5476a866f1002202437786f510361c5c77288dd1ddf06040854ee78466103c2f54ee58dc21b7c52c86d501b2035c5278a3509ba3b6e16d86ae9dab0a9414f88dd01ae28d2039c8890dca1b8416f85af0b621b7c2a5835506923b5476d893700e6058a76dc0250dbe1b8c52b86e514aa1b8452c86d51397139417086af1da2206c19682a3054a1bbc4e588dd0fca17ac016840b148d3b5636f86e314ae1b8452c854f0a96181c3048463149d3b4617084e50cde1abc4008e77903a206a72ac7e70de21d0c0de4b458dc61b942bc4a4b8ab239dc3e549fb8e721dfe3dd877e91130b7c1b3c6050ab900961b386df0dca29543718a570ac2291c2b189cb05be181412986e50dc216c42d780250006017c74d43678dbe1b9452a86e314ae158452382df0dc227ec2d885af14960f541b383650dc21b7c52c86e314ae293c30486e514aa15845238563139600b474d80ed1111292e36f86e514aa1b8c52b8561148e158c4e586e114b2153c2a5834f0692117c5258a4f004a00b40cb860904ee03a476a8ea68e331bdc38c4a4b8dbe1b8c52b86e114b228d43058beb0dca29542b08a470ac6272c2a7854b08be2f1c5278443004a00b40768b4293f70b7c3b0c5f90ab90b7e36f86e314ae1b9452a8353069e0d042c782df0ec227ec2af85631396075c0d98e33043d27ee3b086e30ab616442c9858f0dca27ec2bc857706920d0412b82cd00762916012800293f73b445fb47618dc6156c37085910ec2) (ReplayFast.packedGroup 6 0x44c4db4483838206ba23cc34906a6278a17fc6df05fe24b21c2c2c103c10bfe37086df146628a47798a0482d7045c5bb40e381c6392477d412d825a216c027887c825b012c026891e81c70d24021855306a600fc00086e50dc2038c75a812d13c616c2096c5530a86163c1fd837881c7152c2a983d901bb0e441b840ad8dca1b7c2a9854b06aa0d4c1a480e3015a257c0b18161000e037454c8f01000600fc55280c501e70e4401840dd8692038c2a583550dbe1b94056895f02c6001c06e81610dc22af40018eb9061e29e45598685180e03962c8869a81bb0d24071854b06aa1b7c37280ad12be058c3708abd0dc62aec304860b0df102c614c82ff066d02be37286e10b6d02b636f86e501c60d4c1a480af015a07dc4f740ad8dc21b7c3728abd09ca05fc05686ef0e460d3c05786d50dc62aec40d8edb147e0d2417086af0c0e09dc0638f1d0c122aa407280e30aa60d541a981e50092228406280b1000502be05686ef10361b8436f86e5157a0b8427286e315761b542a7854b015e3b6c3578a3f0c0e1824554826f072211a2057c0ad0dde206c37086df0dca2af417084e50dc62aec36a80af1552182435740af815a1bbc40d86e10dbe1b9455e84e50dc62aec36a80af01e6037476d8a3e81e7002407186e50dbe1b8c55d855306aa0d4c4e8857f15e604fc0198b631d8a031206ec0ad0dde206c36f86e5032e07040e889ef01ba02c452740dd8dbe1b94071855306aa0d4c06288a100922b847988ad481631b8436f86e5157a0b8427286d50a96150c1a48341007e01042d886ad0b22132c1668f32815f00240c680ad0dde1d7c37086df0dca2af417086e3157602bc51f80b10c0e03740e8826f0dc61b7c2a7854b08c6292423c828d0cb1037637286e3006a27442bf80dd167902c636f86e50dc22af427280ad0dde3c92057c60b053e098a056c6df0dca05fc3718abb0e2202b44758491054a0422056c80101c61b7c37186e515761b540588aad090602b4450866b021a009c01489d90afe0a8c5798b3d0cda04fc05740ad8dbe1b8c3728abb01622ab40568a3f070a04b415180f313b104b636f86e5015a28fc0588aad021a1db40bf86e10dbe1b9455e82e10daa20043718abb09060e1419b87bf069e0d24079812d00121e1413b86070cdd04b6055803300061b7c37186e51576120c3708abd09ca05fc07186d5025a26e4283853b081223941c88aa4825b1b9436f854306aa03c401282f705fe29e45178099025503ce1aa86df0dc61b9455d84830f7e1c043708abd09ca05fc36a802d00422a24206853b1d7a02d42838ab300fe26e40968eba81631b7c372876d0dc22af4170817f0dc62aec36a80f301ea26e4012829906020cdc08686df0dca02b451f872d02fe038c3718abb0aa60d541a980b1070a228401380c50cd615fc03f8b3d15e604fc0b5438581c61b9436f822f0456276474d89ee81631b9436f8029005a228411789d8815b1cb438886df0dca05fc07186e31576154c1aa83530dea23ac056852509062ab407980f513720094180817300fe031445086df0dca1b8c55d80ad091a2a242418aad0e221bd4475829f0eda1b8455e82e102fe1b5407980f5137200941808337045e00b44ec40ad8dbe1b943718abb0e221bd4475829f0dc22af4305825910021c040bf86d50cde0e140678aa90f0a000c056866b11422b6405880b695b3038c37286df081210344728a8906ca2a92058c0e30dca1b7c1a98349068208bc115822713b227bc517802d151207dc2068f05016201fc10c466b804e00a44e840ad86aa1b7c37286e315761c4437a88eb070a0a7c3708abd0c161b54400866b0eda1cb4170817f01c6154c1a9813f015e2ab407980f513720094180816b066e01fc0568ad8815f1efc39686e10dbe1b9455e84e502fe038c3718abb0daa154c1aa83530c6e009407889b90a0e14ec0b6807f015e2b6606288a0870b1b7c37186e515760a7c3708abd0c161b54400866f0e221bd4475825915b204345a183850f0b008c01089d0870b1b84371862f0f0a1b7c3728abb15260d6458183651512274401388a1081a0e12581c6df0dca23941b7804b0052228256cc0e3021a2b6237ac29f02fe1244064810681c71b8436f86e5157a1b8c55d80470dea23ac0c08491054a038c51f8eed000a2c0c0014f29830213940648f1c9de3045477840e38dbe1b941a480e30a960d540028f351e52000c01d815f12be00f43038f391372011c796828900493ca607180051e52000c36f86e50a960d541a48039007600f40af8f2b12bd3ca60718005000600ec01e8f2896df2d8c32f8b6e949329245a146f18dc61b7c14585ff0cad038e00286df0dc61b9455d86f511d60a942488181008e1b8455e80c701c6000c08587110e261bbc37887230e063c744af805b00aa01744f788a111ca08ac20480b68e8b1c543f587449e0f060478340e38dc21b7c3728abd09ca13744af80e315513c961708f24889f1b8c370844f0bee189279ec33702121dbc79dc8050e253bb64af84e501923bb478e4f399dfe294a79bc76f066d3bfe1aa80391dfd3cd600280030dca1b8436f835506a60d0401c803b1e6a086475d8a2f1372020c450805900ae16da79ac6e10dbe1b9455e854b0a860d241a08039007600f473d82cd09962c94799ca790d0a2aca798c6e50dbe))) (q (ReplayFast.packedGroup 6 0x2774476856305460b7c0c084910e8a042a104c06b072214c43c180cf018e05bc37086df0dc62afc05686d506a60d0445281830412158c4ee802d038223b41108bb3054a12440858b1f0e2e1f1c3f687090bcd088636f86e100d61b8c55f80ad0412158c4ee802d11da07044528183072214c43c180cf018e1b541a983410cce199408587170e261f1c40287ed0e0602d42f385b90442081c51942098dbe1b84452818300d60e442988783019e031c0c686e3157e02b436a82090b7217a43f487ef0fd61ddc38a874905be277401688ed054a2a4216fc2a3037908260358399019e004c10481c1021a00ba104cbf7162e1b8436f8353068208245d3406b819e004c37086df0dc62afc05686d506a60d04547840b0ac212341c3878b0f8e1fb416f8b1700d622940198233038217a45d387098b720826104870a80d70b7c37086df151e033c00983550aa60d4c062872b00d61c22395c47706f501ae009837106de01640358e6d03411c2605686e10dbe1b8c55f856102de153c2a58bc108be2aac37086df06b61d7c54d42df8dca1b8c5e740cf831a05bc37086df0dc62afc05686e506aa154c1a980cf114a031400482df151e158476a8709179e1caa384c75f06dd0b7e0b786e10dbe1b8c55f80ad07220e64015872b13ba158c5fc40cf82de1b8436f86e3157e02b41aa854f0a960d2400482df02c6258c3848391073211a43958aab17f22d0c57c80cf0ac6012452089dd032e27ca384c6e10dbe02b420786e3157e1b545478561091a0e1c3c587c70fda3b9a16fc0ad081e08cc0c186e10dbe1b8c55f8047016e1c243bb878d05be2a3c2b0848d070d0b7e0b786e10dbe1b8c55f80ad0a9e152c1c8839908d22aac403872b17f2158c4ee802d05bd1cae37086df0dc62afc0b7854f0a9611a45558807088a1cac5df8bc10cbe38dc5e4480796862cc452484411c6e2cea378c16f0dc21b7c3718abf0de22922401c16f0dc21b7c1aa854b069e0d24063816304ee258c0648a408ebf016400144df8196137c783453182de1b8436f86e3157e02b41aa85530a9e152c1a985310a5a103c20388a515360314015802900d601a402389dd11da27cc4b182a305ba3c1c065875e8f0b2cf413b825f14811e0e05686e10dbe08c411989dd00562292395c16f0dc21b7c2a7854b06b21124395476d82de1b8436f86e3157e153c2a5834f069209dc2348a410c1a2aaa3afc0c70e5711a4555470b844228ca334c7c70e0d0a7e119840f016505be0b7855f0c0e1b8436f86e3157e1b9436a829f0e1623b415284910cde200c40287e70cd2157c05686e10dbe1b5477388a48e173b940b74669805615e216fc6df0dc223b41aa854f0a960d24573815f12c6032c555846108ee000c77f80fa853f1b8c0b786e50aed05be1a48e4f0a960d540b7816302be0a6601d8a5282df1b7c370896302fe1b8c55f80ad02de0a9424882990ac2158c54789dd0056011445280470466103c16f42998dc21b7c3718abf02de1244152876d12c505be0b786e10dbe258c0bf8e4f0c0e1b8c55f80ad0daa23b414f8029005a011445289dd008e08cc2078563054602dc14c870708ee1f1c557880914190a7e72786df0dc205bc14f89630c0e1b8c55f80ad0daa2a3c2058561091a0a642fb8625087619a44ee8231054619bc40188050fce17aa334cb3d0dbe1b844768a410042009c00188a50cd22d8c071803d1dfe00e40698bd113762c5c385858d022a0214406878f075119a637086df00762bcc74d804913e50a6637086df0a9e152c230875f155505be36f86e112c605fc72786070dc62afc05686d506b2113c1c88a8f081615842468b3d17c61e141c48321065a0a6415182a50f061e2c3c38a5913ba23b441487c7100a009c39588090e06229407a80f10cd202dc55789bb027e11bc0b7480189622ae23b6c17f0c0e1b5433788090f8e1c5c084429f8dc21b7c72786070dc62afc05686d504b20a7c549862f06b21db43c2c40b0ac21234403476d951e0d944a7475f967a2f042218be28e4f0034444472382fe0b8437a46f98ab6189a37ac4e51dae3c72335c03b11b90ebe0bf8ed8808b19ac02286e50dc20ebc2db460188ee03ea1d7c3af0dc61b842fc86010c4911e60058478875f154c2a583d90b260eba335c04506a60d240fb87d10cd51bbe3e387268d3717cc2ae466b8006066400b8a928c030da400145078a0e25744a481191215141e28389a1022a29d223cc39106dd038e5798b63027e2cf2022c3530692278c02240b18dc21b7c2a585430996131c2c886010d310116022804100fe152c1a4835501c6058400086070dca1b8c37086df0aa6150c1a083af0ab618942db859107b23ad426582cd089e0de41bd80930136027417f866b08f202c45758add15e207642588a7488f31b8436f89f312ee27b477889e6816305fc05682290dc61b8436f86d5006203d40128479081e012405a89f313e21c1c1708b2b016111e605686e30dc21b7c36a88a3114a224c14c8561091a3b421d7c6e50dc216c2022c0e30dca1b8423c8045015e0ebc2d8466b815a1b8c37086df0daa258442d8949121624740c1840f04660bec32c89110cd6206c377876d0fca0cdc2f582a50ac222ec016894a8cd71b8436f89630daa152c2a186af0d52135c33e84cb12b919662b182a30aff3a242f54507822e) (q (ReplayFast.packedGroup 6 0x203c3ec47c1901a1fc23dfc80d0fad15663e985588a771f2429d47bd8f8614ea3b9c7c10a751dc63df853a8e271ef429d43378ee60cda382c771066d05b60be816c82e305f40b840b5830602d20b9c17d02e5102e205871281c3061c382406d80da0382289c6df0a25138e37084e294471b8c750470b83161c2a298c18b0a61288600b837081c70b6c071429f83060a7a0a4c4d90291287e36e8ee6861f061c187412b830a04aa0dfc013037d057e0c3815e818b062c062415d830e05720adc18702b505860c381608be31b942f84a138b1a0e9a506c6dd1c2d28262c98e5c8cf71b8c33d46d38dbe1b4a33cc6e30cf119de37186768ceb1b8c33a46738dc619ca0bcc18502f11b4636f86d08d9f1b7c36746cd8dbe1b3235cc6e10d71281e1788ea68edf06ec19b876f0e8720143a14775866e14ec75687748ed71dac19b4a01866e1ddc3ba49f982ea028a4fbc039017201e24f9c3f906f922560ef81a703211f7e01f88948447156471087de843b087419e82228b8f160c2e3475d90521d7240ac46b11d51fa6207853b0f861fac3f48ee68e671ccc0c847978d1e20543cb48838b0616245ea485b90b6221444149e78dc61b7c4f349f1815a1b9437089f091071b8436f888293e3299c3408aa293df05d476649e78bfe3bf24f1c02101f118e65ed86391815271e37186e1151619fc541435586aa154c1a980050189270632f863e937f182450e47fd8fc21ff2409c7e11025247e37286e3138228542b18a1292231b8c488891f138e15844df472184021c824ecc2550332000a4e8c0fb1387006c05047338ab23b7439949b9937229545af49b9896612bc5ac49838dca1b840568ab10d0229ba4bbc7fb0fbd25862c186bd1021257e35e868e929f162425a83a890231a3c714881092231b94371891092972a9c50a85bf154125260f681e0925b07e4716492b8d1e3a1c21748178dca1b8c40b491f8ac615945044911945627142b38a06902f28844e18563143d1d563aa868f0ed2205a475ce67085d228e2c58e2c914328043408a2c8c73163437086df1432285c340867f1cf918de1018bb88b8f1af42e340258dc61b7c31c80250c6a18cc4fb40258dbe1b8c31c80250c6e288a44ac17501511f7640787dc912730145f6844f17911f563ea8558910b1a1c342806a9107216c54f8681153922061608e2c90fb3b042d8485b8dc21b7c5328a6b0cfe29a240dc58d13a5202637088e514c219fc52f48078b1a3a52401c6df00d628a43428a04900316f4442808513051f8e2de8a248f130804711416b82d61e162e185c1015905ae37282ff0b7a2804495868702d51e0e5b384b518051db65b382c118051d7e4408895011a21a23a4c74510e202344414745810a021c4c04717896a1c562c48e42821705fc06582a10215038607082f102c51c4e36e82310aca17aa385c23f01891c2672287e28a27144c369463993f218e451047078b8a158c31e4705800a001c0ae46f1883213a42ab45e98dba17a2298c4210189138e31184f10d71137637082b10c3e19da0b1c18702c512362ff843888a70b8435644519e1e206216fc58f0bbd0a8e1ad8405079105be0be83fd011a14ec78b8172829305fc1698117029105360c1804b09c60532083c17f05ba01240a640e38db2137430786ae819f17dc2298436815f0a94248853b1e26041a035c0af000a38c403540af815e05bc37086df06a60d240678009000e07dc3b689f3171a07b457c40cf8a96154c05780cf07b23c8403540cf815a1b7c3708a9b080e1b8c55f86e506a60d241a085b703ee16bc765859301c62294067802b03a20704547821b0ac2386451940cf815e1b8436f86e3157e02b437289dd0af2158c06740e380d601fc37086df0dc62afc05686d506aa152c1a48183046602d438387050f8e1fac3f687151dce15842b18a8f13ba00b474d88ed14820a94248810b018e03240b18962819f2f445e083c115e502be057839f1e3602be37086df0dc62afc05680af019e15842b18a8f148a2772067c0af01c6033c00b800281c7397c057c06b00fe1b8436f86e3157e02b41aa854b069200e401f816112c605fc07185610ac62a3c4ee802b0f0600b445288ed081e0a9424880b50e0a1fac38a810b019603244018aab14820d940cb80ae81c71b8436f854b00d600e41a48355007e05844b1800106a62bcc07182df08a203bc1378b8503ee0a8a16fc06b00822f4401f8b630dc21b7c2a5854317c6131c40042a383da27ca110c6e50dc6398a104c1f707b216da035c20907320824035816f0dc21b7c3718abf015a153c2a58353069e0d241108277019e29042b189dd03ae0e4401686f108d223b40668aaa8443082437086df0dc62afc05682210ac62774056806b06a60d3c1c886df0dc200ac45280c70f0614c43718abf005a23b424882a50daa060c08587170f8e1fb42f385b903ae0d04144821f0365088606382090dc21b7c78586e10dbe1b8c55f8491072214c437086df0dc62afc1528ac5015a1b5408587830e2e1f1c3f685ea841301ac37086df0dc62afc0568a8f0816158424683870f121fac38a8f1b158a033c063820911da0a9408542098dbe1b8403580ad0dc62afc54785611e360434067c16f17f22e1437086df069e0d243c2406b819e031c0c686e10dbe1b8c55f80ad00d61e0c104802b0052) (ReplayFast.packedGroup 6 0x1b7c2a58543079e08842628a290eae26fe37186df1462282c056424d8dc61b7c17f8a31015a05ac1268bc90442282c5fd424d8c060bfc0b586e10dca156c2d789bf079e08841264a0b8ac20e44505424d8dbe152c2a185f90c0a1314514824d152e2faa126c6e30dbe28c4035860b0cbe27d45fe824d100526fe37186df146201ac2a7854b0bf218143f0cbc708be26fa17fc60302d6282437086e50ab616bc1dd85ff0bf20bfc5e58c0b180e0f3c1108be117fa161432f8a2b13a50bfe50485ff0c0a0bfc0b586e10dca156c2d7854b0a86160c35e8bc9079e2f6c26284af0ab239143f04f3f93fe3ce63408a269e6b11f41be4bed88fa0dea523c1c103ed029602083f1014a283e01583788fc7010452343ab873215da17fcbed0d7a2fca0b5cf3502d61b84372855b0b5e0eac79c416b8a960d642a785f90c0a117c30186e10dca156c2d78f3507a628241a483411e7e010c02083ad02c20b340b5885b17e6301c5928441040e283a0b5c6e50f0a05ac3f182fe9e7f1b84372855b0b5e3ce61e985b106a60d24001800903ed3cd61ac86e50dc2156c2d885af0aa6152c0394f2d8b0a274a039c3d900e301c403945bb8b761562785cb4517ed282677e86e10dca156c2d78f0b17aa28245e183bb0c0617e43028c0317fe2f9422083630efe162c2ac4f0b9e5a3bf42a983a10a860fec78583789e5b0e8479683db0dca1b842ad85af0776206a785c6e10dca156c2d783bb1dfa0dfc1c88bc31e160d7a799c7cd0f8615b2798c0f7014d3cb61bc86e10dca156c2d783911c73154c2a58e3907b13cae257880c9613081c1018b089e4b07940ef4e238406388a78ec3bb0b6d3c6e77b882c942f1e6c1e449fd8dc2285c36f8a1906920d04340867f13fa2844166813100053c5e33f8e409e271b94370859110f928ae3c286e50dc61b7c51585bd14613c3671c82089e1716343bc4f058dca1b841dd83c10b6e07d457a46f98dca1b8c37081910326079412c86f90b61082637286e10aa6152c1a9834904112ebe0db81b5035e2eba780c593007a0f4c1da4eff83da1cca77ec6e50dbe3c32779c59307693bc62ea86d29ddb0ab433c4ee984720a640624ee78002031412180349dcb05740b082ed01d93b7627982e702c13b6e301826f04a93b6600b836e9daf087410f823703613b5618c8178961f2c3458785569da30dfc1bd4ecb986600e46494ebf9cee3aca75ec43b094610da5afc51f02f1184e350861295e32bc4577835696bb2d7c5ae83569d77197c2b64eb583a23ab6004819c9d53110430b46138cbe184a753c4411a193a8608680ec9d3f07940f04e9587b638e2747c1e51dd13a2e23583769d1309c41294e8789621f3c2ac87930f5a1fc2570c79315c13a0e0e883990af539b62158e5f86fe11ac1bd4e5d86fa11ac3204e579cc215a25a1c39f168538d61dd83a680fb07e40f1407b80fa000403d45138d3a1a6418b85129c530ab433b439387d20e4c1bc46e98dd21cd2710c2790c79291632f8a44947f0dfc51f4e1783aa19da5fcc00b06d92a66008836e901b2a6421745958b2a20320e5c1cb050a06c25e7c3a917833a4c21641c7841e071c0d74153826a061c0a98556977f11142154bb39d260ea206ec00b01b92e361528774970b0e2c1bc4b67871e0de25b1c20703bd2d0e0058370967b0eec23c4b3b87320de213ec731066d09ee13e827b0ee92cc61cc837a96570e3c1bd4b1f892e19da58bc10d000e00d2581c2b515f309e412b4af3877610ec1b94ae1874a2b761ed8ad987220de256ac65f0c2920a64148558957700fc557c17501411b2e0e0819c8d6717d42ca869f0d3a1b2c3598356955b07e47114aab881e3a2a554c6910ab92a9e27c82f502c52a960e0819a947f28fc1bc4aa38f9e38ac0ef81f90f9639440d781b503211fc63f883a9154311ac5204a9f89620de41bd83db08d60ea474987f0953712c43f88a999d26284a3f9c1e1032a0ad43f94a938f5a1ce2548c215035d2a3e1fc83788e9f06cc0d881f9036a1d3a544c37f07b60de23a7c74f03bd203e221880e94f30a240d94a6b8512095a534c19103be299e0da81f9035d298601d8e5694b309640f281a094ab197c3e687f90c7d293e220842a82df0c140b74a49821a03a2522c63b0ad21aec2f085d694830f6c1be4a3f87b60e92517c60305960952414c7ad0855207600b81a0901f39d4215480d8bea1572402c00f15cd200630182568ff7180c12a47f384b209523f8c4b1085d19662f38ef70f7905ae251816a846308c432c47eb82fe3aa23f0c5851c691f662e18800815f060405746f582fe1bd23ebc6d91da11f4e0638e8289bf122c26f47c782fe3a3a085c48b02150a8e26d82a288a71b6422947bb8db63b6a3dcc6e31d7d1dde3718e9e8cdf1b6c337466d8db619b20a5c17f02951b1636b86c48d8f1b5c36346a98db21aa205bc183016d02ce0c180b28bd71b742f5410583020412084c18102111aae36c86aa8d5f1b6435746a78db21a9a356c6d90d59179e36e85e68e531ddc394478b8f8e1ee23b4c7c70f151cc63e387308e3f1da438f470f8ed21c3a37ec7690df91c763dd871c8f471fac3d1479d8fd61e723acc7eb0eb11ec640287b08f0f20143c34763900a1d8a3cdc81d0f351d9e40e87668f6f20a43db47c98fc21fca386c7e10e191bee3fd86fa8f87)))) (q (q (ReplayFast.packedGroup 6 0x205c3198c0a804b0094056806317962e445f080650b0e06bc0da86e50dc215643e58aa30efe39440f281930df216dc60383bb13a60d8c3068a2a815b120c031806500e615742c88587004a02b47158be10dca1b842a9854b1772080c0ef81e50b6e0eec1ec801913a63a5459240ad80ca161c3e740a58dca1b8471587930752284c3c2806a80cb018c0398efd165a300a031c0251dfa220c0318bd5178601941ed80ad025e2e240588221014a07940b5866b167d02960c88739014a1cd2110cefd036a2ebc785416b8dca1b842db83bb074a1e3c71d8363087611247178bfe81633bf4031806507b62f54441867d0dc21b7c1a483410eda1e0c16680b114ea3c5c539412f8aa63bf42a1806507f602b4080c03914ad02b62a98efd0a8601941fd83db004a018c5e18bd50cfa01cc37286e10a962bd41ec8209078216dc0f28807056a1db401f89d880cb29e403280251dfa018c5e18bd50e422c6c0568f051e1902b60318efd00ca1c8458d867d0a96150c05687df099502b601280631dfa01943908b1b1c7219f41a48341015a18a416640ad86fa19f40398efd1012095c056876c80cb018c77e8bd51106019437286e10ab21f5472286ed142601ae03581de80cb2214716406382d6018c0328a791611019603285531dfa150c0b5806307f60d5408086bd0cfa1b94370854b044216f4516867f144a13140978e370fb22c8a110c5531dfa150c0b5806307f619f401289fd053208821aac6bd0cfa152c2a183550c6a16f442d86391c6e131231ac6e50dc222821aac7850b7e27c20b5c0650cfa1b94370834906820b34058816b110a19fc53b85bf140505ae37089830b7e05ac4ff4063804a00fc0018063155d01ae0f28f1c80cb19f40128efd06920d0403282cd00d60d54762863500c7088437286e100c518d633e8341069201941668efd00d62aec1aac5530a860fec76341018aa60d4c062835515cd01ae33e83410692019416681010492152c2a184c5004a01ac314c03f00061796002822180120822056c03f00060de400f8f3080d73bf42a9854307f60df4330806b015a1b7c36a828901ea03dc58488db130a28a44fa8a190302124428584d70f761004102ce770ee104062a5867d0a8613141a0834900ca0b34056802500e63bf436f85530366094c08083fb161218a45148a1905320f6410288e5168a27241d18e4a820305d401f8ec5138603e2032c07304ae0a24080406380c601942db42058dca1b842a9854b07b23a6c2db41018cfa3bf42a9854b0a860404101880309961314763847707f600fc0ba89d11d89040677e8883173a04045ce867d0dbe152c2a184c5174a200c2578b0914ea27bc1608b4e834b1de41b0416b8b7e3ce2080cec707b60932012c0730aba16441108efd0dc61b7c2a58543040a06cc32b802517ee2f445fd8bfd1c321af408084c517c612bc5144025840a06cc37186df00e6195c2ae85910b021b9437085e5004a2f6c6058bb5040626fc12687d50b7a1bb4516868103c500962f28205036601cc2ae859104420d4c1a7802502d626fc35e8c07177239245c881d7036e275c31a89bc82d708142f28073036615742c885810f0a080c33140258dc61b7c0398657036615742c885810cbe28ac0b586650f9a198451581b304420d4c1a787dd034a00942e3837517c21f3c48881d715c20eec76c41a58ff21f0c31b81a50c76397c2b646658b221604331cbb9049a2e7231bc6bd0c6d198651586e50dc61b7c4a5462994561b8c2a9854307f62c2450a45e59dfa01cc2ae85910b022f546018add049908160398f030409101e257842e85ff12bc475420584f201cc2ae85910b02088477e820517aa2fdc6018c0105fe2ffc32f824d1ca60f6c3fe8e270c7d0bfe2278e4917ca2e242578baf0c51081613c816b00e615742c885810dca1b8c3708205180e189c72482591722292c0f281ed0b6e0f5457e420580e615742c8827902d608142c083590dc61b842a5854305fe30144498627089e12bc1268249098a260c3c285bd10050bfe039855d0b021af41268e5307b61ff472e42058aba160437186e10a96150c5ed8be117b21af4313844f1c92096412484c516fe200c1038a4b162607b470d8aea82d701cc2ae85910b0208840b582ff17b608145f042ff80e615742c8858105fe302c32f8a2b167a274a17fc6e50dc2081456587d50dda09343c28a2b07be078c3338665057a0bfc34085bd14590bfe36a80ad00d617942f186a30d4a1dd2126c5591c8a1f5437686e50dc2274c1d483bb110a3a7c2db42058cbe1af431e81fd8ffa394a0b5c6d5158a2f445fd8bfd0d7a394c056806b0ffa1a8c352863d0c82198c330846b14821f3c4bb85591c8a274c1d485c7080e12ac10281fd0ee902967228e2b075222140f040738dc21b942ad85af00e616c417f81af06920f541a98a4680e71b94370855b0b6216bc2a9854b00e60bfc0d7824d02d628242a9854f0a96150c0528207161d0bfe126816b1dfa2e6417f8a090dc21b942ad85af0dc61b7c2a58543079e08842ff86030c0a13143ab8bb5174e2e745dc8ba50cbe1af42578ab68fc316144418be08eaf2824101824c85ff17e437086e50ab616bc0b58bc7079e2f64504824d0f0a0eec796424d82d61b84372855b0b5e1b8c36f854f0a960bfc0358a310c06093471b85f30fc2) (q (ReplayFast.packedGroup 6 0x2a923c7c51d1de1198e24a86628f0b0f841d447839dda191c2ae43cd879a0e342ab477985521dde11e82e506ad1db625a868e8eaf11241b047558e1e1eba3a5c18b031200243a5424d830a0624126474b838200ba39ac013030e062474b47338aa2062c2a68189005e002c00384608e5716c42d982ef09ea1ae2390c4150b9e08ec2f8441b883617c237cc5170aad1bc671486471659125e24b867885670acc3bb429585ee0a5475946e589ca39dc74686ad0582052a116c22d0bcd1b8e28c83170ca61b3a370c3cf1de51b7e003800502c51b560ab800d01cd1b2e77c8eee8d67146c095469987aa2a62333c5ed0bb50f5e2c783d70ccb17b42d9401180221aca0a9c01102a5198e00886f08cc3004475b45578022155a1abc01106ad19561018a04869f0d3c4da463b822a251a31cca03140a19fc4ff46378f5a1fd231ac9fb06c117961f883b88ac7128c7354553888a39a22a7c3090d8d152e4a689a70226297a1a0c341122d150e4788973022e25a2227c017033910c62358e8106f90da616081e286a700fc4fc434f94e6044c4ad4349896a0b0473f4341822a25b2126c28901f1088600289f683fb12c421641dd86fe0d820a7c44106c101160fe8044815b00340a780ee81530104054407d9c760d8a039c67f134101ae31886c480bf002436540458d7a18ea012c7c10f950046056805f0dc21b7c0128be10b22011402f80ad004a2f842c8801106fe1b8436f854b0a86180c16586970e56131a012c58b004a07e437286e10f9e38ac03980ad00be162c3e78e2b004a07e437286e10aa6152c1a9834100d601f415a82c116b2077c14c83d915d607b42d88b7f0ab6163c00b8257043606b40ce406b83ca2ab4012405f80be0f6c035405f9cc2004637286e300be398c00841c384be064a008c1dd07b600440e1420983da3b0a0eecad900bf004401283530682017c0ee83db06d2087c2188e31015a2f442c6802503f21b9437085530a960f6411041dd8022017c0e1c0ad00d62f4202fc1dd0776153c0e186e50dc615e40da80ad0dc2017c2c085b103ca0824531858d16fd08262c68bba80bf07741dd86e30dca15e4012854f035a070c05686e11dbe2eec5be874f03ca16c42c8805e83bb1b8c37285790a9e070c0da86e10b6e16bc0f285810b2202b40ee873316fd077601281f906a60d3c1a4834103be1d2c72881910c6a2e3a02fc635179500464f3805f04120042052c44103490046008836907b6017c035c02503f21b94370858d0faa274c376806a80230774008854b015a10942a184c500be00940fc83530682300c3f0821f0faa1f3c37680a503c612c415a89ef16ed077600886e30dc209345f981dd180e113c2fb8bcb0c4a157421d858103490776008824d1816017c01281f90dca1b8432f858d0f9e1f3471587c30ff2077c2b6856903ca06d42db83bb13a60f6c1b48c0303ba16f471043698dca1b7c78f424d80be082601281f90b1a3c4a02fc0ad002239ec5f040458c061a62008c011008a017c15a858b1c4a01f603e80248263163c2ae405f8b1602b401281f90dca1b84098863517b6197c02f86bd17aa163c43e41318b1602b401281f90faa18d43768bd91e4a1b9437085b706ca38ba02fc05f0a9602b433e8543049a13142c587cd0ff218f43028af880bf02b431a8bda808b157c2a78025086219f4056854b0a860d4c1a483410006017c2c7821f007200fc04c8209059a132c0b081c106d2011202fc431000604c437286e10b62017c2d7454f804a1b9436f83530682086c10c858f07f2175a218c0ad0bc90da637286e30dc20da4442867f14ee29ec2b189ce86d31b844c183690ac6275434089cc86d31b8c370835d956a1a045384045808a093436f81370a0e2dbc5b542238446171a126c6e30dbe2adc4428a7c83bb0d4c1a081b1043500462c5837907b609340084131815a1b9437085530a960f642d7401180220d7433e80ad0dc61b8436f854b0a862eec5ed865f15162a343e98681138e2cd452e84cb026219ac3e8820880230d7433e802503f21b94370837b0b160da42c785b103ca004444281dc86d302b41ae837907b6162c37186df049a2f6c5ea865f0d7a2a32008c01107aa181c05686e30dc2153c2a5854306a60d242d281f70aba28842188463098a2a0c542826f0c1628e2008c6e50dc20d4c1a485b71db20dbc00881f686bb02b41ae863517b10d761b4844f06b90da6012867d015a1b8c370854f0a96150c1a983490682131431c863706d20b3231cc0ad004a1b8c370854f0a960d4c1a089b906d317e47248e4f0c4a1574230858f14c2087c77d83691d8918de37086df14b62a1c3408a848c6b162c2ac87d51c8a1bb431a435d8b1602b401281f90f9615643ea8e3b1c8a1bb431a8bbb17b23c9437286e10b6e38bc1dd843b06b918d62c5802503f21b9437081df03c607944428e350b6d18a678d85e68757160c2ac40ad804a164c056835306820eac3f1821e87571b9437085930b6216bc1e98eea86ab162c0ef40ad8dca1b7c05642219d8216da0b5c75503c504be40987508163007c05140ad87de175a039cf250b6d0096012859300e61572032c4411051018e2208428804b39ec37286e3075602b40318b9100ca01cc37286e30dbe0d4c1a78bfd004a2ee40eb8203036e24444e289d7139216f448f83750caa) (ReplayFast.packedGroup 6 0x5c439787310ec620bc36485b90436068c1458a51052e09fa0a5c185030e04dc5b48999128229cc184850d09ca1a940b8872d1d1a052c024804b13ca297c2d284e38bfe1572096c5f902590ebe11985e6825b10dc1e98185030e04dc5b9858b025a19542ae859d0b3e138c4f2412d886e0f4c0c28187026e2dcc09882b7030a061c09b812d0d0215541a8833f16ca1af42df8b6d0be219c432b828b169a086c1018a270b361572096c607030a061c09b8ac3068e0d440c488e912ba15740968ab909ca0ebc35780c9104628f437782710296011c02481f713d904b60c28187026e062c2d085a3152a01ec0968ada8b7f06140c3813716ca162c32a86810d7a2db42ae8185030e04dc5b28897111e07642df89eb0b462ac244bc185030e04dc2c98b550316284c1d483bb0b7a2ac44ab85a300962cd2447c351067e1e6437681df111e086c448c28b04ad223e0f28185030e04dc0c58a27125216840248b348cab06140c3813714ea29bc2ae85930b1e2d545b285bf0b7a39f221bc185030e04dc5b9834d068e0d4419f85f911222d3444786550cfe15742c9858f16aa2d9410d84af0406280c21b8b5c8cab04c432a46598466103c32c4655969a0d4419f8b6504361952447c185030e04dc5b985f9069a0d1c1a8833f111e06140c3813716e61a1434388910bf20d1c21b8131169a0d4419f8b650436080c51948918bf229aa447cb5d095e2d54445c5930ab919062488b8c8c331af432044e383ca062c0c3807b15b60134024893a87a706140c3813716e6062c1a3854d09c6223c35c85f904aa09641a3854d030a061c09b8b730316138c44786b907a6162c1388a4b1695138e0c28187026e2dcc0c583470a9a062442c8849111a227c340889d0d7217e412a84e304e62c9c44d43d383ca06140c3813716e60d340c583470a9a0d4419f888f0d7218645a581ed15b601ec1e98b55095e2d742fb843784aa138c21b4619868e15340c28187026e2dcc0c5888f0d72079430c8adb1122222c027812d0d0e214a445c88b0d0e225a448c18b111e16843b04619868e153435c8185030e04dc5b9834d03160d4419f807b138a0f4c271861916aa12bc21b8b5c911f223c342867f1121223e447868711492c96020818b030a2c924dbc4af1c8501ce03986850d0226da039c07313312c8e0fc818b030a0f6c5914b2781962c9a59ac07b15b52c8e0538b22964b07e40504b23810e2c0258dce770d592bf638c86f715f92c3e29d86f70169153e286854e92b305944c1429f853e103c1198775066e050c7918eee853f08cc14f40af8466124415282e1015e0a7e0b48167066e19a47918958815f0b84272840f0466124415287750a76059437b829f027e02ba180c1851332061c18483010a0e2c4c5214b099e4619a42478b0893a315440c282a1053a259c4c48621056519262a8834d030a20c441286c50c6219dc303861d161d16562a88545069a0cfc32485950ced261658985068ca70a8411783370ca619a44e846c3830a061c0898b130a0e062c438840f05a615441a6817b09ba19e47148abb136a03942af860718121aac41088231dee1f143618984962715442a2833f0c9616547144b0f8d5626d2584c40d15fb3bbc4e8c13f016d194e11789d0891b095c329848c95f318844aa4af58ade00da575c185030e046408b868512112b9e0c5818510ca08cc4cd4ae1830a061c4ce8115128918ee0c281870c752b2e0c5818510ca103c201899b0b96264a4adc185030e062445881151189256614f813f1ddd0afe0c5817b030e06244a0895b12b2216445b895705720afc36c82a5158b08cc2078a010fde179a4d9c959022626ca55dc11309ca26d2556c185030e06244678113116d2a9605a86f30e092a8e14b8a9984fa05ca54bc185030e1a1c340834e951b06140c3867f0c7718ec4cf4a8b8932155a543c37906fa0dfc2358916950b2a1467f84431b212a16220844519f12a0e162825494bb07b40c84a4782fe060c0be884f005223e2520c125147313b40b045958d9e16543694a318562188433d4a2d879e0eda515c37b08260df2512c70b082e108c2ee4a1985e608d40fb4a158bf6164434f4a0b876e10441dc4a098b2217d4358869c940b10542f849fd8b0e15624fdc255054e095a3bcc30b03421de40cf49f9888610b24fbc6e10a220eda4fac4411222018a4f8c46b01f5279e0c5818513b30fc40514601830a062430049d79426163472349d58aa215142aa854d161e110c58a49d19dde3cec79b431f863e0c8478349cf8bf2094a4e4c18b031206d401b46358196032431a46958d2a1b4204bc417012d271e15782a703610bbe2ad82eb05de16d24e2c00f03ea06824e1c4b3085d26fe2768162937b094c171825693730a9c0cf49858466103c2f44983854a12440848f270169252e259842c923f06cc0d8825304ae0c3411b82af04da0d5a24cc49909260dea48bc42b122339cc1b048eb85de138a3edc77f0fb5239602083f10769236e73b8740851f0a3c0d9431d863a14840bc40978472025c06248a18a3a0c5c3674893802e0dcc1db8ed90932144427384130aad22161bc837d0cc7143c331488387820d7a43ec51b1da9216e2578bce902f12bc216480989ee058a401c41f0be11f6600481c10fb11fd610a81b28fc313bc2ab47d9833a0bac0cf47d38012))) (q (q (ReplayFast.packedGroup 6 0xd643cf416989ca1b643e381690fd50c9e3038141031622340c488df0aa20d341a38145069e139416c832d045e08cc4e68a6f0f7216ac23a8a5f0c1612440258a37032e09dc0638f0685b305141a784e5031622340c289990a8a15540578a6f0b56297c204804b05b21bcc3ce80b3078e01fc0418085074227fc53285cf07f50b660c5888d028a0d3c0578a6f0b56297c2cf81410312237c2a8854d0e4a053406380cb14da0d9c23140af89ca1b640a0818b111a062446f81851332029c2a8834d02f6061c057840f08ea19ec180855f143e1fb43f78ef70cd228042ec8297139a10dc1598b1314b6141c247850d0f7905161a3854d0b4639e435c4141814e0c9c19482dd028a0b640a082e113ca28dc53985a914de062c446840f0312237c2a880b71e5e19a424584910fda29b423a85eb0abe28c232bc6af081208122bfc233081e15fa32ac187031621644a080a7045608cc48d85a90c2d16fe2d38a8c8897102402587710f360f1a075c185030e029c5048639019a045426c895b0c0e062430e861f01d626544c3848b01960a7422540cd814e18e44ad8a090c0e06140c381890b36141c2df861d0c3e03ac49f892f09a6122c14e80cd08972d1c259844b0f661c6477745bf830a061c47b83090a02062c4298551069a062431d8a8d09ae1a9c40c8821104e3bdc36286310cf2157c50f85bf128518e65048607014e15441a6818b030a061c0c481170232213c2cd85070d0e13fc17e863912120b5435488191042209c77b86c50c6219e42af8a1f0b7e241231cc1850312061c453861d0c3e03ac47f88f5019a2d1a130c185030e029c504859b0a0e240c17d8aad0c0e05ec15c8a970c3a187c4aa8931053a03347598ea304c1185e0c2818712ae044c4d845fd8b42174a2ecc2a1016e051450045d38aa20d3433c818b031216fe2b88af48b4315541a885f30ce204c42f8459b8a8a0cfc36886cf091b163c34d4475814e11d4538434f814e06140c3834e88eb06140c389b2886f029c0c281871486262c08a893287a71f2c3e0861686bb0f5423c40a7814e180c11142b783da292a111c5910d3a1a7c0b8c5911551052e2c38e22826f160c111412d831606144d4889901062842053c545067e11d42c780a702e204b2053c185030e04dc0a580a708ea2dcc2a88545069a0d1c2a6833f0d722da415b8b6d0d9e19dc13e8b610cbe0d7455b427d8b1e09f215bc27f08e9029e1a3854d056e1ae405342b788ea163c2a2833f086e05c634d86ce814f06140c3813716e611d40a5854503160cfc0b883d30d9e029c43f8685110d05c623a814b030a061c09b8b730a8a0cfc0b886cf04ff17fc09840a7830a061c09b82b7014e2c04100827e814f06140c38137069a062c1a38351067e029c1f98b55095e12345ae42b7830a06242d041718b72166c0c28187026e2da42c78ac30aa20d3432a81710cf609f62f685d882e3089c0c2817b031216fc15e82b70d0a23b44dd8abf0a02020c13e81708b7f089c0c2817b031226844718a7f14fa1404041830502e21a9413ec2a504f9166e0c28187026e2da42a8834d0d761a1c27f867f0c72267c183808302e21cc441786c90c6219dc2e94475829606140c3813716e615141a3854d067e1b441e9812d0d72166c2df84750c721a1c32a447596ca0d341a38351067e081c5808b2516aa12bc5ae85fd08ea10e22dfc185030e04dc5b28b6d0d7a16fc32ac6390d0a28ca2dfc185030e04dc5b2834d068e0d4419f820716022c945aa84af0c022d722cdc185030e04dc5b2858b0b362db435e8a291646081c7208b01164a2d522cdc185030e04dc5b48185030e04dc5b285ff0b3628a4101825705162d322cdc185030e04dc5b2859b040e3cfa2cdc185030e04dc5b286bf0d822b0c0bd81890b3618e44cc88df14e6089c10186a515462d341458a428b3706140c3813716ca1a04513820304ff166c5a6414b830a061c09b8b73068e15341a8833f04fe0f4c09686b90b7e1954343865716ca087c35e807f0295195e1a3854d04fe04b435c85bf030a061c09b8b7307a6195434386810aa20d342c78657156a138c33b46578b720d1c2a6827f025a1ae42df8185030e04dc5b983d30caa1a1c0c4868111ce0adc15e8ac302f60a9432b8ac51561195e0c283470a9a09fc09686b90b7e061c09b8b7307a619543438681136a2da42e785ed153a2d84042865f0297052c5b64655856e0af40c28187026e2da42a8834d02f6062432a8b6d0cee195c34286a300e623a455b865f09220a945b0872d0b7217b4559823315551cb60fc858b158605ec1a8833f16ca087c111807f0a16100c78c4657830a061c09b8b6d15860d340c5817b068e0d4419f8189157223b44b189bb157e1364280865f09220a945b086570c0a2d742578b550e5a087c02089d88e5b16e42f686591579195e1a8833f0ca22b0c0bd81a304ae06b44ee822f0edd19562ff8351067e095c14586518262086a2dfc185030e04dc2df8b728ba706140c3813716ca2b0c0bd818914e6251c4708a7b09b2197c2488b610cb217b453b45bf83f2228a13fc54506a20cfc367827f0b3608622d0c64f0ca203fa2cdc5ff112109fe2a2833f0d9e1b4413f85d30ab909fe32789f2829718c40c28187026e2dcc1a3854d06a20cfc0c486bb07a604b435c814b057a1a0447389b50a1a) (ReplayFast.packedGroup 6 0x1fc0418929043e01cc0c381851206062c42c808512a6020c49480a703de141c0b48143128216e42e7854f0c52185a0f7c187030a01cc481818b10b2151419f81ef12a60afc04189290baa1e3c36885fb04450afe0398187069e051c0c2852312820b5436c890305f6062445b817b154624d4589829f88ea0a9454c41ef830e01cc1a78147030a148c4a082d50db2050c48182fb031222dc0c5885902f602145518935162611d41528aa482d3061c03989410582029a0a3c18700e625041a782d50db2050c0c2890305f6062445b818b10b2029c0bd81470d02141c0898953010a142c5518641126a2c4c23a41138cfa151419f8185030e029c1a7807312821a0428386cf0da216e408985d1057e0536321855c828f061c039894105aa1b640a1818512060bec0c488b7014e15441a6817b0d5a20644118825104e280414b82a5053a24d423a89311626141c28686c50f8a18c42458af90ced050e0c380731282061448182fb031222dc0c58859014e15440bd85370a5a102420784030a96185c4a985ab0b3a169c1a7891d02261ab44128a0105420a5c152890f126a11d42b887828227029c2a28185030e0cfc33e86810167141c2e586d0815f207c79d810880e7029c057807302260aec05941138316061405380af022621c40c386dd0db2185c4da85a70b52269c03d804b158101ce0c58185014e02bc08988710a8a061c19f822b044e08cc2a189810c2e167c2d480730b9a1b4436981418bf61a72039c18b030a029c057811310e208cc30b81870456150c2d589a7009616a455d834f0b3e0b4c556834d068e0394039845315f6208c0fa86ef029a3ca42ae80c7131217e413b40b3830a029c057811305a62ab40bd8187068e153405985250a5612142458491091e26bc4d58475134616544e885071402192433e8a970c3a1ae2059c185014e02bc0898aad030e02cc14b82a5053a263423a89891626141c083834f15762a5c22988231032209c0a08505135e19342e986c30c2d05060c58185014e02bc089887102f61f1420786c50c2e18c42e941078aa20d1c2a684dd0c3e285435c40b38316061405380af022621c41698aad02f61c145008eb3066e1d643ce8ef7104a3a347918b090282194c05981070eea050c7774107814e02bc089818512ce268c0c5887105a615541a88523028e179c30b85730be2041c1a786ad00e6172c2e687451351041e0c58185014e02bc089887105a62ab40c385a90b4e150c4d3804903de041c31a83c8828f01fc0c280a7015e044c2a281870aaa0cfc2dc83e313520fec2c98375135e141428386d10da617ec0a2c1710d3902ce0bd80af05a63acc0a08a01104a1c1477b86f303160614053811310e215140c3833f028e02cc29180490096150c2a585ad0b560d3c30b86ad075e19f403985b90da105060c58185014e02bc089887105a6061c204840f0a96185c2d385ab069e150c02486e4815f029c0c5818502f6061c2aa83510312266446f888d028205a4057830108ea1b6c24881451412166c2838309053e29bc18f855f0be20cc62c78760828f1c143ba86f3028e02ca0a2c18911be0c0423a84910db602bc0a0818b111a06144cc80a702f605145378233081e256414f4145830a26640538545030e0cfc0a28309060a141c4ff85cd064f1b4436982d98bf62cb20a2c18911be0c0423a84910db602bc0b48141031622340bd81870aaa0d4418f855f0be2051450082d9104a27940248af700f6169c1a7820589ca1aba0a2c18911be0c0423a84910db605a40a0818b111a06144cc80a702f6061c115822713ca27fc0a285ab0b9a0d3c52f850709ca1abc204850d04090c7e36d87d70cde29cc40585a9140208ac4f24301815e05a40a0818b111a06240538551069a05ec180831f159219ec2af857f14de1ee457a431f814e0c0405781690282062c446818911be06144cc817b030e28242cd85070dae17f45378233053e2804295848b104a29b4357861d14e502be0b48141031622340c488df030a2664053817b030e0cc414b82a5053a10dc23a8a371626141c28680af0c3e18841a78a6d09ca122c06586af0dea208c024804b0f8a27942a5840f0b5629ba057c18911be0a9423a8297086e0a844e6832d0aa20d341a3854d0f721bc453786b9015e0d3a0b4c18911be15441a3854d0c0e05a453986b9063e0a5c15284370de211d218fc3470a9a181c0b48a730d7216440c488df0aa20c7c06380cb14da3964231431f8316223419389e5045605040c488df014e05ec18f85330a56124408384750dde0c0419b431f8316223419389e5009208ac0c488df063e14b4797431f831622340c488df064e2794365810682d3062c446832713ca0124115818911be13941b3847509220a940b480c7063e1f1a0b4c36708ea1824536860b146e062446f82a502d2062c446832713ca012411586070282029c2a8834d068e153413b8469031a0d940f78a5b16121d6a1b3c6070316223419389e5045602bc53786d90282062446f80a70aa20d340bd867b06021ee42b789cd14b60a84584833682d3181c0c5888d064e279411580af14de15441a68a5f02d211d433d87b90ade27244e6416983162234204832713ca012411586070282062446f81851332029c2a8834d068e1534305860909220a9451b8a6d02d2031c13b8469031a)) (q (ReplayFast.packedGroup 6 0x16ac48e80af0d59050e0c384d709aa18ec2d3893a822708bc082c143161d033e0c5818710a605ec2968409127616ac2d3891d0c76280441286ac819b01cc053806b12b60a942488551031606140c3854d10ca23dc26c80cd0a0e05940a38409081e26444cd85ab0b4e150c07282dd00922bec26f8f0707aa272c4ca40cd830a033c4b2818b10ca01cc03580a70a8a0cfc0668409081e2b2c4c8899b0da61b442ce85a7028103364ad818503162194117818711ee136415284910db605ec1a3854d15fa209429d84ad0199033e0c2818b10ca029c0c3855506a2033c573822b044e150c4bc85ab132210240b281450b9a17c2067c06b030a061c47b84d90316219403980a712b60a9424886db02f6033c28384ff020a263c089814702ca102420784031322266c4c985ab0b4e1c842a1863b12f20b7435683071d7d0596053806b030a061c283814709fe23dc26c807312b6124436d817b068e15343e2882308a618ec35c85910c061a7a0a3c3470a9a19f435c8a8c822706140c5886502f6157c2b98146820b103408240cf80d606140c388f709b2062c4328073014e256c15284910db605ec06781130abe05140a3c7e9133505162a2833f0bda0c9a089c185030e23dc0c5886502f615541a88113133617c45658104822705ec085c40f020b2bf429d40cf830a029c035895b00e6151419f852709fa13ec4c98997019e03ac4cd81050da61b443278591028904160c2818711ee062c43282a5092216e41d78afd0fdd03ae2aa83510b9617c2067c18509f6265c2938545067e157c06785eb133617b436986d10c9e2cb2067c185095a061c47b84d9068e15343f28e77019b114c31d81710d7101ce03580a70aa20d340c5818502f6061c0c48073022a136408b8865118a267406780eb056619ec3dc898f0abe03344cd8ae7091e1b7450f87ed16121f1414b84ff130a10da075c0cf00d6029c0398115030a045c4ce84d9030e15541a886071412166c07585070c7613fc54682e10d5e2064413810506462b9c36385710b7217c2082c60700e6029c0358117022a06144ce80eb0c760b8426c86af10423bdc40c8827030e28242cd8507151a13fc067818b10ca15441a6810506421b1431886790abe15c406685eb133504163038073014e01ac08b8115030a2674075863b05c2136435788251046061c504859b0a0e1b5c067817b140204141818436820b1b5c0c28189118a062c4328551069a05ec1a8833f161228044c783070aea25e433c81ad0be61942067c06b014e01cc08a8185022e26740c488c509b2061c4b281050c0e28242cd80eb0a0e18ec54682e10d5e207c79d810b132a18844c380c9168e033c3994105814e01ac03981170312061408a818b10ca08bc4ce8551069a061c33b867b019a041405b80490096150c4c885a50aba191c32280fe820b06140c58865069a154433d80cd0abe0624462822f0542153438186691e761e1c3f6810b0bd626544cd856f131e123c1c48a351ddd0336207840d133615bc4c7407380d6029c2a8834d0316061c0a380cd022619ec039816912b6214c0828165081e10344a1856f127105960c5818710a6243411781ef016904160c5818710a6243411782a1030a23dc1a685510cf6157c0bd834702ca088c4a186dd143e15fc3f687ef1e4624dc08281bd018e063412d8277125d088e2b78bec83df062c0c38853121a08bc1a685510cf6157c0c486690fda17ac57a894282d30d342a8806b019a19ec2af80a7031606140c38189023223bc0b48af5120905a60c28189030e029c0358119114e062c427822f0542103c50f87ed0fde19a449b80b5003206ea039c0a700d6051c1a68551019a19ec2af8073056605a40c58185030e214c47b89430466103c50f87ed0cd2020405a4169869a154403580cd0cf6157c053818b030a061c0c48119109e229c48288f9081e287c24781678fda05363b48386828f06140c38ae10232241a089c06b0aa20d34066867680e701ac2a8834d030e01cc4a280cd0f7101ce03580a70aa20d340c281870232241c31c87b880d7029c2a8834d0316061c039894110b201ac1178233121e185c08984750f7215c42d08678822701cc0358187065a062445b8491021201cc0358655069e061c0c588590456246c05389410466185c2d5894d09c210241948335030a240c0bd87111e7639dc3b986ad0a16044c4a9414382ce3c54084410789220a9479e406b830e062c0398859030a240c040806b030e01cc4a080a7030a240c17d8189116e05ec1a3854d020e19f415c86b90b36141c36b850d04c20a7a083c06b0286061c0398941030a240c17d818b10b215441a6817b016a19a4083814d08ea19dc0a384dd141224c456682cf066d05360c3818b00e621640a18189130622da083c187031601cc42c8143016a19a40c488b7020e260c23a410780d6061c0398941030a240c17d817b028e05a419b82d1059e246c49885a3029a041a0b4c187014e061436b8acd02e2141a0a3c189030e01cc45b8297053a24d44988b13020d01ae0a1818700e62504053818512060bec0c58859028e148c0b481ef0a0e088c05a86ff057e209c03542bf82d2061c0398941069e0b5436c818512060bec0c488b70aa20d340bd87010cd239dc19b86a9054a181c33b8474844706140c380731206062c42c8351067e) (ReplayFast.packedGroup 6 0x6dc52e444b83da1d3a21bc2430215104e01785310069103e3c58822881b19742b64409836e070a201c031005e0dfc0da8a6287c72a4c0e143cd8dd6070a1e4c75501a50f1e2248a3a80f308e41ab407580ea01e427b815e875f163474343a58e720d7e3bf8e45147e0d7a1cbc77f0f5a0e26736836086cf11dc59843658b1a162c669434f938e0d5a19bc58b0f95096e258825a866b0a34767432d8b0e1f52194c30b06ad0c9e185830486470e5c1bd432185ce057a18fc58d0b0e333a184c3b914161be2183c29902f10c1618681b2860707240d841cd839a06c2180c46b16610bf67288e3b0f82064c1b085670c290bee258858d1cd10b762c58ce285af0b0470f42d5852e0dea169c39508e60dea168c4e709de0eda15fc58d07510ae61f7837c85670fbc76342a59cea10a2150c5590efe0a5c14a429f910a0ee214ec37f03490a5e2358828852b3b441b0426188ce151c232425b97820e9a119c4af0b1239a2118c3ef1e6908be31b861484570fbc1bc837d076a198c1dc422987de3c02113c44108863232111c4a307760eda0f7c1810c8101162c1804482d7162c0b541538076054a0b8c6db046105a6167829482cb0e2c1e6414791260ed2008c06b002103ae20880ea810308a40404145855226e20a1c3cf13ed05062c98a2c8233163c33341178b1a0e9208ac04113cd044e302825680db13cc036410b882e0312084c3cf08f1041e2f68578820b0a2408289c704a50416144825304ae0b8c13b40eb88260dba067c4cf0a7a1332066c20f036503260868ef50d6603e205bc293036502d62ff828d04a502ce2fc862a815f08d410c40a7801e07d40ce40818b8217a2039c237062606b410c406b8a8a06140c3833f014e01ac0408117023202cc28380b500e6148c29384fd11fa02bc48482d50d5a208477b80b70da21b4c2c88140816f061c0c58185109e16e42e583af120902be0c28187014e02cc2838171068e153405740b5868e153433e8aeb015f166c35c4073814e020415d8185030e029c059850700e601ac04081170312046445384910316213c36d8545067e02d43f780b70a860b4411580af0a5a135c26a890911f6169c48285e70b7205c436840af904a06140bd81870a761ab40578908816f061c0c58185109e05ec05b853b0812103c47d85ab120902de0c28187019102d603980a700d6020408b81850312061c08c88a7054a062c42786db02f602dc2a180b50193135c26a89090b5a23ea05ac0a7030e06140358081023205ec03986db022e062c4278189114e0a9405b85430166141c2488545067e02d448485a30b52241432c85b915521b4205bc2d10456280205ac073014e01ac0408117030a06240c38119114e0a94248818b109e1b6c0bd82d50d5a2804411823304561f144828543081216ac47d40b380e6029c0358081022e06140c481870232229c15284910316213c36d817b0d0e13fc17e80b31212135c16a86ad104620943e28a010812103c11588fb120a16ac2a140b381020bf403584ff0d0e01cc0538117030a06240c38119114e0a940c5884f0db605ec05984d511f6169c2d689050a8608cc168857f1402158441888f90d8e1b142de863311fa0dd448040b3814e01ac0408117023202bc27f8073030a06240c388a7054a124436d817b0a761c640c28189030e042445340af830e062c0c2884f0812103c47d85a7120902060358185030e029c0408a09015e04542cd850709fe062c43284d90c0e01cc4ad84910db605ec05983bb0812012c22587c5096a12c44118afb17e21a9c03d85f70c76168c2ae40b380d6029c0578115030a061c0408a090b36141c27f818b10ca1364039895b054a124436d8991016616ac2ce854305ba012478380c9130e137c2ae861b132902ce0c2818b10ca05ec4cd8ae7021502be0c28187014e0204504859b0a0e01ac47b85010316214c303807312b60a9424886db02f602bc0598943016a0ca411589150b5616a449d86570c7502d60c3817b12b6062c429818511ee140405989430612041420480cf0b7e24ea059c233081e0412057c185030e23dc05380811412166c283830900d6062c429895b00e61b6c0bd84d709aa134c0a1863b127624fc4a185ad0c4608cc48a892f05ae041a040c0a700d602cc0668115030e135449d84d3127e062c42980af128601cc4ad80810316061c429840f04660a9424885510a9a02d438186691e761fb47778a1f018e15842348365127102ce0c5818700d6029c066811510a602bc4a1840f04661404039895b054a124436d817b020902be0c5818700d6029c066811510a61404039895b054a124436d8545030a05ec19f8143015e2434059853b0f8a1bdc38c88230226245411580b71276169c075863b123a19f433f87750a0e0c1436885cd1241044e0a1818712b60a94248834d068e16a431d87bb125e065c13b80c71ddd02de0c5818710a608ac02680b681d7050c0c385ab0b4e2474356863a816701ac05380cd022a061c057890d0316214c039895b054a1b6c0c284090806103449d893d127216ac2b9891501d608ac2838309028e033a057c0a700d604540a1818b030e214c280807312b60a9424886db0a8a06140bd833f02261024201893b127a169c31d80af0cfa19fc05940af822a061c0c5885302f6256c28081430226102449d85a70c76))))) (q (q (q (ReplayFast.packedGroup 6 0x21cc30780e3103e3a643d88263089a063c1ad885d005a219a072c011007206040c1817d01ca20d442f82f10b9903960088041007200040c0817b02fa02f4049815f05e2281c33381f7061e05840a284f90cc20d5c18b80e50502232c46488cf11aa2314342869a8503009c06b819e82bf0044049818102fa22fc014815e845b13dc0ae83d901b20dc20afc17d030222fc07a8376802308b4086822d0022006c352815b02ba0d142a480c480230a0411682ab030605f442f815f0d5e03d40ad815d10de0ce41a282e705ea0bb427984ed10ca21cc431886d0cee21c40ec860f084e1a144308bef17ce004410f415f830605f4002815f1e2221a20afc005030605f4140885f045a0aac351886505ce198412488630d5e03d4190886f02be13cc276886110da10cc43886a9084e21740cd818f17011abe086822c8d53060c0be886d077600b40e2886706da0d6c585820117251a8e140822d021a05f40c1885f03b2218418982ab02be0d14144821882bf0eec0bd823b0d3e057a140c22d05e20a0477185cd8a5e0cbc195818302fa056c51c8161018e035c06c887109f2218c43688730c1e1a8c432830b059a19f42e646a38c1e14bc197832b0d0a173677086aa845b06040c1817d106a08b4140c2f100ce1a8c2a48160845b060c0be8181106a14e4199832f064a14a40bd88bf0d5223140ec88c100e60c4c11c821f043222f42dc81a305020d5c17688c3031e06e43a187d3169220ac3f382c10d8e08b446b85cd11a11aa60be8181030620d417382490c521a9e03086a580aa000a351c0670e151a1e0ec88c08c531a1c0ad406980d218a234fc4f90b6d049609284ed0d3b0384001469b87462f7234bc02f055208f2344c62f086619a442246879dba001c07646818006007c1bb46218846188233fc18302fa13dc276886910e219e61ad8427177919de07a815d09da10ca334c669177a2cdc2248be68cd319a45978445178919a622084431681187e2fc82710c3d08f61788357047a19a2338c23f033919be11f8243033519a611f802e8ccf0bc402d815a8cc704340734659830205f474e88c28caf0bb40b14655830205fc0c1817d114e006c4274329854e0ca2329c5f9123d19462c785ef0e551936109828e8c93039c07684f302c1191e2fc82548c8b191432384b109663772323cde5096a3752322cd551a9612bc6a446438c8634e469984af1a61190e75284b50966365a29bc5371b9634fc25a8dba8a6f14dc25984af1a7914de29b8d468c8317fc23e828d0cb518ee3c887dd0b8d18e631b8daf1b6a111468246378c6e3a9c68446378892110c6e3429b859e0a6a31ac60504a518ce2ff82568c5713e40b0462989ee058214dc29b0ed5188e06b815e8c43091c062461f8ef2095211dc31304760d5a30ec49f0ce5186e2d985af05e70bcc278c4f10d7103ae0758b848c33139c249850f0aad0e9e1e083a68c2f147c1be460b895e1624344460986e20dbc24987e08a1708041038dc481bf0964168406f80de037c404416f8a1605ba1dbc043076d12f61d084bc88031b6439143858b160e121b4c58b06d1020620080808287164c0a140f3801603ca256c043095917f635886968afb07441cc857c8bf70744004819e84471ebc3c082228be70fc41bc45e79b12176600c8cb0853f010414f45d587b60ee22e9c5ed0aed0ade2c382b685a316642fa82d0895b166425640d584b203522e5c65d0af916fe22182328b5b160441445ab89661cea2d4c3c11c85029e0e880a68b4f163c2da44bd897a16246b945a583ca1d3a295c5890a55168e28c86cc876f164c1db45a189621ebc3cc87f08b3f197c308459d8d7a05aa2cdce6713f115ee2f6857a8b2b16243ea42d18d620b422bfc44915a9149e1008cd685ff162417f42d18c5a189c16885268af3160c4af432388e60c8a27ec58309f915d62fa8b2c8773110c1dc83b48ae3110c1f888e507730ee41dd84a31cea27e21e4c3c913f115b62c585871c19158e2c5858d1bed12f62c285831ac10ede1f383ed0aae0f4425e83b68a5712bc2958a8688e30f040f689d6881b0964206862a871311041c444318f6a11c217fc4af08620bfa2a7c0191911152e00c8c8e8a87150c1bf8a9e8a8f1624257873a8a87110448881fc8a6f12c46e045338e560682296c4af0a570f6c5e7452789361182292c4b30a470b044b045078ac60eca282c3f106f9140600c8ce489ff0dfc74544fd9ca61ff430c405f8e96017a272c443150d138600c8ca689bf180c7484483896a0e9a1a7c019199907062cc8e7880bf1f6424181c100be06c40cf823506260d3a26ec3f916750ac600c8b1481ff0ac424b40b7803232a204fc0ff016e027c79a851f1da908ae2cb822a813f3cd407f809f016d0a4e23e89f2850b0a1418140ff852611f45f681b1005a03fa26cc0191921135e22480d489a716143ea43f7840e38721f5c3f707d6155a223c35f0ab10e0e1c1844706c1133e2c283e11c8113362c28558895b130c1db4491896639a210ac9f307f208543fa8a91141e3cc2247c7ad0ffd122e189821888cf0064646429f822a0a7a1b1c443072d0b5622182d508cd088e1b1822308590b561bf82d4853f23941f8829e890b1114216447587760882234c58d1ccd119e22181a484171d7410541fd888207f217ec44905f911961bf803488a7) (q (ReplayFast.packedGroup 6 0x104c000812502be20f441c883f109220dc426818f0d0a04a206bc05d0042004406c80d701b2019c02e80110302060c17382f501ee05d40718069013204940018ed30016038427984330245038e0088095011e1a0206cc06700ba00840c0818300da0d1417382f50916057c034406d802203dc06c806700ba008418a817b148201b403c83570242000c00580070dbe202427984f90866038c091c1810306212441f8847108a213421386690d0a28245f740e5846e00ba06cc05d004200440c0818306960d0c15682a91482035c07b84130016001c36f854909e613e4062868881af05d403cc15b000e1922036c1230c5101a641d883903b220fa033c05d0042004418a817b05e2019c11e817b00220c54010805d05e2019c520818103060d5c11f88490a5e0cac003806d0dbe056c42284f90222048c426883f0d0a1ab407b8819108e1edc06c4067869607dc004814480bb03c40084021802203c40028e310d4e00140088315030205ec0c18697005e20e415480731076076441f81230cc20c740bc8003048a145428f805d007a212c2ee8849108621042e083a317a50046033818302fa06040108835002201a4004814501ae22fc11f866101ca06040be802100d200240a28183106a035c45f823f02f60bc41ab831700f22304008802b03a2231c762829101f618840858a25092e234446588d30b8215845fa40d780d200240be81810042004406b8eb9118a055434340d783ca01a40048145030605f40c08021106a00440bd819b05da01e446081d91d722312034c18302fa060401088350022058c09388bf01ae04ec17a82ed00d10556762807282770044010817d0302058c09388bf01ae3ae4008802102fa06040b18127117e035c0c1883502f623140ec88c100f20aa4072c465118e14c40728ecc824f0bc40fb40d782fa06040c18835003a22f400f88c7000e002c000817b064206740aa82e705da231409d88c303b2063c4608b29024e025c468842301ae233430c837681af060c0be8181106a0d6c22188c91702130406b419d830205f40c18835003e231c00386df101206720b1c18302fa06040108835068a08fc11c88bf1182076446281630016001c00f86df06422024463819d89e623241ad88cc82c73ae40084021821a0082093c333065e159472a840a80f30c4c03c40d7883a0f62010c067154e0084013801b00ce00440938163033e035a0b1c4f302c60d141788003007e057e0628621083a16da06bc12701ae0084014801b00ce00441b880f502fa06740b182f105ce25c44ba896f12d20394219897302be19a42138685083a0f645f7804305a1067607a84f709da0554219815f047e07da0afc17d12e225ac4b689730cf225ba093c02100ce0aac0bd82ed10120a1c1ab823f01c7091c2db40d7804200a4013801b00ce0aac0f280d705da195c40484f317f206740bd817d06420a1c12483570472057a06bc0210036019c00880d70042009c00d81e5033600a4033801102fa058c404854909e62fe419080e3024e00fc774815f889a0a041ad830e82b320643b282c281af0794034c2e71506156c2d880e51d9a1882010c06701ea0aac008818302fa21bc034886101ae055417882e705ea0bb442f88650042127475841298372236c356402182fa060c4318873022214bc195886d0c1e008407288710d0a036420786aa81cb04a4001402182fa060c431887310da183c005800900420c8442e818f16522e2c2218b810bee18b206cc52f0a521a1421384b881af0c4c0bd8163101208ec1ab84f9046a16da034c06701ea00440c1817d01b2035c433802300d1035e0b184f310120dfc5fc80d681b30bc4173885f03b2219206bc17d030621bc0b189bf09e621b4219867e80d305f40c180f510de0444297832b0a523ae443281d90006217c09482f110e2058c27984f910da21cc213868509721edc40c86ac80cf0a64008c0e514a6039403480111da6060c0be815b05e2038c42f401180d203940088181030605f441a88bf00ce02f4178815b0fa207da034c0e5002206040c1817d03ca01a417680d7106a02e4769815a81af0bb406b862302b613dc110406981ca294c034826300d203940af815901c603620afc4f300d203940c1817d01ea19dc071886d10de000c00580230cfe219a071c01b000501a607280110302060c0be8835118602f40af88c503b22304189809700d208b427984f7119a038c464422d81ca3b4c0ae40e382fa060417a88d501c6206441087b70f3a1a741dd817d03020bd446a88cb0a7214bc294815909da0ecc46783a30d0a2ccc25b8443078901a60be81811196060c41a817b00d228e40b0835711920ecc46784f309f20ab41d1862f0cb22f5a0afc2e70c510396008818102f6060c0be803901ca057c41a80bd012223040ec88c505ce0ca4314415f81ca07940088041007200040be82ab02be02f405f8091004e00a4330822d050204340ad815d05da13cc0cd836d061e0c841ad844d931e07644bd432195c607b45bd430f932a07644bf428192fa07644c8415f802200e40c1817d02be21a427b8263821a05720afc17d03060044072803901b20b9c43281d910c202744358041021a03d40ae886f09e613b4436867710e2109c1d18bcc81b314d4297832f0656060c0be815b02c2031c06b80d909ee13e4431886d10d2) (ReplayFast.packedGroup 6 0xeec1e08373172904b62518019162a2b4440683bb07820dcc586412b94260ea41ed804c825307b47264127800200c2092c3cf06dd04860c4818b01e502360008545030a061c2a6806b0266131a042c01915a101360c5818502420134042804f10be023443a4085831606140c38851011a213a026c185030e0134042804b11e10486092804b024104960c5818710f2013c42a40af8a8a06140c3854d015e131401f813482470f841038136810316340ef407180e21d2c0404121830a061c492808311f9030e5cd8019162102060408e7b015f15141a3854d067e0482040c081030a062405780c30262181409180f8815f0204038833f00fe02bc00c8b9b1756163419f8735068e0d441a682750a8a163c09884df09c618142fc86cf176e2e845d882df088a14b2091c5450a9a137c09884c5049e01aa06bc18b030a0fe405140c3831606141a8833f04362c6401f80a0810315141a3854d067e035c040803f018618142ae859102430b34265806a8187035c040803f067e0d1c2a2854d098e01ac73d82cc8103079406180710e6a16e42a281850aaa06241fd831f160e2bfc10181df0e9a1d4c3008f3501f603e43fc87ad162a2c842358279085618fc21d84450cba020458e40d783ca030c038873506a20cfc2dc821b031606140c480a1063e2c1c57f820303be1d4c3d68601162a03ec001846b002e275421540c38a8a15542dc807f07f60d4419f821b0c02030c06b81150242048c165801917362e842578bb6824700645cd8ba109622d3208ac5450a9a131c16584c481af15142a6806b0ff61312061c071031606240cc8197005d01de2c38b6280e301c41a8834703ee062c0c3811500ee00ec061859101ae1572090c18b030a1d24096411586a20d1c00281f6818715142a684cb018501c61a8834700e207da07bc02f0732075a078c5450a9a15740e08605099103961f9821a81c7062c0c4803081b3006408a8afe818701ac2a88545030a0d1c2aa833f0185035e2a88545030a0d1c2aa854d067e180c30284c500d6030e0a982cc817f062c0c48402817b115c22d8556816717fc12940998bf23a2204bc4ef08c5024603381b306320d5a040c271016500de00b81cf0ce200da036c3c11c7d01a624f8e2880cf06c411b81b280bb1644289405785120942015c67b091a17c2014c313061a0cec19c82770bf2095a013c31501f900861b78460803f0f6427a85b0803b0b1c3fd4011803a03c400f801102fe060c0be884f0caa00840488002804305fc008817d003a060c427802711de007c05f80bd148e195403f85390a6a0ccc197852911e600a448280210f4200ac03f83870f1a24dc0dd820307ca015a015c55f005617c447e85b907c900860be817f0022007400f8655148e060c427802711de14e429a832f1d561e1c01088fd00ce017448586310c96241c2b3866c804305fc0be81830042213a015c55f0ace00aa033c787002205fc0be88f3003a060c427802711de007c523807f0a7214d419285290b86017431886c9105a1e8c1f2405d870e157c2b3890709423bb2014c17f02fa23cc0c1884f0a7214d4199832f0aca01740dd8203005101762b287430fce020402bc8fd0043024c001401f803a004429c833302fe060c0be8021003e213c52380270c4223bc482856500ae23f40858097047e23cc478805d0e861f9c2f5405d86660cbc0dd81bd040207b456740578aca060c0be817f109e14e429a805712160c5c0b38081141a23cc2dc8239043d015e2b285390a6a0ccc2de802982ce17a2010c01d01e2008400e801102fe060c0be884f148e009c06180c111de00a42af85650ace2414015c9070be212842e48782805305fc008817d003a060c427802711de0304523802902fe05f447785390a6a0ccc19781bb029a1d1a014c1a30916069c4794021803a00440bf818302fa389c010802906f1008642780f710ad007e078801d802200840bf818102fa229c07b801d030620cc001801f115608fc02b810b0a620dda00fc18102fe00440be88a70042007400181831066007c01584211152017431080c5117208e445681d9116204ac290851f049222ec2ee88b5115e19bc2de818f170d01760bf8181002205f4453802101ee0c5414c861702f1007e0c0817f002205f4453802101ee0074001803500e622b40ec88b10256147c1bb401d82fe06040c188330a7214d4002801d003e22a44598621117215940b3840a804305fc0c08011030620cc0be88a7012a023c07b868080230084008831502f6019c15382ed06ae017405e80690242000c008831500ce0bb40bd82a706ae0174123823f0042001c36f88090d3d01a60bc853d02c10176036805d00220bb40c0818304920c540bd82a706ae039411e806880db0174008802105da29040c0818310920a9c297832b064a002400386df049209dc0ad84f9107e181c088884d0d0a0564355406780ba00442978333065e0cac0c0818300ce035c0d1806d05ce0bd406c812301c620f441c883f00d220dc4268099031e04940dc88490e821a1458d40e381b2004407b80e28247036403682e701ae019c02e80110302060c0d68069011e007400140d980da0bd4173834500ce035c0d1805d0042004418a8181030603640398069018a00742a0800301c304840bc40d980220174010852f06660cbc19581810306))) (q (q (ReplayFast.packedGroup 6 0xf042c682c706be06d43a981af03f20202163c58d07820e9452e42c3800a22220cdc2590c26066a075c0eb04a50ac62c786648287050c0d7403b9d9600fc01d8c10855b0f841038e7e8557070c5498bbe854f11f43d542a58b1616346ee42a387c6121214acbb3090909561dd825a849b09541268cb284ab08041038db2840b189c316849b1dd905fe23e8f3502a6043428f802681d7081412b40e581362d7a015c343068a05fc2b7802a8167095407280b28133002c3d5839101d60262148c589136d0a3e2c4885a851b0a3440e41838016060a0d3c45d034d030e2c980c2817f010405f405f8012017a03bc32d0dda01da146c44f002e0dcc76c88eb0b6e16d42c7818085030a2407e42759e42000c018803d1dcd09b62c68dc084cf0c6418980f884c7145c28c85d6849f07b40a541bd884606f2126c203198d05a617b8168849710c43894241848217c2124c4e90a1e035a0c1c39d1442127401840af851a17fc05781830ab9036e12880db0005091e0038ec4848b099c13680ca847f010407841998efe1eb41c44161870a0b040b04179807a295a071c01302f100561f683e7002a02f40cc80e306e5049e0868126847b0ec41da8043099108ee1ff86d70a12136c24387bd0f3a0a8a037c2ed00dd08463028289042108de12f8ad5036e0f343fb42358d6e1894177862e845b17d42c885fc84570ec4095837c843f0f9c5c2421184a6044c102c2e3064e019c102401d84d60072012c02515a908164e380ca837f0dec01681b0828f16240a34179837e0a24137817882c70fd40b140b584e602d20ecc70d0efa0a520e4c273139d07161378eae8383084414741bd883a16ca0ddc5850f0906e602085e4824310e421a837d1456144427381208307156c1be865b0a3a0c442e8869482d30b3c0b48767058502560058b31168611e459d849309de145c04a80d681cb0c2c0d0819f055203920b9c17308a2060a0d6c47b07da0dda0d3c5f90c5a005432380ef05d23ae4315419d8cbe3cca040c1ed0101066e124824b0a25066600a836f06e2104405e418f89761a4c06b841f0bad062e012861481d33b9407441898632146c183418786720d1410f418586361b3a09ac5af143216ca04cc47b02690126024809883070b841024181848a15cc401417f8ade288a03dc07b0c4905f620c80d682f7142c65b413b851204ea0bcc1a1033e094418280e482d717b478f41678d1e078c35d81f905bd0596376832c82c70fa406b4027804e05e20b0c7530e3a047203cc1750265016e000810d01ce016c178807882bf05d407d415b83da06520acc58307c218ec1d441558d7a0b04101816a82a7043407d414d858205aa0a1c1c50392032a04ac41107360dba019c3990065015628f8095082e0c740bc8ed506760cf418a80c51dea001c0868ed300aa00f41fd8375036600d40a1827d03ad051e2578e408287001c74b40498092187a09dc0490ca504d60248608817b012405e412d80920c22095c0490c3104860248a8a81230124048411580920eda07bc04907d503c6024822a81cb01243bb40e38092059206cc049028d035e0248556819701241ab40c380920f3c1b9836b00020e3c1c6838b028608ac0a0855709d616bc2da8241100502fe1f886e0815f0a3431940a3879e1b84000836e811b0f3c2c985ae810f285c3b8408583da1ba452e40838782284a03dc55b0b6901c62c985b480d70ad412c8646809b39440e1404b8886245a024c04d049a020c02480390186062c0c3804d00e2012403d83bb0aaa15140258551030a054c0c480fb08d609340358b4d0c022a6c5d0406b8316061c0268071009201ec1dd8083007215542a2804b0aa206140a9818901f611ac300801916022a6c58a4049849a012456f8085009a012c0358185031203e4300824f165a02ba041c185009a01241a6818b068e0d4419f818901f611ac30080f31da6000c0028ae915ca2b5c577858d088620a2024c18b030a0d4419f8049049a020c05080d70435020e126818901060d340c58351000203dc071404982420d4419f824d043215342aa804d008e0f640418071009601ac15a818b030a061c0248b0516222c340f68471078202fc43b89df0682201c0008135164501260c48185009a012c03580f9049e0d4419f824d043215342aa804707b201c42a2804902620fea041c04d00e2012c0358185031203e4004824903410136025806b067e0d1c0418043059a06140264083809601ac19f8347030a061c09a82cd009b16640c480f9049e1572025c18b030a0d4419f824d011a012c02080a101ca028a025c601030a06244f88351067e093410c808d0aa20d340c58187068e15340c4804d01e60024003800508c207dc041804b162a2bc459c8b83040207b44f088d90196244a025c54d0aa2118406c84a300320d441a381f70316061c5688b05161a27540f6804b0549020e1a8834703ee15342a88461069a062c0c3833f17422b7c5ca827516f2110c0f6880f00972464025887a809b02342c9848901e101260c58185030e01343af808313be012449140838106021c4d2408d849a128c2a28185030e15340c480710c02131c26281151d92023401f803b01f611ac061812d087604ac21d84a3056211a4214412b86a20cfc10c8ba1160e2b7c2c684290f521e4c095412d894604b45d08adf101a) (ReplayFast.packedGroup 6 0xa2401640e18faa28ec37583bb0322079415840599a62026c2ba8d6100b20cc46ad40599abe1af402c8e530faa204c375819304b202be2fc864704a6081415a86a10d15029e0d781b103f209e409b8aa109f901a62bd8069020d026e10c8d5f01360b8c6ae409b836a01542ba8d610136356c0d781f9041e084c71682b5048a191a04dc0550d7a394c3e787fd12ee01646ac81b5035e06c40fc82790e0d016602a81cd04f20c0427e405580b20a9c02a403580162c5c01a810f012d01ee23e80ae80b3015403d800b043210940018049014e002c1c880dd08f2025c2398183093a0ddc02c803701f6026c08540a78016000c137805b103901ee02a800b000634c40538d591abe34f410c80e119da01ec17b8d5c80f701541c882191a7a01ec06e843b08b2115400c8829192e11ac11440e187220382053c09500a901ee2fc807a80ab34f46a48055014e33b410c8443072e156400c8c97052608c2053c17f1da500ce00481d11676029c74180330126188202acd3d0456015410c8d491abe35740ea8d5900121094001818f04f20a0c1438675034e098410c82f108da11bc235865f088203941bf814f0ef61dfc3e187f90ad218f400c85bb192e27cc6ad40e596a62d5c54083770702039407d89ad0032043c0b68c971e1e03dc2688712834f002413781a6831f08646a48425031e098410c8d5d1abe07546ac865f0882075c1bf861d032e06a452641d7843200246ac84410032325c5478d5b0b0e052c52c8024831f00240c7800283ab17ec1328b31163e15f202ac22b1aba357c6988055043235246988d591a7a06dc0cb837f088208dc67681d39da603860938b1701c2090c15481d681c33b4c0038ef5158e11ec0704197829e1f6c75d4055845635246ae821916622cec1cc846b045e33b47698b17021a015409381b503aa074c1438093032e032c08582590da908be10c825f055608bc0da85ca80ab3b4c5638055024d08ae1158d31046b0024024422b9a7a08ac6ac81b70bf2006464b8e33186e3bfc2c381311ab508c62c38d5a8457357c6a485f9046209e45988b3b0732157423585811ca61ff431f865d0aee17242c8822a846317e410c81c919da110c598855d08d616b2115cd5b09fa3582114c0f706ed08666ab81f78c0a048623b8120832f064c39c87371ca21eb43e487cb00c63aa42c086830aba180c6b0417f88fa3cd40bf809b02a5063e004826f00b606820c2c477086505861838dac82831474366412d853a0de2013c02701f504ae7498816824b0c3410d40a3882a107c05141058b26186a078ca050145036e66b8cdd0d7a336a06bc13f02c1032602180c90b26010c08a83b48193164c1e883cb049204b2058c59301860f3c10f812b02820ec400083750249023e762803f016101ee2c0855c809711241e9402f82ea03e401f89ef0266094406d82ed137d00b61288007021a3b4c56380c9011e00c2015c3ef06fa11cc23d83790462061420f80d708d603c4021837f0566063c2cb831707a20ec411584a3018600ac21787a7066200b4017804b063e0ae46f5404b8572379a017c2b91bd900b66a68d51063e354a015c31907de0df4239847b06f208c40c2841f01ae165c1e883b109da08ac52484eb094617bc11f82290c4211ac078804306fe0acc0c789f5005a01ec015804b01fd00b6235837f13ea17bc02f85b5043200b412c8197005e040c082804901fd041622183c881ff34ac15c8cf0805b067c01682de8057107c31785b5005607da03dc3ef06fa11cc23d83790462061420f80d70b2e0f441d884eb045617bc18b822901fe041403d823503ed041618c83ef06fa11cc23d83790462061420f80d70b2e0f441d884ed0456292427585ef0452063c11f82eb06720bbc0828218857312cc2c582c1138624ac3d486bb1c56177c0fc836885670fbc1598379057212542cb83b108f60c82159c2b3031e0c641f78597047e128c0788043075a0de415c837f08d6143c26484eb05ca0c5c2da805f03ca08c40248329063a162c16083850ea2204c34786bb125a177a194cd6b1ac6359c6b4858b063e1f3218eccdd0032372a16fc267050e0b7c18e80f885cb0acc078803d00860eb415c850f031e132427582e505d7165c11881850bde07dc2da42e5831e03c402182b30572143c26484eb075a165c2da818f0572143c1f78597047e0bac172834506723abc128828904310c9600c8d7e84c700b407c4185831e0fbc2cb85db0bae098c0c242198d9e08642ef432187a20f2c06b431f8ff21f0c522418f87de0de415c84950b2e3a440c783b107a205f20c7c3ef06f20ae424a8597097e063a0bec37906fa11ec0be431b8032330a18cc00101e10c5e1f78597023205ac2f68263062e061474886910b5e0f2c1e88379072a035a18bc3ef02d60ae4327813084c7165c13182b8862b0cb4188c1ed0dd61bb4534430f833a397c52a430984e6191a04bc371012e0dba183cdb9095e36ba182c019182d08be220822f149d0bde222823685eb006460942f1949e123c4e041a7834e126422f84f30cc50abe0cc89fc81c3043409380350486023c0eb833b055e038407342e9800e09cc75041a7800e3a8209cc273034d01be00082cb145e12b4261806f02710b9e37188a106f90b8e0cc855885b7185430882db0d590b861bf8b1685a329745338080859f)) (q (ReplayFast.packedGroup 6 0x7b403b43198886340218bc3e1051d0c462c482d1895e0f0471e8e5f1e5503d62c6829a81e71f5437586ed05a102762c58e0081270b8c6df405987220dec1bc8059013a024c0d980f501e508061008368861f16242c28e0c861b1c7c2d04307853631e2180c4b5058239ba136c58b04d90bf62c3858b054a00ac6f4404b84be012a0a0c5a302820df217bc58d0b16380a177c6bd0ed9073e0e78eac857b163415e42ed8b260a7a175c4b510210b963ea86ed05ad0b7e16089da85b7002424442bd8b16161c6fe42b985820fda159c20705821b9a155c92d05250aa61ed81368287032c107814285370f042234293836606bc13c81b5061d0a2e1ed816684fb0f6c4a74033801200cc00141ef8db607ba087c53f021d04161e7810484af097c17e40b38bfe02ca078c80301e101c61e7807084ab162424141678b16059a129c4b50a4505661038158849319ac63f423b88fa08ec5f642439c6630a204dc7cf0f9638ac728809a847f0e44547423b9d8a008c0af4237848e0042118c1b71dfd08be7438010845700fc02c408f82ea023a114c19918dd086637586ed1129084e7698b3b0732049e0938437162d01a60398068841716340f1420588f2037421d825483af110c2208d1a80df010c037418f80860162037c06f000505fe0158caa82fb049c769410f88e6043c013416b802a2d9a090c24f1a4903fe105829a814f197c16d409f8886044a04dc1ed03c2065415a82590ff50166005800280af0e443d5837908d60f6c090402d851203aa008c099013e01640168055002239ec17f8d54802305fc0168e7b0022015402b809b1af2327c25784cf1ae20cc40c7409b8b1a029c0be83310b1e16340be84af0ab2051c3bf87ad07b6026c4fc837d06fe11ac0a780ff021a0a2407b8a7882d30f840a340a796e22dd46b787cb1ca20a2453c816b03621d3c0fc8331036a079c7168d77032605a418740578b1a08540eb84af00ae35c44fe84d30f5a0c444fc8c41020e33ca02bc0570faa0c447198c3c80af12bc05389610f9606d415a8e510326096402b41d780fe16346b984d3062204620c8c26b04a1063e2a38d7482ff063c008417d8f9639440b5c28914f206c476b81b5064e064202cc02d1a5e109402a80591a72190c2c4816b0ab234dc72287ad074e27e46188ce9001a38c415f8c9107c20cc469a402d805a027e04f8010805b004402a817d02fe35a46998e7b1ad6358c2ca86eb0b120a240d881b5005a064a0c2c259004905f673d8185002201541b38d6b0b120a2453c82d303621d3c0fc81b503ca07b461c81d51aca0ac41eb816382c605f20eac32d1c5a074e37581cd856a06460c9825904a1063e14481cc830b34cc0bfc211002105b62c48797057d04e622e813907aa3c22090c82913a60eec21d8bf8806b0e7c01a411982323282008c07b002104667198c42820f003471840118132004207cc57b1c2e174a008c0551cf600446a98d551a5e34ec07c81071a9a162425787cb036e394c73287bf01360dfc0ce856b1aa217e408c81311a9d04662fc858916a225842f182b504ae09e4085410782fe355207cc0111aa634ec73d8d2f1a9601546aa858906ce35340db812108ee0dec2fb837f033a3542008ce7b00aa041c0088d79095e16246a28e530ab2399472289f9074e33cc620800d1c6203e2008ce7b020e015400882ff1a8d02be0a383db1c4e101a040c119114209f2008c16d1cf6041c02a8081030a16243e58e3b1ca6399404d837f029e12bc2ac8e45074e004461f80191c66327204dc17106f500462c484af0ab239141d38e5310261f2c72885f9031e06dc72d809b04b2273c0578147052208cc008823a831f30ec00c8e33193506160c78d7700aa061419884bc831f35bc0db8441032e08dc1bf81d319e906166b787d50ab21bac0db819103ca0064229835f194211d4621408180aa02040bfc5891ca63994070417188d6101a070c301080d020602a858d01021f2c71d858f0ec235dc22080e1029d020602a87d50dda15646b9820302960d7c04081e50776310c00c8221194105b673d8107084a015469686431a72162472985591cca39144fc83a719d230c40068e3109b105ae2c4873a820f041c0fb8d68805b09644e78d6704be0674677837f0059044e1e08a3a820f01542c68107022605c469f41138b1a044c0b58d63036e00643ea85591dfe32643758c390322079411083bb06bd05ae2c68170822707dc699410780aa39ec2c68107022634fc0b88054822716341b38d3304f2006464c85591ad62d6c173835f077a042c6b283f902d5042e3e687f90fba1cf435e8203029618f42e28e2d02da06aa083c05502fe34fc085858d0c6a044c30289bd056a0b34098833b1a8209dc0838e2d1866081c0068e31192505fe02a858d0ab20d9c00c8c9906be0f047198c3882e315647228ec708ee0f6c1bd82bf06fe128c0d2843b030905b60f582bd02e1042e2fb8120820f0f047218ebd147503f600c8c9481f706d458b40598b1a15d402c40f98032327a070c37f01c206d42bd405985c634da02ac0550b021574301805881ef03e443e80fc80b3162c6b0405580b2017c02a40598132352402c805501cb17fc14580ea81371f543e581a50dd61efc21d840d03250166698809b00b2357410c844100aa1f540d286eb06fe064c0e1825919da) (ReplayFast.packedGroup 6 0xe5c07bc7390ea6064c0c3820a810302040e540f38b1a08ba051c0910366023473d80f7027608340cc87390ea60a2453c81b103f206d40e18193014609642c580f282c70f5c169816281470a240d881b51a3e028c33581cd1bf103de04881b31cf6004407b813b041903de0cc87390ea60a2453c81b103f203dc0da83690386043468f420d810238020e6c19706fe049c76941cb849234aa0e3c2c3182d033614480e50c9a03340928e14836700ac046418784b2061a0c8c58b05c5028e144864d0396028a079c18703c5026e2c3809a8147071c05180ca8103162c14481b1036606d40fc80f280d301a40404091811a00ac0488e7b0ac602646f28dd50b2a1bac53c828903f206c471681b50399061e15a825081470b140c8409181220bfc05140f38f9638b472881cc81470244046802b1cf6026417e87cb0f9e39447158a79051219340fc820f0362112c1b48125036a317c0088dd9038619ac6884091811a00ac73d8091013216340798e87063e31a2048c02b01323772046ca7905120c0c0c38091005101c604680a300e108162c6858b1b3d075625a868c8303161c16e415f99ae33840fe8cc6829b0df41f6802681230244563411583ca01da064c11501920df20a0c0431da504ce0028cfc816f12d405b4085896a0212097c1f700b339ec02c407180e209040464129800a368208bc0051b1d016608b818100b2041c10a81d5025e00440728141031e033c0a682c1025203cc63b813318f504a60c78128829b063c0a68df6825f060402c81d50022033c10a8da71b42365c072814102663692094c12918d5021613e816680b3060408b8059020e08540ea8011040a0af40978e87020e29e414481f9036207240da82c106d202141148752825f0ebc0af40598302045c0728107042a0c6400882bd040a0164322820d1d0e376c6eb8c5f058204ba106c2bd06523772102c1810632081410a82bd045d081618c821503020cfc6cc41d583aa045a097c949025e15e20eac0071e41070663e82cf1bed06be2c581ed0faa1bac37687f2831f0c3c6fb85831be10606123811682bf0af463983151bf905561e08f2a822f085418c81170ada057c706832702aa00420afc215022e15b406b8004826712d416086bd026616741ed85c103f20de45598181035d055653c81f9110105360798c7c822f085418c83270022045c07282bd1d0e347468c8d1f0d7a12cc19e411786320c9c08b8011042a0af4743814d058212cc0728a79051207040fc820d036204941b481b50ea20a8c4098dff0af237ea0a6c0d71bf9045e10a8005067236ac18c8d99064e00442d086ed06760da206bc289036606c40fc81b503a902de0f680d680c307b41c2402f89660b042ce400583ee0012011c2ff1b1100162dc8e7b0009006e09b8a890349001600d8da7000a34cc01182df1afd008e00d800500520bb401180e51b49008e6cb8da704a634ca002c01b000a32a40148324800b006c0118d8d1b4e3b14193802f1b2e001462383c100c208ec6d240619afe080c15485c70e12045a011c01b1b4e008c6998061056632a2030c01b004634cc6d380591afe080c05f8d9715ba0d22011c01b004635fc11580b6804708ac014401b82aa0abc00d802300c200641018c910966053435d864106650556157801b00461764030cd891a5a328c16084b3040e1674030402380360abc011805702aa099c2ec80190b7e32920aacd8904720c5c651406180f6361a011c2af00360ce401185e700c21384133807b0086080c00c8caf194a164c2ea813680c308e46bd8ca3040e01ec6c38137105206941ed84fe80470abc00d8023031e1382011c18f1af9006e15783390036008c1d08643002201840aa807b05820b7c6c38239062505566818d950886096c1e08e33189901861d082050021008e00d82af0672008c030815504360b7c0af421b8946190c2c981b882bf33a42cd8d2e82ab340c6cf8d950177110c14b40619b1208e42488d2c804701ec0118061017602fc00881551b3902ee05f864280c3361c2928d2c804702fc6cf401b8476008c1158339055e018405d8203095e006c1ed828f075218ec10d40bb84720aa4147402380c23b1415783391a0608ac6ca8443068211ac0af802306ee0f6c05d87ce868310ac3d480bb05530f6c00d4297852e1412030c23b055e01840178d9c80c30abc030802f1afa080c154801a80c3367c017c3f100c200ba157c029055e0e8419c822f064f3b14144817513c606c2157c2af00530a2453c8ed7064e00a412842af855e0cfe07283191b3e367400886430d7a0cf60a6833b83f229e2157c319045604ec1574319853e156c01643138626252a157cd8b055e366a189c7a91d0a15e2133c019190508e667b84431af5086e18c8d9280373b143ef83530472006c133821a85930fc4272428386760d2c1418124848b0a64623416d895e1c545798e6882671af425a816c824b09144e740bb9c561e4c15f84a313de0ad4165820b040635fc2578d888153164c271402f82ea02a41a9823904360b24189802e80c33b140ba804301520d4c03080bb024a04ca0b6c2c102d90ce62c585871b550cce65886bd195d0cbe3d680ae86571104089432981e631a20b7c16f023d007e2f6801f0561058e0b182b0824f049c1bc40578b1a015a163c1b7058d0c7e14c8010863b)))) (q (q (ReplayFast.packedGroup 6 0x3454257858d008e03940c687cf0522051c7158e8507fa0a6467582c1026e0da200fc00f003e00647188cc8803f003c00f80191c62332a032c0b900ca380404880a101ca032c0eb8009003233447348ec509660152032c0a101ca02e406581d7032231cc0328587057a050c00c836513e62a3c019846b06fe37e417881a9032d01965ee8bdf00ca1cec51d8e53034a13ec26a83c30f9212041258771006639dc0538df88197028405c809901ca34446ec82a503ee002400c855319823b1432240b9814203942c680b90196048c6168d2b01e61e6437680e502aa00642358c8d001227cc09582d71a4d048e2208113046630ba065c5bf0b1a048c221811318fd02e60508099017203942c680090032321c7628e8719d502e605c8c671bd61634004801919923b146a8830d060102e62c681f7003e00242a980190c8a3b146654075801e039415e89c503ea19441348265019600641b280390172085c03a40a182c6003c0fb856301ca028469187cf1c56057c14c8cee82bf08047188c88814302640b180a1001e07dc718834e814305ac0fb8563006607dc14c85590faa028438e877f1c8a1bb47078be91c0e359c12a894f06d212d41608383077e05ba050c44903ee15643ea8e5314761eb437687c9077602844e281f500320964110857f19ba326466d82d704fe057a0b5c1f71baa37942b187cf0532352c16f80851bc1058e0fb85630132058c6f981f7060e378a0b1c09903ee158c0b18dd51bee03940fb8d17089206941bf8009069e3b14547805505be37c20b1c1f70132158c07281f702c605ac6138d2307821c5c67780091d8a153a0b5c449001207dc0d28a3b06fe0f0400c8c7d182e3b145478c3905be31da0b1c1f701ca31846898de50f9e1c6c1808d4b001200647628cc2814307d400c822119a901d6050817700e905462c6801702d9050e701827f1bf902161608e2b0f263a14042413783f604dc1c2413b878216241e341378f3e1a3209acce7004a337a097c43b079e0dca095cec519e10496257848481b3164c1e780d882471124150410b808215c2082c3c1088604ac051408f951e0fe404740c985a6032207bc58b0b0e34a203ec337089201f2079cd2b1a360f0405140e583ee0392078c26f0026068402dced30086016a074c45f01d10396009804901c903ae14380ca81cb02640d3406993de00fc0ba807902a201a426240b3802609bc05940d79baa00ac6f040cd900a0152061c789198502f610f859901860f3c05e84bf076102c61018526814712bc509409d93b6366201ac1d1006902462c6809c811b01646bf401d80fe0072040c12f0051006e0c6801a80b30164014406f8b06042a016c6310335008e011802d03ee32a2034c50f02a5019e257858b0faa394c0a386ed10260a2a00fc58b003d00b673d802319620264652802d000a32ac0bf8ca70a8e0cc4656402d813200b4011802919460c2415a833113b632aa016c0231962162c0148ca3005a329c0bf87cf1c560b5c0a08c90805b008c658858b095e008c652873b1959008e01481f7064a007673d8029003200740028d83066200146c1802b1afa3624257802d19ee36142228485052a1e941ed8e3b15b20de40ee8d7a803b008c2ba80190052008c6c280671afa00ac6c1858700d235ec3938441004600a400c801d00de01ec0038213021a361c6c081850c9101a60158d830b0e36140b58d810f961f0416c80710186361c350843b0b3d019e00c80291b0a163402b8d7b0882019c6bd81131889019e1d0866b0a860042011c019005236240118d7d0056360c10380070056360c03d84891b0e00bc69640238052006401140458056030c0588105165603c4038834509e100b66c485891af900a604c802900360844046802b14f2137c0fc8da7040a00b44408d32805b00ac6cb8d8d01ea0912014c1b3011a006c73d802d040a193414482850052019c0a1846b024a0b14128826b150a20a2016c01b084a06cc73d82050c862054014c289037e0a0200fc4af0aa5006e108801b0102039466d82890366333473d80eb19ba17e400f80810366006c6668e7b19ba162406b8cd6803739ec040801b03660244046802901ca38441448a790b1206c407581f9036a156c167874f01ee31ec0f2835f077616cc2e7837906fa0624131402984fe37d200dc13b005202440d980811cf6006c016801f808a0a6400f404594f207e404081b30ac601a2016c5630382383c1448a79005a06c43a781f90ab606d40f280f702c60d7c70483bb033a16cc1bf85cf06f100a604881b3010239ec00d82cf061e01140918c7714f200a40fc866b00d3220400840458102035c706401b851229e40d880eb03f206d42fc8df30036158c3a781e503da31ac0b18def0556074c3ea401b9bee37c40c7813700361f541ed86eb06fa064c235860d0089007e2c78091059e02040d985630c620d6463c80a3072601a42d2801e8147163c63a82930cbe1f2c22387bf077604d42f085cf1cad02060488081014639ec04680cd065e0a2453c81b103f203ca066c28914f203340d881f9033203ce0da80f68147020404881b31cf6039417b8e03051203ac3a785f903da028c63885ab063d028e0728dfe810304ec04881b31cf6028c079808108820a2453c81b103f206d40c34081859e0a2453c81b103f206d40408443030f) (q (ReplayFast.packedGroup 6 0xac01984dd00d206dc547837f058e018c0cb806e80d301a40234033811e00cc03a408f803202646654033803200ac03d832319a6007c01185b9058e00cc66f85f9073203e203ac019005601d41b2804680eb00ac7198c730b1a011a037c3311c0101a62c6858b1bf101966df8dd305a23162025c5751b99011e01c8037008e012c00c80650586019401587cf12ee1f543768e7b014e307c60c807b0b26080c16b8c1d181e171c021814107b60ee4606406580321f543768e7b003e019414c801100d23a1c66982d7199d01a62ac81991d0e0cc466840658faa15643d68e7b0432029c0f581e7183e30545698acf00ca101c1488147046601ec60c847f0a060efc1de8c1d04f601ba032ce7b183e30542a380688097011c01c804b003207dc0158cd7049e071a025c047006e012c3ea86ed00ca00640fb80b11cf60a6403a40658032012c3e78e7b03ee007c66e8ccd010a0c7a025c01903ee305c14d8ccc808f38cc01c803700961f543758047005602ec1f8804116763b4c032808f04620482047c243185630b472d806b13b5011e3ea80a70ab21eb43bf8e7b008e17e41c48c6f015e31fa023c5590f5a1dfc15083890876110c2ac87ad1cf6007c0238e87015e00441238c2e808f31bc1748046809700e40fb87d50dd6012c01583f100822cec769808f0462093c702408f807207dc63b8c75184e080c7168e5b04be0ad412c864718f1012e01c87d5014e00e401b81f718d61f542ac821900f6079463d835f03ee39ec63e8c6b0f9e3a1400f83bb077a023c2ad85f90b6a31e4350804b184e091c04b8010811f07dc73d8c7d15da04c463b89db160601ba031c07b1c0500de031803701320a6404780950e4e03f400c8e871981025604c82991cf600646658c95190e12cc161855301423302047ce33006f018c01c8037011e39ec2ac87ad012a07b412782310f12331c6628ccb005603846604095811e0bd201bc03900c602b40478e7b18d21f2c2ac87d51ca21eb4376809518ca080c16b8c35048e00dc59d80e107e2317a01bcc63006e06dc716806b032502562ac87ad005627cc0b88c5e811f02b4047800b1cf6006460f816d02123052047c00b017e3b141c88a8f012a39ec04781ed0462093c7268d6d0582384a047c01f0faa1bb40088e8718da0b5c63940698662306a031c03900d20a640318e7b03ee02646f28de105ca352a034c06303ee02646f0824f18c1018e0318e3303ee026418d406380c607dc034808f03da0264061408f83ee318404a8c7480d307dc118830480c707dc54784dd072231841188dde807300e400f802300c601a40208ed3004600ac05d813280d3007c01180411da600ac00f8023017e045a031c01f0046010401581f71da604a201cc01f004600e40318e33011e007c034809f06120ad404e8069003e023c04f8309056a276c0478069003e312418880a4813f00140998c49013e3662034c01f011e02e40348d991cf6007c0118d9f05be091c02a4069803e023c05c80c500d2080c00f85590faa276c3bf873f056a200413c81ab036a0a6c62580cb85c2053a034c9db056a007c01181f71d0e01a400840c598920cac6d440b986b200145428c4902263662052c01f0aea36aa047c08f003e02646c580b90045023e00f8005022e015c6cc40638072007c0118a8f06fe023c031810706620d6454281a480c7007c0118a8f06fe018c19880a51b35018e00f833109be008c4f9846b0ab20a6c3d68c4d189612bc031408f8072007c0118a8f011e0e446c540b99d0e08da047c01f00463a1c04780108073007c0fb80390252368410181f7003e365c04c8d8d0046041c62383c11c5a390c73d82b500d2190a01cc1f7003e365c0118a8f06fe02e46c6855905361dfc623803911ba33ec3ab83311b4502e600f823f004502b63ea80a783da0862048c00d015a024407740a18f9e3a143ea86ed0ab21c7416084b506d20474408811f0d1a07fc2868172812f0b040ea409182ae0b3203acc9906d23372023cd1f035e309201bcc671846102463140338262338a00fce7b006605e400f4033846a007c07280090056122401980f71e42152c07287cf003238ac64582d7190100ce07281f7003e00dc1308009091200cc01580470fc601d40d1821d0032332c671818119ca307c65084430e76080c729813f0952129403d810f026a38b40a58a3b034a1c34068867304ba0aec0f4840503de286a03ac01f008e1f8c004848901ca07dc01b858b005600643e78e2b05aa331c16b8c9480e30f3c038837305e60a32032c4410259011e11a801f03ee002402380191e423372023c1f7003e0024244802b01ca011c69082df19dd011e0fb801f0056002424480470ada03943e78e2b00ea15643bf835904c2006403240759c160b5c6b340658056068c224875706fe01ec79081ad01b6087405886cd1439011e00f82c3003e0e840fb80e50012122401b8d4b01ae0b7c6f240378012087c1c880bf01ba025c0c1849d006e031200fc235008e019400780a11c62007c07281d700ea39a400c8cd309660332023c01f00ca028404c82a51bb203940fb8d110aa62014322401f80ca003c05080e5003e38c40238467008e003c71880e50a8e152a023c00f1c621634221804704661402023c443008e1cec11980190962201408c401f80ca028404c801f01ca) (ReplayFast.packedGroup 6 0x16c62983a1031a01346848079020e00441b4808502f501360fb83371c761124026825f04ae1d5c0da809b1b860dfc2e5407b83ee01ec684406b9cf601a2019c03300f6027c0358006815f271461940ad855a041c00040ab9c66006e00d8000814f1a8402b8e8500b502960f68038811f023c2ef40a18466003204ec299189d02462588092811f0f6c031407b811e3b0a03cc29918a501a60fb805d813236e46e5805d1b7201a46c4801300f601e2034c09100d2317202ecd0f08860172048c07b000e09cc32382b5013901760fb805c80f707dc6e5844100b901e6024800680d307dc6e5807503ee372c2218d0f0882001c21d827306120724185809080cb007c006405d80ea372a026c04d010100fe21d8068804f0eec0f28221001a00040138dc502f60f841a48e7b1b95009e0f283bb0562370c68483590662001c31c807b1b920094040825704b22714046401780f63722003c0071b9a005c015800c802f009c1d0803f013236d400b8064807f001c26f8dcc802f0a641d78d42800f07dc6e3803f000e0ebc0064007800e04246da4007802e361402e800d058631640f6803d00ba00340fb8dc71e42001c1648d0c80bb07dc6e3803f096213342678e450002020c7198c5880a30b0c006403f9a86005c6c2805d1ba602841d5805118b207b401f803c80a307dc6e38db50cd618e41cb403f807e02940fc8aaf0156005c6c281ed065a027c37e82b500a204f403c40a5802e36140f68dd302ca0d52050c22b0002005c6c28a61063a316204ec1ed013d01766a180171b0a16e430182cb145e3b3c19a89fb04b2017435a82770cd60adc62c40179cf6009c00b80011ba60284006809d1a1a02946da810502023162052c0a1001a05446e9409d8132004c6e980a1001a12bc00b80011b6a02cc6e88e311d8a31646a1808305821e54409809c8143005c3f180008033006417540478032011a032c01900c9027e00c8e4c80db0064036409d80320bba04dc0190315009600c8024812f006477f4095803238b2049c0190e7501de00c8e3e80e300642a9406f803228ea034c0191cd1018e00c8e4080c30064729405b80321f3a02bc0190d19015600c868e808700640f040398032077a01ac01903c5005e0138dd3084a005c01a800d07c212bc1478159055a18e46e882b5038900d621285b9022a164c0048eb5039e14cc20d85f1140a15242a0823c802f374c2128035002e00342578159054e374200bc0170b7201c2014c0190b51009e0fb8dc6801b00a40138019001a0b54683400d807235f40098049001900e6006803900aa0a640218c50801b00346df404380321f3c71585f9026236f44a4806b056d00f603b8000801b006404c800c807700643ea4039807a044403a8039050600ea01ec019012500ee00c8007021a09cc18481c901ce03b4330843b1dba030414e817c8073110c683402983ee36ea006c2e31b59002e00c8ede8003002c6598001196a07dc65b800d005200e42a38cbe8073002c0318cb2801b00346428001196a0c2415a805b0aea32fa006c001196a07dc65b800b1966110c00682fb192500360888019001632cc0008cb503ee32dc2218113182200ec006400b800207dc65b80571969000600c81f7196e01a465f800b196600e401180950002010c64984b30e7601ba01cc0190f9e38ac0058cb3007201a465f8043007a324c0308c108017002c097801903ee32dc0348cbf1ca639944a58489192501a608480970086324c01e8c11000201a400c8cb31ca61c3404d81e5034209641378271190a135c014409b8032394c38681f71c9a0ad476d87fb0092321431c80d4812f01a401c80d91965025601c8109196501a603480230056026c65c408f9ca2020600c87ca80c715d4031400d83ee32dc001800d190a110c03ac397009501be024802880d30b0c6084063805200640fb82e3196d016e0fb8cb7095e02d465e8961066232e201cced30071012e00c855880730064642855903ee0d8c65b40378032399a014c099003200a40238cba8053006466481f719b200dc0718028806f089c15040338032292a018c0191c49005600a80bc800b00146c140199cf6006200ec10d000e05f458b8275037a3a6c02d401983ee162c00e801900660af200cc01d0b0e162c0188019005637a405f8ce28063162c2c38581003200ac2b68ce30082042c76980f6803b0074010c05f0101007600e802109be09b2013c0991b590086015801d8b02161c2c5858d1b9e36f40fb8dc5007236cc01b801d1c6601047908c571da600246858d8303da088c3758026803b161c2c58dcf03ee371401c8db3006e16346de8581043a32e41618c570096342c01080010012088c00e86eb03da009e104819501be3732010c5870b16373c2c68dbd03ee371401c8db3006e32e40258d0b0586315c2448d41021e04fc010853d07da11840ae89510116249a010c489021e0c84010842b08d6009c08181d901a1008624482c30f521e9437d8e711c7603441b0810306fe09d40188549015600840ae805103b6249a025c2c31da60504087804b0f4a38ec1b0837f024d012e0868007085610b423584a302a6009c290853d045a03a201cc5870b1a04246de40378882012a019c01f005600cc1028038806700cc547802b03ee0e44034803700c601d201bc2a5006d01a62b1804680c7))) (q (q (ReplayFast.packedGroup 5 0x2e8c5cf8013018e016c02586fb0f261dfc00a80790782020c441806f1036129c255848707fe14ec394801702923a3c029401780263a3c04f401583ee016c74287931c56002c1d0867d003e34fc29b8717058200641b48385129e0eec02b85c303ca1a842d38dc48017031c00f829100b6012c1e0871b1d0a1eb4005801504de02ba00ac4af058207f400a400b80b63a143c98e2b028e0f6c14883c1095e004c33e801f05323b1400081bb18ae163c0b382b504de02cc128819f05ce01cc2ef400583ee0164023808d1af60014005800d1cf63624257829900523112005c1f700460164023800b1af500160fb8059008e35ec00b81f700b234b40fb808d00b2006c00280910662001a00dc1f7011a12c401180590126001c0838575188a0c446c4400b8016023200bc00d03ee0234011800b80c2399402083f10be60dfc00583bb0a0e141200ac11d0802015a008c015002200ac00d8017003a308462b859309c6316c19680610e1e3994018800704be11140388bbf004a034c251846b18aa040c0dc80c9029900761618010802b004400b801b0062001c00a8593010238ec3938c4f029e0dfc00e40318bf2222c008c01b002e003401980391cf601a425780110076001c2fc8131007a0c2413980310c5a10ec295403d9842342c0b480aa807700cc01c800d1cf601a40088547002d00ce00b8033002e00fc06e4011802e006c0c68010807307dc0068e7b00d2006c00b80c70b7e2e4c5cb80a1087e18e421e85f9026236cc0a3829107ba0f7c0434011801a12bc04e8d0500220b040338c4f015a36ca018c2b5014e01a200dc01b001a07b400b80330062163c040803b013e394437682b502b600e412c81f91d5e1fec12882e7011d00c600b801b006600f4018801b001a018c0228ba9175a07b4040809f012e394417c822501fe056a022c3db003600340f680170b86018404f82b71cca204c15a82590c8e1fec003806906fa182c235860f085100f600b801b00660034018808b00c500ce00684af00d5006e04b859300660a7c00d4033821200ac0f6803d063a00cc685403d80fe06d40f68017010200ec04f8e3b0dda0ad401c8309049a032c00340318062029200ac0150272011200bc1f7009a314c00b800d03ee07b40158dc505da00f2026c051002f07dc00b8daf009a001c0fb83910d32314c0f6809701f601ea026c1f7002e36bc1d0818d009a0044042835d18a502160fb80171b5e04e468480b70aea01a2026c1f70bf2005c6d78e7b14c201a40d78c52802f07dc07a8c53053207dc02680070bf204c46e2818d1cf601a41d0801104a6005a026ce7b00d203d40fb803b0dda) (ReplayFast.packedGroup 3 0x138c6d98d3b1b6e0fdc15c82b51b721fec0168800802b164c3b0400f9cf636e2001c005000607dc00f8e7b00b9000e002800f0012000a005c2710c8d000e0fb801f0016019400a8d090092001c00b8d3f0582016c03e809f012a1c6c0bc800318a6010402780010112046a00bc00b0912019200ac013091207dc02d8e2b0026007c69f8e8f0709003e002800b00ca03c403a81f7000a007c11a8636801707dc00f800b002a0c442df8c21001e08cc0248636802b07dc005801f074219f411a82610c72005469f80cf0a6e01b403b8c5303ea009c4f4401583ee007c0058235000e342409d880518a5002e0fb801f0016)) (q (ReplayFast.packedGroup 2 0x68412881f103e60514075400983ee007c000800d1cf636e40b0805b03ee36bc71587931d0a010c01a80a3057e015402b81e50776170c35085a71b6500060fb8593003e36bc00080a91b6e00ac73d829f1b6609346dc802f019234ea000c01f002a001c2c98db100b6020471587c100123c84000802b05b6) (ReplayFast.packedGroup 1 0x470042004404c800500be00140018009006e07dc00f82b50016001c000800d1b5e004c6828125001d004e15a801304de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25991 : (runProg 6 (evenMask 217) (s25991,get4 s25991 0) p25991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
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
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h68 h73 h75 h85 h89 h99 h114 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s25991 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1160 21),Z5538,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2038 48),Z6696,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),Z7816,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u3 Z305 3),Z4817,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u89 Z1388 89),Z5771,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2247 48),Z7038,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3109⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5067,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1578 32),Z6110,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),Z7213,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5230,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1830,Z6373,Z1830,Z1830⟩,⟨Z2681,Z7495,Z2681,Z2681⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3877,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1199,Z5574,Z1199,Z1199⟩,⟨(R u112 Z2074 112),Z6904,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2988⟩,⟨⟨(R Z347 u67 67),Z4900,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1430 32),Z5832,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),Z7081,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3158⟩,⟨⟨Z646,Z5104,Z646,Z646⟩,⟨(R u32 Z1628 32),Z6162,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),Z7274,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3451⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5267,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,⟨(R u118 Z2768 118),Z7548,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4742,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1242 96),Z5652,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,Z6944,Z2144,Z2144⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R u68 Z391 68),Z4923,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u21 Z1486 21),Z5879,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2339,Z7129,Z2339,Z2339⟩,Z3226⟩,⟨⟨Z677,Z5143,Z677,Z677⟩,⟨(R u96 Z1647 96),Z6221,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),Z7419,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3509⟩,⟨⟨(R u68 Z1018 68),Z5332,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1931,Z6548,Z1931,Z1931⟩,⟨Z2797,Z7611,Z2797,Z2797⟩,Z3760⟩⟩,⟨⟨⟨Z284,Z4770,Z284,Z284⟩,⟨(R Z1330 u25 25),Z5723,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2184,Z6994,Z2184,Z2184⟩,Z3055⟩,⟨⟨Z503,Z5010,Z503,Z503⟩,⟨(R u32 Z1535 32),Z6052,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),Z7167,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z721,Z5191,Z721,Z721⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6326,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2645,Z7467,Z2645,Z2645⟩,Z3566⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5424,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1993,Z6628,Z1993,Z1993⟩,⟨Z2840,Z7750,Z2840,Z2840⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3863,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1167,Z5548,Z1167,Z1167⟩,⟨(R u48 Z2045 48),Z6710,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,Z7822,Z2958,Z2958⟩⟩,⟨⟨(R u3 Z317 3),Z4848,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5785,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u48 Z2254 48),Z7046,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3126 u57 57)⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5071,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1582 32),Z6120,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),Z7220,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5242,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1844 u4 4),Z6388,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u49 Z2698 49),Z7500,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3881,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1210 32),Z5580,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6911,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2995⟩,⟨⟨(R Z352 u67 67),Z4905,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),Z5849,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2308,Z7088,Z2308,Z2308⟩,(R Z3180 u54 54)⟩,⟨⟨Z653,Z5110,Z653,Z653⟩,⟨(R u32 Z1633 32),Z6177,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2460 48),Z7289,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3458⟩,⟨⟨(R u3 Z944 3),Z5287,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6433,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 Z2775 118),Z7561,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3701⟩⟩,⟨⟨⟨Z261,Z4746,Z261,Z261⟩,⟨(R u89 Z1281 89),Z5679,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2156,Z6955,Z2156,Z2156⟩,Z3031⟩,⟨⟨Z471,Z4928,Z471,Z471⟩,⟨(R u89 Z1504 89),Z5943,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2344,Z7134,Z2344,Z2344⟩,Z3236⟩,⟨⟨Z694,Z5147,Z694,Z694⟩,⟨(R u96 Z1651 96),Z6293,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),Z7445,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3515⟩,⟨⟨(R u68 Z1023 68),Z5339,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1950 u54 54),Z6564,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2816,Z7616,Z2816,Z2816⟩,Z3764⟩⟩,⟨⟨⟨Z288,Z4775,Z288,Z288⟩,⟨(R u89 Z1338 89),Z5730,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2188,Z7000,Z2188,Z2188⟩,Z3073⟩,⟨⟨(R Z507 u73 73),Z5050,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1549 96),Z6070,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),Z7188,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3322⟩,⟨⟨Z740,Z5211,Z740,Z740⟩,⟨Z1756,Z6338,Z1756,Z1756⟩,⟨(R (R Z2649 u50 50) u51 51),Z7472,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3613⟩,⟨⟨(R u21 Z1098 21),Z5489,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u99 Z2009 99),Z6643,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2865,Z7765,Z2865,Z2865⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3869,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,Z5561,Z1191,Z1191⟩,⟨(R u112 Z2058 112),Z6888,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7832,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z329,Z4858,Z329,Z329⟩,⟨(R u75 Z1405 75),Z5795,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2261 48),Z7068,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3132⟩,⟨⟨Z618,Z5087,Z618,Z618⟩,⟨(R u96 Z1602 96),Z6138,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),Z7249,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3433⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5259,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u99 (R u68 Z1848 68) 99),Z6400,(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7528,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3663⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3886,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u32 Z1219 32),Z5585,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2112,Z6932,Z2112,Z2112⟩,Z2999⟩,⟨⟨(R Z375 u4 4),Z4910,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1452 96),Z5864,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2313,Z7094,Z2313,Z2313⟩,(R u118 Z3189 118)⟩,⟨⟨Z664,Z5122,Z664,Z664⟩,⟨(R u32 Z1638 32),Z6196,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2465 48),Z7403,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3465⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5303,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1918 u97 97),Z6438,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7591,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4754,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5700,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2171,Z6963,Z2171,Z2171⟩,Z3038⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4933,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),Z6030,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2348,Z7149,Z2348,Z2348⟩,Z3261⟩,⟨⟨Z704,Z5165,Z704,Z704⟩,⟨(R u96 Z1655 96),Z6309,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),Z7450,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3522⟩,⟨⟨(R u68 Z1031 68),Z5381,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u118 Z1958 118),Z6608,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2827,Z7630,Z2827,Z2827⟩,Z3771⟩⟩,⟨⟨⟨Z292,Z4779,Z292,Z292⟩,⟨(R u89 Z1342 89),Z5744,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2214 u11 11) u35 35),Z7014,(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,Z3080⟩,⟨⟨(R u75 Z544 75),Z5058,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1559 96),Z6076,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),Z7199,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3333⟩,⟨⟨Z748,Z5216,Z748,Z748⟩,⟨(R (R Z1762 u97 97) u114 114),Z6345,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2672,Z7484,Z2672,Z2672⟩,Z3617⟩,⟨⟨(R u118 Z1134 118),Z5507,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u99 Z2016 99),Z6650,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2891,Z7799,Z2891,Z2891⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3873,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1195 u85 85),Z5565,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2067 112),Z6897,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2979⟩,⟨⟨Z340,Z4878,Z340,Z340⟩,⟨(R u32 Z1420 32),Z5815,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2279 112),Z7075,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3153⟩,⟨⟨Z634,Z5095,Z634,Z634⟩,⟨(R u96 Z1606 96),Z6154,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),Z7268,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3439⟩,⟨⟨Z926,Z5263,Z926,Z926⟩,⟨(R u99 (R u68 Z1854 68) 99),Z6412,(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨(R u113 Z2724 113),Z7542,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4736,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1235 96),Z5612,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6939,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3018⟩,⟨⟨(R u68 Z380 68),Z4917,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1476,Z5868,Z1476,Z1476⟩,⟨Z2318,Z7103,Z2318,Z2318⟩,Z3207⟩,⟨⟨(R Z669 u73 73),Z5138,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1643 96),Z6206,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2469 48),Z7410,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3495⟩,⟨⟨(R Z1010 u4 4),Z5309,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R Z1923 u97 97),Z6448,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2787,Z7596,Z2787,Z2787⟩,Z3739⟩⟩,⟨⟨⟨Z277,Z4763,Z277,Z277⟩,⟨Z1307,Z5707,Z1307,Z1307⟩,⟨Z2179,Z6968,Z2179,Z2179⟩,(R Z3050 u115 115)⟩,⟨⟨Z498,Z4952,Z498,Z498⟩,⟨(R u32 Z1531 32),Z6036,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),Z7155,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z716,Z5184,Z716,Z716⟩,⟨Z1712,Z6320,Z1712,Z1712⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7462,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3531⟩,⟨⟨(R u21 Z1044 21),Z5414,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1972,Z6620,Z1972,Z1972⟩,⟨(R Z2835 u115 115),Z7745,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3794⟩⟩,⟨⟨⟨Z296,Z4805,Z296,Z296⟩,⟨Z1360,Z5749,Z1360,Z1360⟩,⟨(R u75 Z2231 75),Z7019,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3103⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5063,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1574 32),Z6092,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2390 112),Z7205,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3341⟩,⟨⟨Z774,Z5224,Z774,Z774⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6350,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7488,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3632⟩,⟨⟨Z1148,Z5529,Z1148,Z1148⟩,⟨(R u99 Z2022 99),Z6664,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7807,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3860,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u21 Z1161 21),Z5540,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2039 48),Z6700,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7817,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z308,Z4821,Z308,Z308⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5780,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u48 Z2248 48),Z7039,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3113⟩,⟨⟨Z565,Z5068,Z565,Z565⟩,⟨(R u32 Z1579 32),Z6112,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2406 48),Z7214,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5231,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1832,Z6374,Z1832,Z1832⟩,⟨(R u49 Z2692 49),Z7497,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3878,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R Z1200 u85 85),Z5576,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2076 112),Z6907,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2991⟩,⟨⟨(R Z348 u67 67),Z4902,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1431 32),Z5833,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,Z7082,Z2295,Z2295⟩,Z3164⟩,⟨⟨Z647,Z5106,Z647,Z647⟩,⟨(R u32 Z1629 32),Z6164,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2456 48),Z7277,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3452⟩,⟨⟨Z936,Z5272,Z936,Z936⟩,⟨Z1873,Z6423,Z1873,Z1873⟩,⟨(R u118 Z2769 118),Z7549,(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4743,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1244 96),Z5658,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2145,Z6945,Z2145,Z2145⟩,Z3026⟩,⟨⟨(R u68 Z392 68),Z4924,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R Z1489 u25 25),Z5895,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2341,Z7130,Z2341,Z2341⟩,Z3228⟩,⟨⟨Z678,Z5144,Z678,Z678⟩,⟨(R u96 Z1648 96),Z6224,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),Z7420,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3510⟩,⟨⟨Z1019,Z5334,Z1019,Z1019⟩,⟨Z1937,Z6556,Z1937,Z1937⟩,⟨Z2807,Z7612,Z2807,Z2807⟩,Z3761⟩⟩,⟨⟨⟨Z285,Z4771,Z285,Z285⟩,⟨Z1333,Z5724,Z1333,Z1333⟩,⟨Z2185,Z6995,Z2185,Z2185⟩,Z3056⟩,⟨⟨Z504,Z5011,Z504,Z504⟩,⟨(R u96 Z1546 96),Z6061,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),Z7169,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z723,Z5192,Z723,Z723⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6328,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2646,Z7468,Z2646,Z2646⟩,Z3575⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5453,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1997,Z6632,Z1997,Z1997⟩,⟨Z2846,Z7751,Z2846,Z2846⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3864,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1173,Z5550,Z1173,Z1173⟩,⟨(R u48 Z2047 48),Z6712,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,Z7827,Z2959,Z2959⟩⟩,⟨⟨(R u3 Z319 3),Z4850,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u89 Z1401 89),Z5786,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2255 48),Z7049,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3127 u57 57)⟩,⟨⟨(R Z591 u4 4),Z5072,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1599 96),Z6129,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),Z7223,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3412⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5247,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 Z1845 99),Z6389,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z7523,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3658⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3883,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1215 32),Z5581,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6913,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z2996 u114 114)⟩,⟨⟨Z353,Z4906,Z353,Z353⟩,⟨(R u96 Z1445 96),Z5852,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2309,Z7091,Z2309,Z2309⟩,Z3181⟩,⟨⟨Z658,Z5111,Z658,Z658⟩,⟨(R u32 Z1634 32),Z6182,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2461 48),Z7291,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3460⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5293,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1901,Z6434,Z1901,Z1901⟩,⟨(R u118 Z2776 118),Z7563,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3703⟩⟩,⟨⟨⟨Z262,Z4747,Z262,Z262⟩,⟨(R u89 Z1284 89),Z5686,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2159,Z6956,Z2159,Z2159⟩,Z3032⟩,⟨⟨Z472,Z4929,Z472,Z472⟩,⟨(R u89 Z1511 89),Z5946,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2345,Z7136,Z2345,Z2345⟩,Z3252⟩,⟨⟨Z695,Z5156,Z695,Z695⟩,⟨(R u96 Z1652 96),Z6294,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),Z7446,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3517⟩,⟨⟨Z1024,Z5362,Z1024,Z1024⟩,⟨(R u118 Z1953 118),Z6568,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2821,Z7617,Z2821,Z2821⟩,Z3765⟩⟩,⟨⟨⟨Z289,Z4776,Z289,Z289⟩,⟨(R u89 Z1339 89),Z5731,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2189,Z7009,Z2189,Z2189⟩,Z3075⟩,⟨⟨(R Z508 u73 73),Z5053,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1556 96),Z6072,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),Z7192,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3324⟩,⟨⟨(R Z745 u11 11),Z5212,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6340,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7473,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3614⟩,⟨⟨(R u21 Z1100 21),Z5499,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u99 Z2010 99),Z6644,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R Z2866 u54 54),Z7767,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3870,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,Z5562,Z1192,Z1192⟩,⟨(R u112 Z2061 112),Z6891,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7839,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z330,Z4867,Z330,Z330⟩,⟨(R u75 Z1406 75),Z5801,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2269 112),Z7069,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3143⟩,⟨⟨Z621,Z5088,Z621,Z621⟩,⟨(R u96 Z1603 96),Z6140,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),Z7250,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3434⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5260,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1850 99),Z6409,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7529,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3665⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z4733,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R u32 Z1221 32),Z5586,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6933,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3005⟩,⟨⟨Z377,Z4911,Z377,Z377⟩,⟨(R u96 Z1457 96),Z5865,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,Z7097,Z2314,Z2314⟩,Z3191⟩,⟨⟨(R Z665 u73 73),Z5127,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1639 32),Z6201,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2466 48),Z7404,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3488⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5304,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1919 u97 97),Z6440,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7593,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4757,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5701,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2172,Z6964,Z2172,Z2172⟩,Z3044⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4934,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z6031,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),Z7151,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3262⟩,⟨⟨Z706,Z5167,Z706,Z706⟩,⟨(R u96 Z1656 96),Z6317,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),Z7451,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3524⟩,⟨⟨(R u68 Z1034 68),Z5389,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u118 Z1960 118),Z6613,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2828,Z7631,Z2828,Z2828⟩,Z3773⟩⟩,⟨⟨⟨Z293,Z4782,Z293,Z293⟩,⟨(R u89 Z1343 89),Z5745,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z7015,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,Z3099⟩,⟨⟨(R u75 Z545 75),Z5059,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1560 96),Z6080,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),Z7200,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3335⟩,⟨⟨(R Z749 u11 11),Z5217,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6346,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2673,Z7485,Z2673,Z2673⟩,Z3618⟩,⟨⟨(R u118 Z1139 118),Z5508,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2019,Z6652,Z2019,Z2019⟩,⟨(R u113 Z2921 113),Z7800,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z3874,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R Z1196 u85 85),Z5569,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2070 112),Z6898,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2982⟩,⟨⟨Z341,Z4884,Z341,Z341⟩,⟨(R u32 Z1424 32),Z5816,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2280 112),Z7076,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3155⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5097,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),Z6156,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),Z7269,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3445⟩,⟨⟨(R Z930 u81 81),Z5264,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1856,Z6418,Z1856,Z1856⟩,⟨(R u118 Z2762 118),Z7543,(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4737,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1236 96),Z5624,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,Z6940,Z2136,Z2136⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z382,Z4920,Z382,Z382⟩,⟨(R u21 Z1480 21),Z5870,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2329,Z7104,Z2329,Z2329⟩,Z3211⟩,⟨⟨(R Z670 u73 73),Z5139,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1644 96),Z6208,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z7413,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3496⟩,⟨⟨(R Z1014 u4 4),Z5312,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1924,Z6540,Z1924,Z1924⟩,⟨Z2789,Z7605,Z2789,Z2789⟩,Z3756⟩⟩,⟨⟨⟨Z281,Z4767,Z281,Z281⟩,⟨Z1324,Z5712,Z1324,Z1324⟩,⟨Z2180,Z6969,Z2180,Z2180⟩,(R Z3051 u115 115)⟩,⟨⟨Z499,Z4978,Z499,Z499⟩,⟨(R u32 Z1532 32),Z6042,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),Z7156,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z718,Z5185,Z718,Z718⟩,⟨Z1723,Z6321,Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z7464,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3533⟩,⟨⟨(R u21 Z1046 21),Z5416,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1977,Z6624,Z1977,Z1977⟩,⟨(R Z2836 u115 115),Z7746,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3799⟩⟩,⟨⟨⟨Z297,Z4806,Z297,Z297⟩,⟨Z1369,Z5750,Z1369,Z1369⟩,⟨(R u99 (R u75 Z2233 75) 99),Z7020,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,Z3104⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5064,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1575 32),Z6098,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),Z7208,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3375⟩,⟨⟨Z777,Z5225,Z777,Z777⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6361,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7491,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3633⟩,⟨⟨(R u21 Z1149 21),Z5531,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2027,Z6668,Z2027,Z2027⟩,⟨(R u113 Z2930 113),Z7812,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u21 Z1163 21),Z5541,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2041 48),Z6704,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7819,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z309,Z4822,Z309,Z309⟩,⟨(R u75 Z1394 75),Z5781,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2249 48),Z7040,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3115⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z5069,(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨(R u32 Z1580 32),Z6114,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),Z7217,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5234,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1840 u4 4) u35 35),Z6380,(R (R Z1840 u4 4) u35 35),(R (R Z1840 u4 4) u35 35)⟩,⟨(R u49 Z2693 49),Z7498,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3879,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u32 Z1206 32),Z5577,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,Z6909,Z2083,Z2083⟩,(R Z2993 u114 114)⟩,⟨⟨(R Z349 u67 67),Z4903,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1432 32),Z5834,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2302,Z7085,Z2302,Z2302⟩,Z3165⟩,⟨⟨Z648,Z5107,Z648,Z648⟩,⟨(R u32 Z1630 32),Z6168,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2457 48),Z7279,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3455⟩,⟨⟨Z941,Z5277,Z941,Z941⟩,⟨(R (R Z1894 u5 5) u33 33),Z6424,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 Z2770 118),Z7550,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3697⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4744,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1245 96),Z5662,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2146,Z6946,Z2146,Z2146⟩,Z3028⟩,⟨⟨Z403,Z4926,Z403,Z403⟩,⟨(R u89 Z1498 89),Z5930,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2342,Z7131,Z2342,Z2342⟩,Z3234⟩,⟨⟨Z679,Z5145,Z679,Z679⟩,⟨(R u96 Z1649 96),Z6228,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),Z7421,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3512⟩,⟨⟨(R u68 Z1021 68),Z5336,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1945 u54 54),Z6557,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2809 u51 51),Z7614,(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3762⟩⟩,⟨⟨⟨Z286,Z4773,Z286,Z286⟩,⟨(R u89 Z1335 89),Z5727,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2186,Z6997,Z2186,Z2186⟩,Z3066⟩,⟨⟨Z505,Z5028,Z505,Z505⟩,⟨(R u96 Z1547 96),Z6062,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),Z7171,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z738,Z5197,Z738,Z738⟩,⟨Z1749,Z6334,Z1749,Z1749⟩,⟨Z2647,Z7470,Z2647,Z2647⟩,Z3589⟩,⟨⟨Z1095,Z5459,Z1095,Z1095⟩,⟨(R Z2002 u35 35),Z6640,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2847,Z7753,Z2847,Z2847⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1180,Z5558,Z1180,Z1180⟩,⟨(R u48 Z2048 48),Z6884,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,Z7829,Z2962,Z2962⟩⟩,⟨⟨Z320,Z4854,Z320,Z320⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5787,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u48 Z2259 48),Z7050,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3130 u57 57)⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z5077,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1600 96),Z6130,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),Z7224,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3417⟩,⟨⟨Z883,Z5253,Z883,Z883⟩,⟨(R u99 Z1846 99),Z6392,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u49 (R u21 Z2700 21) 49),Z7524,(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3884,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1216 32),Z5582,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6914,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z2997 u114 114)⟩,⟨⟨Z356,Z4907,Z356,Z356⟩,⟨(R u96 Z1446 96),Z5859,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2311,Z7092,Z2311,Z2311⟩,(R Z3182 u54 54)⟩,⟨⟨Z659,Z5114,Z659,Z659⟩,⟨(R u32 Z1636 32),Z6184,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),Z7398,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3462⟩,⟨⟨Z967,Z5295,Z967,Z967⟩,⟨Z1906,Z6435,Z1906,Z1906⟩,⟨(R u118 Z2780 118),Z7589,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3704⟩⟩,⟨⟨⟨Z263,Z4749,Z263,Z263⟩,⟨(R u89 Z1287 89),Z5690,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2162,Z6958,Z2162,Z2162⟩,Z3035⟩,⟨⟨Z475,Z4930,Z475,Z475⟩,⟨(R Z1516 u85 85),Z5951,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2346,Z7145,Z2346,Z2346⟩,Z3258⟩,⟨⟨Z697,Z5160,Z697,Z697⟩,⟨(R u96 Z1653 96),Z6298,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),Z7447,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3519⟩,⟨⟨(R u68 Z1025 68),Z5368,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1955,Z6601,Z1955,Z1955⟩,⟨Z2822,Z7627,Z2822,Z2822⟩,Z3767⟩⟩,⟨⟨⟨Z290,Z4777,Z290,Z290⟩,⟨(R u89 Z1340 89),Z5733,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2192,Z7012,Z2192,Z2192⟩,Z3077⟩,⟨⟨(R Z509 u73 73),Z5056,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1557 96),Z6073,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),Z7194,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3328⟩,⟨⟨(R Z746 u11 11),Z5213,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R Z1760 u97 97),Z6342,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7475,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3615⟩,⟨⟨(R u21 Z1101 21),Z5502,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u99 Z2014 99),Z6648,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u118 Z2867 118),Z7768,(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3871,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z5563,Z1193,Z1193⟩,⟨(R u112 Z2064 112),Z6893,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7852,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z335,Z4868,Z335,Z335⟩,⟨(R u32 Z1414 32),Z5810,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2273 112),Z7072,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3146⟩,⟨⟨Z622,Z5091,Z622,Z622⟩,⟨(R u96 Z1604 96),Z6142,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),Z7256,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3436⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5261,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1852 99),Z6410,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2718 113),Z7530,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z4734,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u96 Z1229 96),Z5597,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6936,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3006⟩,⟨⟨(R Z378 u4 4),Z4913,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1466,Z5866,Z1466,Z1466⟩,⟨Z2315,Z7099,Z2315,Z2315⟩,(R u118 Z3193 118)⟩,⟨⟨(R Z666 u73 73),Z5133,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1640 32),Z6204,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2467 48),Z7407,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3491⟩,⟨⟨Z989,Z5305,Z989,Z989⟩,⟨(R Z1920 u97 97),Z6444,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7594,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3716⟩⟩,⟨⟨⟨Z275,Z4760,Z275,Z275⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5704,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2176,Z6965,Z2176,Z2176⟩,(R Z3046 u115 115)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4935,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z6032,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2350 48),Z7152,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3264⟩,⟨⟨Z707,Z5173,Z707,Z707⟩,⟨(R u96 Z1657 96),Z6318,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),Z7452,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3525⟩,⟨⟨(R u68 Z1035 68),Z5410,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u118 Z1969 118),Z6616,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2833,Z7741,Z2833,Z2833⟩,Z3774⟩⟩,⟨⟨⟨Z294,Z4799,Z294,Z294⟩,⟨Z1347,Z5746,Z1347,Z1347⟩,⟨(R u99 Z2229 99),Z7016,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3100⟩,⟨⟨(R u75 Z548 75),Z5060,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1561 96),Z6088,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2388 112),Z7201,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3337⟩,⟨⟨(R u75 Z761 75),Z5220,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u99 Z1796 99),Z6347,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2674,Z7486,Z2674,Z2674⟩,Z3619⟩,⟨⟨(R u118 Z1140 118),Z5520,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u99 Z2020 99),Z6657,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R u113 Z2924 113),Z7801,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u68 Z179 68),Z3875,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R Z1197 u85 85),Z5571,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2071 112),Z6899,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2984⟩,⟨⟨Z342,Z4896,Z342,Z342⟩,⟨(R u32 Z1425 32),Z5830,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2281 112),Z7079,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3156⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5100,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),Z6158,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),Z7270,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3447⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5265,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u68 Z1859 68),Z6420,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u118 Z2763 118),Z7544,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4738,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1238 96),Z5646,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2140,Z6942,Z2140,Z2140⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R u68 Z385 68),Z4921,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u21 Z1481 21),Z5871,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2330,Z7105,Z2330,Z2330⟩,Z3222⟩,⟨⟨Z671,Z5140,Z671,Z671⟩,⟨(R u96 Z1645 96),Z6212,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),Z7415,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3500⟩,⟨⟨(R Z1015 u4 4),Z5328,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1925,Z6541,Z1925,Z1925⟩,⟨Z2795,Z7608,Z2795,Z2795⟩,Z3758⟩⟩,⟨⟨⟨Z282,Z4768,Z282,Z282⟩,⟨Z1326,Z5714,Z1326,Z1326⟩,⟨Z2182,Z6970,Z2182,Z2182⟩,Z3052⟩,⟨⟨Z501,Z5001,Z501,Z501⟩,⟨(R u32 Z1533 32),Z6044,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),Z7157,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z719,Z5186,Z719,Z719⟩,⟨(R (R Z1733 u33 33) u50 50),Z6322,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z7465,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3536⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5417,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1980,Z6625,Z1980,Z1980⟩,⟨(R Z2838 u115 115),Z7747,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3820⟩⟩,⟨⟨⟨Z299,Z4812,Z299,Z299⟩,⟨Z1378,Z5751,Z1378,Z1378⟩,⟨(R u99 (R u75 Z2235 75) 99),Z7021,(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,Z3105⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5065,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1576 32),Z6100,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),Z7211,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3380⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5226,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6364,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7493,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3637⟩,⟨⟨(R u21 Z1152 21),Z5534,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2032 48),Z6672,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2933 113),Z7814,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u21 Z1164 21),Z5547,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2044 48),Z6708,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,Z7820,Z2946,Z2946⟩⟩,⟨⟨Z310,Z4824,Z310,Z310⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5782,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u48 Z2253 48),Z7043,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3121⟩,⟨⟨(R Z588 u11 11),Z5070,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1581 32),Z6118,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),Z7219,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5236,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1843 u4 4) u35 35),Z6385,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R u49 (R u21 Z2694 21) 49),Z7499,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3880,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1209 32),Z5579,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,Z6910,Z2084,Z2084⟩,(R Z2994 u114 114)⟩,⟨⟨(R Z351 u67 67),Z4904,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1440 96),Z5836,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2303,Z7087,Z2303,Z2303⟩,(R Z3179 u54 54)⟩,⟨⟨Z652,Z5108,Z652,Z652⟩,⟨(R u32 Z1632 32),Z6174,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2458 48),Z7287,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3456⟩,⟨⟨(R u3 Z942 3),Z5280,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6428,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 Z2774 118),Z7551,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3699⟩⟩,⟨⟨⟨Z247,Z4745,Z247,Z247⟩,⟨(R u96 Z1247 96),Z5671,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2151,Z6952,Z2151,Z2151⟩,Z3029⟩,⟨⟨Z459,Z4927,Z459,Z459⟩,⟨(R u89 Z1499 89),Z5942,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2343,Z7133,Z2343,Z2343⟩,Z3235⟩,⟨⟨Z680,Z5146,Z680,Z680⟩,⟨(R u96 Z1650 96),Z6230,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),Z7422,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3514⟩,⟨⟨Z1022,Z5337,Z1022,Z1022⟩,⟨(R Z1948 u54 54),Z6560,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2813 u51 51),Z7615,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3763⟩⟩,⟨⟨⟨Z287,Z4774,Z287,Z287⟩,⟨(R u89 Z1337 89),Z5728,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2187,Z6998,Z2187,Z2187⟩,Z3067⟩,⟨⟨(R Z506 u73 73),Z5049,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1548 96),Z6064,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),Z7172,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3318⟩,⟨⟨Z739,Z5203,Z739,Z739⟩,⟨Z1751,Z6336,Z1751,Z1751⟩,⟨Z2648,Z7471,Z2648,Z2648⟩,Z3591⟩,⟨⟨(R u21 Z1096 21),Z5463,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u99 Z2004 99),Z6641,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R Z2864 u54 54),Z7758,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,Z5559,Z1181,Z1181⟩,⟨(R u48 Z2050 48),Z6886,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,Z7831,Z2965,Z2965⟩⟩,⟨⟨Z328,Z4857,Z328,Z328⟩,⟨(R u75 Z1403 75),Z5788,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2260 48),Z7052,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3131 u57 57)⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5083,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1601 96),Z6132,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),Z7226,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3420⟩,⟨⟨Z894,Z5258,Z894,Z894⟩,⟨(R u99 Z1847 99),Z6398,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7527,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3661⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3885,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R u32 Z1218 32),Z5583,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6916,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z2998 u114 114)⟩,⟨⟨Z357,Z4908,Z357,Z357⟩,⟨(R u96 Z1450 96),Z5862,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,Z7093,Z2312,Z2312⟩,(R Z3184 u54 54)⟩,⟨⟨Z660,Z5116,Z660,Z660⟩,⟨(R u32 Z1637 32),Z6193,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2464 48),Z7401,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3463⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5298,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1907,Z6436,Z1907,Z1907⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7590,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3706⟩⟩,⟨⟨⟨Z267,Z4751,Z267,Z267⟩,⟨(R u89 Z1293 89),Z5692,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2170,Z6961,Z2170,Z2170⟩,Z3037⟩,⟨⟨Z478,Z4932,Z478,Z478⟩,⟨(R u32 Z1520 32),Z6029,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2347,Z7148,Z2347,Z2347⟩,Z3260⟩,⟨⟨Z702,Z5164,Z702,Z702⟩,⟨(R u96 Z1654 96),Z6300,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),Z7449,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3521⟩,⟨⟨(R u68 Z1027 68),Z5371,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u118 Z1956 118),Z6604,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2823,Z7629,Z2823,Z2823⟩,Z3769⟩⟩,⟨⟨⟨Z291,Z4778,Z291,Z291⟩,⟨(R u89 Z1341 89),Z5743,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2201,Z7013,Z2201,Z2201⟩,Z3078⟩,⟨⟨(R Z510 u73 73),Z5057,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1558 96),Z6074,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),Z7195,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3331⟩,⟨⟨(R Z747 u11 11),Z5215,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6344,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2671,Z7478,Z2671,Z2671⟩,Z3616⟩,⟨⟨(R Z1121 u54 54),Z5505,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u99 Z2015 99),Z6649,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u118 Z2870 118),Z7797,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3872,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,Z5564,Z1194,Z1194⟩,⟨(R u112 Z2065 112),Z6894,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z336,Z4875,Z336,Z336⟩,⟨(R u32 Z1419 32),Z5813,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),Z7074,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3152⟩,⟨⟨Z628,Z5093,Z628,Z628⟩,⟨(R u96 Z1605 96),Z6148,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),Z7265,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3437⟩,⟨⟨Z920,Z5262,Z920,Z920⟩,⟨(R u99 (R u68 Z1853 68) 99),Z6411,(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨(R u113 Z2719 113),Z7539,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4735,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1232 96),Z5603,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6938,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3009⟩,⟨⟨(R Z379 u4 4),Z4916,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u21 Z1475 21),Z5867,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2316,Z7100,Z2316,Z2316⟩,(R u118 Z3202 118)⟩,⟨⟨(R Z667 u73 73),Z5137,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1642 32),Z6205,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2468 48),Z7408,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3493⟩,⟨⟨Z993,Z5306,Z993,Z993⟩,⟨(R Z1922 u97 97),Z6446,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7595,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3733⟩⟩,⟨⟨⟨Z276,Z4762,Z276,Z276⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5706,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2177,Z6967,Z2177,Z2177⟩,(R Z3047 u115 115)⟩,⟨⟨Z497,Z4936,Z497,Z497⟩,⟨(R u32 Z1530 32),Z6034,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2351 48),Z7154,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z714,Z5183,Z714,Z714⟩,⟨(R u96 Z1658 96),Z6319,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2487 112),Z7461,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3528⟩,⟨⟨Z1037,Z5412,Z1037,Z1037⟩,⟨(R u118 Z1970 118),Z6617,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2834 u115 115),Z7744,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3793⟩⟩,⟨⟨⟨Z295,Z4804,Z295,Z295⟩,⟨Z1359,Z5748,Z1359,Z1359⟩,⟨(R u99 (R u75 Z2230 75) 99),Z7018,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,Z3101⟩,⟨⟨(R u75 Z557 75),Z5062,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1573 32),Z6090,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),Z7202,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3339⟩,⟨⟨Z764,Z5221,Z764,Z764⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6348,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7487,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3620⟩,⟨⟨(R Z1142 u85 85),Z5526,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u99 Z2021 99),Z6660,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u113 Z2927 113),Z7802,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u68 Z180 68),Z3876,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R Z1198 u85 85),Z5573,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2073 112),Z6900,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2985⟩,⟨⟨Z346,Z4897,Z346,Z346⟩,⟨(R u32 Z1426 32),Z5831,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2285 112),Z7080,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3157⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5101,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1627 32),Z6160,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2436 112),Z7271,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3449⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5266,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u68 Z1860 68),Z6421,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u118 Z2764 118),Z7545,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4740,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1241 96),Z5649,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2143,Z6943,Z2143,Z2143⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R u68 Z386 68),Z4922,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1482,Z5872,Z1482,Z1482⟩,⟨Z2335,Z7106,Z2335,Z2335⟩,Z3225⟩,⟨⟨Z676,Z5141,Z676,Z676⟩,⟨(R u96 Z1646 96),Z6220,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),Z7416,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3506⟩,⟨⟨Z1017,Z5330,Z1017,Z1017⟩,⟨Z1929,Z6544,Z1929,Z1929⟩,⟨Z2796,Z7609,Z2796,Z2796⟩,Z3759⟩⟩,⟨⟨⟨Z283,Z4769,Z283,Z283⟩,⟨Z1327,Z5720,Z1327,Z1327⟩,⟨Z2183,Z6993,Z2183,Z2183⟩,Z3054⟩,⟨⟨Z502,Z5007,Z502,Z502⟩,⟨(R u32 Z1534 32),Z6050,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),Z7162,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z720,Z5189,Z720,Z720⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6324,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2628,Z7466,Z2628,Z2628⟩,Z3564⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5422,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1991,Z6627,Z1991,Z1991⟩,⟨(R Z2839 u115 115),Z7748,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3821⟩⟩,⟨⟨⟨Z300,Z4815,Z300,Z300⟩,⟨(R Z1382 u25 25),Z5752,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2243 48),Z7035,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3108⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5066,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1577 32),Z6102,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2404 48),Z7212,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3392⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5228,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6372,Z1818,Z1818⟩,⟨(R Z2679 u115 115),Z7494,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3639⟩,⟨⟨(R u21 Z1159 21),Z5537,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2035 48),Z6692,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7815,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3856⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25991 ok25991)
