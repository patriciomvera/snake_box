import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 1126035154961088534) (lf 57349)) (node (lf 97318524477583) (lf 9150566937645734903848) (lf 9224444023316650246252) (lf 97318524477583)) (node (lf 61028197556295) (lf 2105366) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735727) (lf 1062926485121548300) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9961448981879765196806) (lf 6641602564839673528336) (lf 1107976775717404708) (lf 9961448981879765196806)) (node (lf 12416639145) (lf 9150666020136072118318) (lf 12416639145) (lf 12416639145)) (node (lf 52232641372183) (lf 344097) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727731871803) (lf 1062927584633110542) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 118759605141657) (lf 9297870667660967264284) (lf 111061815083046) (lf 118759605141657)) (node (lf 516153) (lf 9371927886321861476428) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 17248993398) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 294932) (lf 3350935) (lf 3350935))) (node (node (lf 1324083581899038726) (lf 8043564129339985739806) (lf 1071967769371164722) (lf 1324083581899038726)) (node (lf 119310502125765) (lf 88520081489932) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551554600) (lf 1062924286098292744) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3195179) (lf 213014) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543626759) (lf 3309935) (lf 107756703268890) (lf 1543626759)) (node (lf 7583703081) (lf 7527082324569524437036) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 141298384551972) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695729) (lf 9224443970540092112908) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361898509) (lf 9371873810140984098832) (lf 409636) (lf 44531361898509)) (node (lf 67623924949035) (lf 9298086853637220974644) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901719) (lf 141303753916466) (lf 8120901719) (lf 8120901719)) (node (lf 1144052309766652090) (lf 9224254820455253835790) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 51129237069837) (lf 7600842270470639566876) (lf 111055640870954) (lf 51129237069837)) (node (lf 2105533) (lf 9372081014206750490710) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 74770146295816) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 107756703334420) (lf 3408145) (lf 3408145))) (node (node (lf 57727112224777) (lf 9150422816960100646942) (lf 16509747250) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 1157555955514064908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 129751499767816) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 909818389160312854) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869319544422404) (lf 3473785) (lf 891820483057057818) (lf 79791760605869319544422404)) (node (lf 33538661834789) (lf 7896107278036934131756) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 2105380) (lf 5436448841) (lf 5436448841)) (node (lf 203417839386674) (lf 747675606019391502) (lf 203417839386674) (lf 203417839386674))) (node (node (lf 7674638256168252850312) (lf 8855193843688383250456) (lf 1062977062656868388) (lf 7674638256168252850312)) (node (lf 8389107765) (lf 8855355991966666555450) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 1157555959406379078) (lf 14564270233) (lf 14564270233)) (node (lf 1153060608667254972) (lf 135249460641806) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 52231030431771) (lf 8043618171436002656284) (lf 1062960569982205994) (lf 52231030431771)) (node (lf 125908377215173) (lf 1319041) (lf 125908377215173) (lf 125908377215173)) (node (lf 729169) (lf 909801896485765128) (lf 729169) (lf 729169)) (node (lf 3522841) (lf 909835981346619412) (lf 3522841) (lf 3522841))) (node (node (lf 163831125213227) (lf 9371927861033094037534) (lf 135253084520516) (lf 163831125213227)) (node (lf 1679437) (lf 891801246435426318) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 1062926485121302540) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162439) (lf 111055640870934) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9887797121271134789636) (lf 3473791) (lf 15570108442) (lf 9887797121271134789636)) (node (lf 93696104730989123407855638) (lf 7600896323561772761134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698602709) (lf 1157560355305472038) (lf 14698602709) (lf 14698602709)) (node (lf 139654554370230) (lf 9529753614) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 47832447049751) (lf 9372026936926361485336) (lf 11140415526) (lf 47832447049751)) (node (lf 8523341883) (lf 7600977402648716738632) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051466) (lf 17248878696) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056895) (lf 137447140933652) (lf 1056895) (lf 1056895))) (node (node (lf 1319071) (lf 9298140883638609985564) (lf 891820483057057842) (lf 1319071)) (node (lf 117661570236615) (lf 1157533965012746248) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105553) (lf 9127100424) (lf 2105553) (lf 2105553)) (node (lf 3178789) (lf 15838576660) (lf 3178789) (lf 3178789))) (node (node (lf 1062952877965025420) (lf 8855256902879259574312) (lf 9224434997425697816650) (lf 1062952877965025420)) (node (lf 130305886871749) (lf 10804822036) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 882782497342259212) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3457357) (lf 1062960569982205974) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 107756703219738) (lf 2483101701)) (node (lf 855780697969049742) (lf 9298239969427482083368) (lf 9224480053213180903534) (lf 855780697969049742)) (node (lf 61028197523471) (lf 17247322138) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407411798191) (lf 7453367388276404027404) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 96217938927759) (lf 7895981161854204739600) (lf 111055640805412) (lf 96217938927759)) (node (lf 12416622745) (lf 6863008549512073887796) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215052822) (lf 141304022384682) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 1125977980355821582) (lf 8255135803) (lf 8255135803))) (node (node (lf 50029859676187) (lf 8043537106642709839900) (lf 127554489745446) (lf 50029859676187)) (node (lf 466993) (lf 9372081008709192351820) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 630578717978099720) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 91262820859924) (lf 3514795) (lf 3514795))) (node (node (lf 100067236446375) (lf 7527082316872943042590) (lf 1062977062656868402) (lf 100067236446375)) (node (lf 114912455614601) (lf 88520081621004) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 1125974681821003784) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326251) (lf 3355738134) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 129749620178970) (lf 4764917767)) (node (lf 11879702673) (lf 8043591158634331406380) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491791) (lf 107762944606244) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279994892218925104) (lf 78067741655054) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82208726765350394861289480) (lf 6346382606463792283672) (lf 1062957271447273508) (lf 82208726765350394861289480)) (node (lf 12752224443) (lf 8855419039062914973748) (lf 12752224443) (lf 12752224443)) (node (lf 5973385241) (lf 1157552660737228868) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227553852) (lf 8781559984283183562766) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 85837127663781805736230924) (lf 7600869292068403839004) (lf 409642) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9298276025712291807322) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 1044909887320129544) (lf 14967070879) (lf 14967070879)) (node (lf 3522833) (lf 129749620244500) (lf 3522833) (lf 3522833))) (node (node (lf 128104984289447) (lf 7600977379558972555294) (lf 8781560013969997512772) (lf 128104984289447)) (node (lf 181424653697099) (lf 1157562552583929868) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846250187) (lf 9076870015751124008968) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 1107976775717404694) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 1071964470836232218) (lf 110512261243017)) (node (lf 12617973941) (lf 7600977387255553949740) (lf 12617973941) (lf 12617973941)) (node (lf 5436416017) (lf 137447611514916) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 909805195020648462) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46731190542357) (lf 7600842268271616311320) (lf 15838576676) (lf 46731190542357)) (node (lf 12685107373) (lf 8855364999165921312826) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978075) (lf 1126008769299300422) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243663455) (lf 2416099348) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 86441664369572614550798350) (lf 9371783744745506291740) (lf 1071984262045827114) (lf 86441664369572614550798350)) (node (lf 125358017413317) (lf 725157614459142152) (lf 125358017413317) (lf 125358017413317)) (node (lf 1827037) (lf 747672307484540936) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 1126008766681628692) (lf 3375389) (lf 3375389))) (node (node (lf 59926672416811) (lf 7379481348182792060968) (lf 111063962566726) (lf 59926672416811)) (node (lf 59928551710789) (lf 1044923633766301710) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 76968230043660) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342663) (lf 409622) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112711552966797) (lf 7526956208386795044880) (lf 1108015258624950298) (lf 112711552966797)) (node (lf 135252682408119) (lf 8855337970971087274030) (lf 135252682408119) (lf 135252682408119)) (node (lf 14631485652) (lf 8657453098) (lf 14631485652) (lf 14631485652)) (node (lf 13872528070709319761976) (lf 7231871352502177021966) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10256777044239291965446) (lf 6420178592157042720796) (lf 1044926379994791974) (lf 10256777044239291965446)) (node (lf 8523341855) (lf 8855365006862502707272) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 1157555961956515948) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 111055640674324) (lf 2105599) (lf 2105599))) (node (node (lf 29140078370853) (lf 6420223629252828135454) (lf 1071964470836232242) (lf 29140078370853)) (node (lf 1646665) (lf 1157554855733985288) (lf 1646665) (lf 1646665)) (node (lf 1917156) (lf 747672308289945608) (lf 1917156) (lf 1917156)) (node (lf 3309861) (lf 1126030756914511892) (lf 3309861) (lf 3309861))) (node (node (lf 26941189349391) (lf 9371783751342576058408) (lf 135253487173706) (lf 26941189349391)) (node (lf 130306155323589) (lf 270356) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574799) (lf 747674506776330252) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457359) (lf 1126010965704917014) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 4630618117) (lf 3342697) (lf 130849265975322) (lf 4630618117)) (node (lf 8781505959783715618958) (lf 6641611587432091074604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 111059332055066) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080995317913600174) (lf 8707773006888699510796) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 95668115996815) (lf 7527055287578597376016) (lf 135247849406500) (lf 95668115996815)) (node (lf 16711622809) (lf 7600977391653600460852) (lf 16711622809) (lf 16711622809)) (node (lf 14967038151) (lf 129749620244513) (lf 14967038151) (lf 14967038151)) (node (lf 140204578791643) (lf 1044913185855258638) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1270064574955225115) (lf 7527046286976412385308) (lf 9076861025044543668262) (lf 1270064574955225115)) (node (lf 1564861) (lf 9150666037728258162766) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 639585916293333000) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 11140382740) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 8043600158137004769310) (lf 1126027458379579442) (lf 1384489)) (node (lf 128107132035269) (lf 1157532865769537548) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 8707754990291166740488) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522861) (lf 129749620129814) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13745036271621) (lf 3359091) (lf 107756703334426) (lf 13745036271621)) (node (lf 11879653521) (lf 9371756731943835041836) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297806) (lf 111061479538724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014928) (lf 882783596853755918) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 82209907429036952849055752) (lf 7895909108658213191704) (lf 1126007667169984548) (lf 82209907429036952849055752)) (node (lf 16778756283) (lf 9372080995515052818484) (lf 16778756283) (lf 16778756283)) (node (lf 14564384981) (lf 17248583748) (lf 14564384981) (lf 14564384981)) (node (lf 139105067180253) (lf 8781695092272004923406) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120958896832669) (lf 6863008536317934354460) (lf 1071964470836232234) (lf 120958896832669)) (node (lf 1613893) (lf 9372063014101892137072) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 1107960283042840584) (lf 17114587343) (lf 17114587343)) (node (lf 3326229) (lf 137447141163028) (lf 3326229) (lf 3326229))) (node (node (lf 828759099802173576) (lf 8043708244528061857822) (lf 127556503011396) (lf 828759099802173576)) (node (lf 129206509478091) (lf 88520215707662) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930605) (lf 78074720927756) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 111055640805398) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109962438312073) (lf 3441021) (lf 1062958370958917658) (lf 109962438312073)) (node (lf 1540277) (lf 8043708252224643252268) (lf 1540277) (lf 1540277)) (node (lf 16174948559) (lf 91262820859937) (lf 16174948559) (lf 16174948559)) (node (lf 69826975031351) (lf 9529638926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182981059645284720644) (lf 7822230218754297856024) (lf 1126030756914511908) (lf 10182981059645284720644)) (node (lf 16980091061) (lf 8855419042361449857082) (lf 16980091061) (lf 16980091061)) (node (lf 12765570287955624935450) (lf 1157554860163170378) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 115457138711701987074490430) (lf 107756703105044) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122058542678175) (lf 9298077833243826683932) (lf 1108015258624950314) (lf 122058542678175)) (node (lf 47834058006599) (lf 141296371138568) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 9127018504) (lf 1826977) (lf 1826977)) (node (lf 3490077) (lf 13556596756) (lf 3490077) (lf 3490077))) (node (node (lf 59926403915789) (lf 8855220874082240544808) (lf 9224434995226674561094) (lf 59926403915789)) (node (lf 59928551661581) (lf 1157554856136638478) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 1062926485121318924) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539273) (lf 13153894422) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112161730035853) (lf 7600761199080276983824) (lf 16778215450) (lf 112161730035853)) (node (lf 3825655833) (lf 9371864819434403758126) (lf 3825655833) (lf 3825655833)) (node (lf 12544200349672429617172) (lf 108862456250410) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9445854497302006923448) (lf 8781397854696597929998) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 31337759301641) (lf 7379409283991684235292) (lf 1125991174495420454) (lf 31337759301641)) (node (lf 17114325179) (lf 9298239987019668127816) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 1126029660020228204) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 91262015537172) (lf 3162371) (lf 3162371))) (node (node (lf 1315075283132653572) (lf 6641602572536254922782) (lf 909835981346619442) (lf 1315075283132653572)) (node (lf 57729259986953) (lf 17248092168) (lf 57729259986953) (lf 57729259986953)) (node (lf 129757943210180) (lf 74770146476040) (lf 129757943210180) (lf 129757943210180)) (node (lf 3227943) (lf 2416132118) (lf 3227943) (lf 3227943))) (node (node (lf 61026049810471) (lf 8855337967672552390696) (lf 129757942218856) (lf 61026049810471)) (node (lf 130306960629901) (lf 10804871190) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648386740367253582) (lf 882782497342308364) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3424599) (lf 1071986461069115414) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1006706695) (lf 3342701) (lf 91262283989018) (lf 1006706695)) (node (lf 3288719377) (lf 9371729710346070769708) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 1056794) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856946281) (lf 8781713105571002810380) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113261375897743) (lf 8043618164838932889616) (lf 111055640870948) (lf 113261375897743)) (node (lf 67624059232283) (lf 9298077846437966217268) (lf 67624059232283) (lf 67624059232283)) (node (lf 1108007568621101254) (lf 409633) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144052860663447770) (lf 1107963581577969678) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 15944730714125) (lf 9297933718055750565916) (lf 135251071254566) (lf 15944730714125)) (node (lf 2105535) (lf 9372081009808703979598) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 7231763262812585050120) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 130849266024468) (lf 3211535) (lf 3211535))) (node (node (lf 57727112241189) (lf 7822257243650597011486) (lf 1126029657402867762) (lf 57727112241189)) (node (lf 128106595131529) (lf 1044923633632083980) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992018976014504) (lf 9224281838754483224584) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3195187) (lf 137447141048342) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 129749620244506) (lf 40134926082057)) (node (lf 3959857203) (lf 8855274919476792344620) (lf 3959857203) (lf 3959857203)) (node (lf 5436465229) (lf 141303216980004) (lf 5436465229) (lf 5436465229)) (node (lf 9445818463007429755056) (lf 1062927584632930318) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 114908697059465) (lf 7526983234382605828120) (lf 1071967769371164708) (lf 114908697059465)) (node (lf 4094124061) (lf 9150666024534118629430) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 1157536168196784198) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606910172) (lf 129751902421006) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 34636696870935) (lf 7527109337371195686940) (lf 1071965570347876394) (lf 34636696870935)) (node (lf 1459212463588810756) (lf 88520082333708) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 778329) (lf 74769609441288) (lf 778329) (lf 778329)) (node (lf 3408153) (lf 1071964470836232212) (lf 3408153) (lf 3408153))) (node (node (lf 8560118009301034123400) (lf 8043744273325080887326) (lf 9224434994127162933316) (lf 8560118009301034123400)) (node (lf 119860593524939) (lf 141296773971982) (lf 119860593524939) (lf 119860593524939)) (node (lf 1639371844329504812) (lf 76969169551372) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3195205) (lf 135247849406486) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42333143965709) (lf 3359103) (lf 13556596762) (lf 42333143965709)) (node (lf 65424633258023) (lf 8855419034664868462636) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432081) (lf 1157552658723962918) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 747675606019506190) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836387863) (lf 7527091320773662916632) (lf 91262820892710) (lf 47830836387863)) (node (lf 9298010295745849426076) (lf 9298239979323086733370) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16846135515) (lf 1157560357721391178) (lf 16846135515) (lf 16846135515)) (node (lf 9445881521099733975230) (lf 129749620015124) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270367) (lf 8043735265026314502172) (lf 1126030756914511914) (lf 270367)) (node (lf 1468220762355195910) (lf 88519813185544) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1810593) (lf 882780298319003656) (lf 1810593) (lf 1810593)) (node (lf 3440927) (lf 15570108436) (lf 3440927) (lf 3440927))) (node (node (lf 130304812884109) (lf 7527082322370501181480) (lf 8781695125257353756746) (lf 130304812884109)) (node (lf 114912724082885) (lf 1157560353694859278) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 76969169600524) (lf 139104127393965) (lf 139104127393965)) (node (lf 3260747) (lf 1062958370958917654) (lf 3260747) (lf 3260747)))) (node (node (node (lf 25840603766799) (lf 7526983229984559317008) (lf 909818389160312868) (lf 25840603766799)) (node (lf 8120639541) (lf 9298086850338686091310) (lf 8120639541) (lf 8120639541)) (node (lf 120960776315076) (lf 129753177489450) (lf 120960776315076) (lf 120960776315076)) (node (lf 69827377979483) (lf 78068681359374) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210760) (lf 7895918118056491204636) (lf 107763280150566) (lf 84628054252200188107210760)) (node (lf 12819226783) (lf 8855365009061525962828) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 1157560360137310318) (lf 14832853205) (lf 14832853205)) (node (lf 3260675) (lf 111055640756244) (lf 3260675) (lf 3260675))) (node (node (lf 30239724216359) (lf 8043555122140730982430) (lf 13288128562) (lf 30239724216359)) (node (lf 99135164195684672269221896) (lf 1157562552315494408) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 1107960283043020808) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424553) (lf 108856348983318) (lf 3424553) (lf 3424553))) (node (node (lf 61027123585063) (lf 8855364989270316662824) (lf 135255500439656) (lf 61027123585063)) (node (lf 8707854109071898132620) (lf 129753177489430) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 1125976880844193804) (lf 140203907735787) (lf 140203907735787)) (node (lf 3490139) (lf 1108016358136594454) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 17314136068) (lf 3440993) (lf 91262015537178) (lf 17314136068)) (node (lf 131403519221927) (lf 9298140890235679752232) (lf 135255768875116) (lf 131403519221927)) (node (lf 43435743043599) (lf 141303753916438) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507191861423) (lf 1071933684510507020) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 9961593097067841052678) (lf 6862963493724590800912) (lf 1125991174495322148) (lf 9961593097067841052678)) (node (lf 12416639129) (lf 9298239972726016966702) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 1318954) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523833435) (lf 1071934784022069262) (lf 8523833435) (lf 8523833435))) (node (node (lf 972878685320454280) (lf 9371657643955939688476) (lf 9076707902657212792870) (lf 972878685320454280)) (node (lf 516145) (lf 9372026965513663807564) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 16778535034) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 135247849357332) (lf 3416479) (lf 3416479))) (node (node (lf 1324087979945549830) (lf 9150368773764572102686) (lf 13556596786) (lf 1324087979945549830)) (node (lf 128106595147973) (lf 88520081571852) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598065704) (lf 1071931485487251464) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3244331) (lf 137447140966422) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617368583) (lf 3342703) (lf 108856349114394) (lf 2617368583)) (node (lf 7583703057) (lf 7600869300864496861228) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491847) (lf 10804871204) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991999184976) (lf 135249326424076) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 26939175837705) (lf 9372026932528314974224) (lf 135247849472036) (lf 26939175837705)) (node (lf 67623924949019) (lf 8043735278220454035508) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 141304022384690) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 108861181181966) (lf 2072701) (lf 2072701))) (node (node (lf 85835946946058649289785356) (lf 8043564128240474112028) (lf 127550328553514) (lf 85835946946058649289785356)) (node (lf 1515697) (lf 9150666044325327929434) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 882780298318872584) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 108856349179924) (lf 3440913) (lf 3440913))) (node (node (lf 89464347826477860678582280) (lf 9297996769550045495326) (lf 16778215474) (lf 89464347826477860678582280)) (node (lf 8560262142083443753096) (lf 10805673996) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 9076861008551869251592) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 1044926379994693654) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 909834881834975258) (lf 92919001391241)) (node (lf 29140480991253) (lf 8043681230626878980140) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965261) (lf 141303753916452) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 78068144324622) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 6641602569237720039448) (lf 15570108452) (lf 7674638256168252833928)) (node (lf 4094009373) (lf 9298077849736501100602) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 13288874054) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 137448483930126) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 8855274910680699322396) (lf 1071967769371164714) (lf 34636696838159)) (node (lf 125908377247941) (lf 137449759055994) (lf 125908377247941) (lf 125908377247941)) (node (lf 1056857) (lf 1062924286098063368) (lf 1056857) (lf 1056857)) (node (lf 3244315) (lf 1044943972181000212) (lf 3244315) (lf 3244315))) (node (node (lf 163831125229611) (lf 9372026940224896368670) (lf 137452107808836) (lf 163831125229611)) (node (lf 44535388921925) (lf 1157533965415399438) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639757) (lf 9395404812) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211591) (lf 127550328553494) (lf 3211591) (lf 3211591)))) (node (node (node (lf 95118293082253) (lf 3506559) (lf 1126027458379579418) (lf 95118293082253)) (node (lf 135802102669479) (lf 8043618181331607306286) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761493) (lf 1125991177113255974) (lf 1761493) (lf 1761493)) (node (lf 2039929) (lf 1107963581577854990) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856673923078) (lf 9372080980121890029592) (lf 1107976775717437478) (lf 10256632915856673923078)) (node (lf 4228309023) (lf 8855355999663247949896) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 1157560359734657128) (lf 1810525) (lf 1810525)) (node (lf 1056893) (lf 2416132116) (lf 1056893) (lf 1056893))) (node (node (lf 1319069) (lf 9371927859933582409756) (lf 909834881834975282) (lf 1319069)) (node (lf 13826064583) (lf 1157536164036034568) (lf 13826064583) (lf 13826064583)) (node (lf 1712289) (lf 1107960283042971656) (lf 1712289) (lf 1712289)) (node (lf 3195173) (lf 1126029657402867732) (lf 3195173) (lf 3195173))) (node (node (lf 129754989961356) (lf 9150404808059149271080) (lf 130855440597066) (lf 129754989961356)) (node (lf 112713566560397) (lf 141300532297748) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 909804095509135372) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3490125) (lf 1071967769371164694) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 4630585349) (lf 3539297) (lf 108856349065242) (lf 4630585349)) (node (lf 1071961176731410598) (lf 9372026945722454507560) (lf 137455463252086) (lf 1071961176731410598)) (node (lf 61029271330831) (lf 17247387674) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203773255855) (lf 107761535320076) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113810124972175) (lf 8043555114444149587984) (lf 129749620178980) (lf 113810124972175)) (node (lf 16711622837) (lf 9371765743541136310324) (lf 16711622837) (lf 16711622837)) (node (lf 14564384967) (lf 141300532297778) (lf 14564384967) (lf 14564384967)) (node (lf 140204713140459) (lf 882783596854001678) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 50031738724379) (lf 8855193845887406506012) (lf 9224416963235979001894) (lf 50031738724379)) (node (lf 1056825) (lf 8855419053356566134862) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 9076428662987640897544) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 882796790993436692) (lf 3547567) (lf 3547567))) (node (node (lf 11678318759) (lf 8043591150937750011934) (lf 1071984262045827122) (lf 11678318759)) (node (lf 128107668906183) (lf 141296639754252) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474212521) (lf 107761266884616) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391789) (lf 107756703219734) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 130849266024474) (lf 4765048839)) (node (lf 16174686383) (lf 8855247897879028072492) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297862) (lf 141300398063652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107241) (lf 747675606019375118) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 82209907356971112272592904) (lf 6715317487938654404632) (lf 1071964470836232228) (lf 82209907356971112272592904)) (node (lf 137451705696443) (lf 9298140896832749518900) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901705) (lf 1157554859760517188) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227422780) (lf 111060204470286) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121508719730829) (lf 8043591149838238384156) (lf 135247849472042) (lf 121508719730829)) (node (lf 2105521) (lf 9372063002007264231514) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 1062924286098046984) (lf 14967038159) (lf 14967038159)) (node (lf 3178773) (lf 130849266090004) (lf 3178773) (lf 3178773))) (node (node (lf 101716168335497) (lf 8043699237328807100446) (lf 111063828348996) (lf 101716168335497)) (node (lf 181425459003467) (lf 141296773791758) (lf 181425459003467) (lf 181425459003467)) (node (lf 1126030764565946570) (lf 135249057988616) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3408193) (lf 1125991174495322134) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92369178460297) (lf 3375485) (lf 13153894426) (lf 92369178460297)) (node (lf 12617973941) (lf 8043699245025388494892) (lf 12617973941) (lf 12617973941)) (node (lf 7583965201) (lf 141304022384676) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 1044913185855029262) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46732801155093) (lf 6862999526919656341528) (lf 1126029657402867748) (lf 46732801155093)) (node (lf 12685107357) (lf 9298086856935755857978) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 1157562556476244038) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186634747966) (lf 91262015422484) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550765582) (lf 8043681221830785957916) (lf 15570108458) (lf 86441664369572614550765582)) (node (lf 125358554284229) (lf 1157503178686709768) (lf 125358554284229) (lf 125358554284229)) (node (lf 1827033) (lf 74770146344968) (lf 1827033) (lf 1827033)) (node (lf 3391773) (lf 1044946171204288532) (lf 3391773) (lf 3391773))) (node (node (lf 24741897609229) (lf 7527055300772736909352) (lf 127556637229126) (lf 24741897609229)) (node (lf 42336231399437) (lf 1044913187533422606) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 76968632696844) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424585) (lf 137447141163030) (lf 3424585) (lf 3424585)))) (node (node (node (lf 94568470151309) (lf 5829873768000938803216) (lf 1126029657402867738) (lf 94568470151309)) (node (lf 135252279746726) (lf 9150485876150976970798) (lf 135252279746726) (lf 135252279746726)) (node (lf 1744981) (lf 17247387690) (lf 1744981) (lf 1744981)) (node (lf 136905775456473) (lf 7453232281387094294542) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1253401) (lf 6641539521041959993372) (lf 1062940778772709414) (lf 1253401)) (node (lf 12819325111) (lf 9150512912042392404040) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 15839010924) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 129749620047892) (lf 2105597) (lf 2105597))) (node (node (lf 24741763391493) (lf 6862945487022662680606) (lf 13153894450) (lf 24741763391493)) (node (lf 57729259987013) (lf 1071945231127920648) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 8707610875103090622472) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 16509747220) (lf 3326245) (lf 3326245))) (node (node (lf 61026184060971) (lf 7527172394363048755240) (lf 137452510462026) (lf 61026184060971)) (node (lf 130306155323533) (lf 1318932) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 7231871351402665394188) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391829) (lf 1071984262045827094) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 2483200005) (lf 3178861) (lf 294938) (lf 2483200005)) (node (lf 1071961176664227982) (lf 7527055302971760164908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858300559) (lf 129753177489434) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788145326) (lf 9224281840953506480140) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113260302041231) (lf 7600842263873569800208) (lf 137447141097508) (lf 113260302041231)) (node (lf 1531963) (lf 7822338320538517733428) (lf 1531963) (lf 1531963)) (node (lf 16577716439) (lf 129751030005810) (lf 16577716439) (lf 16577716439)) (node (lf 140204578791611) (lf 1062927584633176078) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1270064576834273307) (lf 7822194192156302082076) (lf 9224434977634488516646) (lf 1270064576834273307)) (node (lf 1564857) (lf 9298239990318203011150) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 6124958618387998687240) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 1107976775717404692) (lf 3244301) (lf 3244301))) (node (node (lf 26940786663461) (lf 7379535385880762466334) (lf 1071986461069115442) (lf 26940786663461)) (node (lf 114912455598217) (lf 891801246301208588) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 108860778528776) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359023) (lf 130849265975318) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3391859) (lf 108856349179930) (lf 22541666230281)) (node (lf 16174686377) (lf 7379535393577343860780) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 141300800765988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014896) (lf 891790796242714638) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 79724190736521) (lf 8043483061248158040088) (lf 13288128548) (lf 79724190736521)) (node (lf 16778772667) (lf 8043618185729653817398) (lf 16778772667) (lf 16778772667)) (node (lf 14564384969) (lf 1157560357318737988) (lf 14564384969) (lf 14564384969)) (node (lf 139105067180221) (lf 127552879132686) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 990895282853224588) (lf 7896026204447548293148) (lf 13153894442) (lf 990895282853224588)) (node (lf 46734412161093) (lf 9372081028500401651824) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 1125974681820758024) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 909834881834975252) (lf 3211543) (lf 3211543))) (node (node (lf 1044936280432255142) (lf 8855364983772758523934) (lf 9076843027138708570180) (lf 1044936280432255142)) (node (lf 129207314784459) (lf 141296773922830) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 76967290503180) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522881) (lf 129749620178966) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900812294652559497) (lf 3473789) (lf 1071965570347876378) (lf 900812294652559497)) (node (lf 12617973941) (lf 8855364991469339918380) (lf 12617973941) (lf 12617973941)) (node (lf 14027448465) (lf 141298384650278) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672215) (lf 9529671694) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10182981059645553156100) (lf 8043591147639215128600) (lf 16509747236) (lf 10182981059645553156100)) (node (lf 12684992669) (lf 9150566947541339553850) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844770185242) (lf 1157555959674814538) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 140204578889967) (lf 108856348950548) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 999903581619609742) (lf 9371864809538799108124) (lf 1126029657402867754) (lf 999903581619609742)) (node (lf 43435608825863) (lf 88519813021704) (lf 43435608825863) (lf 43435608825863)) (node (lf 1810649) (lf 1125974681820807176) (lf 1810649) (lf 1810649)) (node (lf 3522845) (lf 1107996566926999572) (lf 3522845) (lf 3522845))) (node (node (lf 90673421238059478307651596) (lf 9150368779262130241576) (lf 130855172161606) (lf 90673421238059478307651596)) (node (lf 100344237589254090412032012) (lf 1157555955648282638) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 9395421196) (lf 139104127590605) (lf 139104127590605)) (node (lf 3162443) (lf 1126007667169984534) (lf 3162443) (lf 3162443)))) (node (node (node (lf 918828892453732493) (lf 8043483056850111528976) (lf 1126035154961088538) (lf 918828892453732493)) (node (lf 8120639543) (lf 8043708253324154880046) (lf 8120639543) (lf 8120639543)) (node (lf 1531274456747122708) (lf 141300532297770) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1153058409375531192) (lf 91268994875406) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 48929945346057) (lf 7526983236581629083676) (lf 7453367402570055188518) (lf 48929945346057)) (node (lf 12819292335) (lf 9372026963314640552008) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1157562559026380908) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 2818867220) (lf 3195139) (lf 3195139))) (node (node (lf 1315079681179164676) (lf 6862963501421172195358) (lf 1044943972181000242) (lf 1315079681179164676)) (node (lf 57730333745221) (lf 1107974028146950152) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 882780298319052808) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 91262015455254) (lf 3260711) (lf 3260711))) (node (node (lf 34637770743823) (lf 9298059825442386935848) (lf 9224435013918372233320) (lf 34637770743823)) (node (lf 8707854109071898132676) (lf 17247322134) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648379043718479918) (lf 909804095509184524) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3539287) (lf 15838576662) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1543577607) (lf 3211631) (lf 909818389160312858) (lf 1543577607)) (node (lf 7583703087) (lf 6715425585324827770924) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717255) (lf 2105370) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946257) (lf 129751768203276) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187857) (lf 8043681215233716191248) (lf 127550328553508) (lf 1187857)) (node (lf 34638576050203) (lf 9371864822732938641460) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 1318962) (lf 1777753) (lf 1777753)) (node (lf 1144052860663447738) (lf 1125977980355887118) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 33537051025429) (lf 6715398554930970476572) (lf 137450094542886) (lf 33537051025429)) (node (lf 1548473) (lf 9372026969911710318676) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 78074452492296) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 344084) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241161) (lf 7896044219945569435678) (lf 15972810802) (lf 57727112241161)) (node (lf 128107132035209) (lf 1157552656979132428) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020815994978472) (lf 8781695088973470040072) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3227955) (lf 91262283989014) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79790579942186610048679940) (lf 3408249) (lf 130849266090010) (lf 79790579942186610048679940)) (node (lf 1378133375436881971) (lf 9297996777246626889772) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465225) (lf 294945) (lf 5436465225) (lf 5436465225)) (node (lf 1007735) (lf 1071934784021889038) (lf 1007735) (lf 1007735))) (node (node (lf 97316510998665) (lf 7600770210677578252312) (lf 13556596772) (lf 97316510998665)) (node (lf 8389107771) (lf 9372080996614564446262) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 1044943976006484038) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606910140) (lf 9224434964440348983310) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 52228882915351) (lf 7600896313666168111132) (lf 13288128554) (lf 52228882915351)) (node (lf 1459212463857246212) (lf 88520216551438) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 778321) (lf 74770146312200) (lf 778321) (lf 778321)) (node (lf 3424537) (lf 13153894420) (lf 3424537) (lf 3424537))) (node (node (lf 1044936280432255112) (lf 8855419026968287068190) (lf 130855037943876) (lf 1044936280432255112)) (node (lf 128656686547147) (lf 88520215904270) (lf 128656686547147) (lf 128656686547147)) (node (lf 1639378441399271468) (lf 882782497342128140) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3227973) (lf 137447141097494) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42334217707533) (lf 3383707) (lf 1107996566926999578) (lf 42334217707533)) (node (lf 65424633258007) (lf 9298140892434703007788) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948553) (lf 1157554857747251238) (lf 16174948553) (lf 16174948553)) (node (lf 139654621749462) (lf 78068681310222) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 30238247673863) (lf 8043618169236979400728) (lf 882796790993469478) (lf 30238247673863)) (node (lf 4228341815) (lf 9372026955618059157562) (lf 4228341815) (lf 4228341815)) (node (lf 14967070923) (lf 1157554862176436328) (lf 14967070923) (lf 14967070923)) (node (lf 9445881521099197104318) (lf 130849265860628) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 270365) (lf 8043744272225569259548) (lf 16509747242) (lf 270365)) (node (lf 1468220762757849094) (lf 141296371318792) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1777873) (lf 909801896485879816) (lf 1777873) (lf 1777873)) (node (lf 3473695) (lf 1108013059601661972) (lf 3473695) (lf 3473695))) (node (node (lf 103365905588364) (lf 7822230227550390878248) (lf 127556905664586) (lf 103365905588364)) (node (lf 130306155323595) (lf 1157562552718147598) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 9395453964) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3293515) (lf 13288128534) (lf 3293515) (lf 3293515)))) (node (node (node (lf 43432789811215) (lf 8043492064049366286352) (lf 1062940778772611108) (lf 43432789811215)) (node (lf 3825541145) (lf 9371873826633658515502) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 141303082745898) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 891790796242894862) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107194376) (lf 8043492070646436053020) (lf 9076680881059448520742) (lf 84628054252200188107194376)) (node (lf 17114325167) (lf 9371873843126332932172) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1126030759531855982) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 127550328438804) (lf 3293443) (lf 3293443))) (node (node (lf 25841275035655) (lf 6715398556030482104350) (lf 1126008766681628722) (lf 25841275035655)) (node (lf 99135754527527676485877768) (lf 725157614727577612) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 882780298319118344) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506473) (lf 111055640674326) (lf 3506473) (lf 3506473))) (node (node (lf 61026049777679) (lf 9150512894450206359592) (lf 137454523727976) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 270358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090831) (lf 882782497342373900) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539291) (lf 1126030756914511894) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 872488965) (lf 3473761) (lf 2818867226) (lf 872488965)) (node (lf 105015105872015) (lf 9371927866530652176424) (lf 137454792163436) (lf 105015105872015)) (node (lf 52232104534031) (lf 137449758998550) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203773485263) (lf 9395650572) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9961593105863934074886) (lf 7379472327789397770256) (lf 3355787300) (lf 9961593105863934074886)) (node (lf 16711622839) (lf 9372062977818008420398) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856315822150) (lf 2105386) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 8523833403) (lf 9529802766) (lf 8523833403) (lf 8523833403))) (node (node (lf 972878685320454280) (lf 6641584557038233780252) (lf 9224281855247157641254) (lf 972878685320454280)) (node (lf 499769) (lf 9298276018015710412876) (lf 499769) (lf 499769)) (node (lf 14832803997) (lf 17249026170) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 137447141048340) (lf 3449251) (lf 3449251))) (node (node (lf 1324087980348203014) (lf 6715425577628246376478) (lf 1107996566926999602) (lf 1324087980348203014)) (node (lf 110514274869385) (lf 141296639705100) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 9127215112) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260715) (lf 91262015537174) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764852231) (lf 3375473) (lf 111055640805402) (lf 4764852231)) (node (lf 11879702701) (lf 7822230229749414133804) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 17247322148) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991998988336) (lf 137448349712396) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 44531361882121) (lf 9372080975723843518480) (lf 137447141163044) (lf 44531361882121)) (node (lf 67623924883483) (lf 8855392017465150701620) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973385289) (lf 1157533969039278148) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019293) (lf 8560199055398266290190) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736280084) (lf 6862999529118679597084) (lf 129749620244522) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 9298239996915272777818) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 891787497707831304) (lf 14967070927) (lf 14967070927)) (node (lf 3457297) (lf 111055640870932) (lf 3457297) (lf 3457297))) (node (node (lf 89464347826477860678565896) (lf 9371783745845017919518) (lf 108864805060676) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 17248124940) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 9224434961141814099976) (lf 16846282987) (lf 16846282987)) (node (lf 3522875) (lf 1062940778772611094) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110511187435657) (lf 3539321) (lf 1044942872669356058) (lf 110511187435657)) (node (lf 31339638464533) (lf 8855337969871575646252) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 137447141048353) (lf 5436448785) (lf 5436448785)) (node (lf 8523817079) (lf 78068681195534) (lf 8523817079) (lf 8523817079))) (node (node (lf 15944596496389) (lf 7527046284777389129752) (lf 1108013059601661988) (lf 15944596496389)) (node (lf 8389107757) (lf 9371864826031473524794) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 17248600134) (lf 1794139) (lf 1794139)) (node (lf 69827243729007) (lf 9224480000436622770190) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882882575) (lf 9150422815860589019164) (lf 13556596778) (lf 52228882882575)) (node (lf 1026937276964864197) (lf 725156514947497992) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1056849) (lf 9126985736) (lf 1056849) (lf 1056849)) (node (lf 3277083) (lf 1071965570347876372) (lf 3277083) (lf 3277083))) (node (node (lf 1417261) (lf 9372080983420424912926) (lf 9224480030123436720196) (lf 1417261)) (node (lf 59928820162635) (lf 1157536164438687758) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639725) (lf 1107962482066096140) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227975) (lf 129749620244502) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112710479126669) (lf 3539327) (lf 1071986461069115418) (lf 112710479126669)) (node (lf 135802505322663) (lf 8855274920576303972398) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794261) (lf 1157562554328760358) (lf 1794261) (lf 1794261)) (node (lf 13872528070710259286072) (lf 1125977980355772430) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10256777031044749778950) (lf 6198817663272125448220) (lf 882796790993535014) (lf 10256777031044749778950)) (node (lf 4228243487) (lf 9298077857433082495048) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 1126027460996972648) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 91262015455252) (lf 1056889) (lf 1056889))) (node (node (lf 1319065) (lf 9372026939125384740892) (lf 1044942872669356082) (lf 1319065)) (node (lf 14362935495) (lf 1044923633363648520) (lf 14362935495) (lf 14362935495)) (node (lf 9445732885817342951584) (lf 1125974681820889096) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227941) (lf 15972810772) (lf 3227941) (lf 3227941))) (node (node (lf 1062952877965025420) (lf 8043618178033072422952) (lf 9076870052035007725642) (lf 1062952877965025420)) (node (lf 121509793849485) (lf 127554154201108) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298240007367613317292) (lf 9395535884) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3539277) (lf 13556596758) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1409392645) (lf 3211625) (lf 111055640756250) (lf 1409392645)) (node (lf 1071953480082833550) (lf 9372062974519473537064) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100948774286038799349235726) (lf 108860308766746) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788374734) (lf 9076680866765797359628) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113811198713999) (lf 8855211853688846254096) (lf 130849266024484) (lf 113811198713999)) (node (lf 12416524441) (lf 7896044232040197341236) (lf 12416524441) (lf 12416524441)) (node (lf 16577667287) (lf 127550328553505) (lf 16577667287) (lf 16577667287)) (node (lf 140204713140443) (lf 891790796242960398) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 50031738740763) (lf 6641602571436743295004) (lf 8781713119864653971494) (lf 50031738740763)) (node (lf 1056817) (lf 9298140911126400680014) (lf 1056817) (lf 1056817)) (node (lf 1826911) (lf 639585915219591176) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1044926379994693652) (lf 3178761) (lf 3178761))) (node (node (lf 12215189671) (lf 6863008537417445982238) (lf 15570108466) (lf 12215189671)) (node (lf 119310502125705) (lf 88520081686540) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803273) (lf 9076680864566774104072) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457325) (lf 108856349065238) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3506545) (lf 344090) (lf 1122313)) (node (lf 11879686289) (lf 9150395803058917769260) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 108862456250404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191877809) (lf 78068144308238) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 82209907429036952849072140) (lf 6862891440528599253016) (lf 13153894436) (lf 82209907429036952849072140)) (node (lf 137451705696443) (lf 9298239976024551850036) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 1157555959272161348) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672121417788) (lf 9224281842053018107918) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103364831715468) (lf 8855247889082935050268) (lf 137447141163050) (lf 103364831715468)) (node (lf 2105505) (lf 9372081016405773746266) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 1071931485487005704) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 409620) (lf 3277077) (lf 3277077))) (node (node (lf 128105521160359) (lf 8855355976573503766558) (lf 9076707919149887209540) (lf 128105521160359)) (node (lf 181425459019851) (lf 78067540344846) (lf 181425459019851) (lf 181425459019851)) (node (lf 1941613) (lf 137448081276936) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 3355787286) (lf 3440961) (lf 3440961)))) (node (node (node (lf 109961364504713) (lf 3391869) (lf 1126007667169984538) (lf 109961364504713)) (node (lf 12617973941) (lf 8855355984270085161004) (lf 12617973941) (lf 12617973941)) (node (lf 14027448525) (lf 91270269976614) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 1062927584632946702) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46732801187861) (lf 7527082313574408159256) (lf 15972810788) (lf 46732801187861)) (node (lf 16980091067) (lf 9371873833230728282170) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 1044946175029739594) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634616894) (lf 2818752532) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 104464343359630) (lf 8043699236229295472668) (lf 1108013059601661994) (lf 104464343359630)) (node (lf 125358554316997) (lf 88519813005320) (lf 125358554316997) (lf 125358554316997)) (node (lf 1827025) (lf 882780298318921736) (lf 1827025) (lf 1827025)) (node (lf 3440925) (lf 1062960569982205972) (lf 3440925) (lf 3440925))) (node (node (lf 59926403964965) (lf 7600842277067709333544) (lf 8781713137456840015942) (lf 59926403964965)) (node (lf 59929625469003) (lf 1157552657113350158) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091597) (lf 76969169567756) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457353) (lf 909834881834975254) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112160656195725) (lf 6420169578360718196752) (lf 15972810778) (lf 112160656195725)) (node (lf 1107989974287311014) (lf 9371846805035894243374) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48933972254741) (lf 107760797122602) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456441) (lf 8560036925811680657422) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13745439023113) (lf 6715326497336932417564) (lf 11140481062) (lf 13745439023113)) (node (lf 12819325103) (lf 9371873840927309676616) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 17248911468) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 213012) (lf 2105593) (lf 2105593))) (node (node (lf 29139809902597) (lf 8043537107742221467678) (lf 1107993268392067122) (lf 29139809902597)) (node (lf 40136939708425) (lf 1157555955245629448) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 8781397851398063046664) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 16778215444) (lf 3162407) (lf 3162407))) (node (node (lf 34637770743847) (lf 7600959370658021179432) (lf 9224480033421971603530) (lf 34637770743847)) (node (lf 121509793800333) (lf 1056788) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 91268860657676) (lf 62129856700463) (lf 62129856700463)) (node (lf 3424597) (lf 15570108438) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 4630683653) (lf 3244397) (lf 135247849357338) (lf 4630683653)) (node (lf 3288719405) (lf 7600842279266732589100) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 141303216979994) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696787118) (lf 127552744914956) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 113261375783055) (lf 7527082309176361648144) (lf 107756703334436) (lf 113261375783055)) (node (lf 33539064487963) (lf 8043699249423435006004) (lf 33539064487963) (lf 33539064487963)) (node (lf 16577650887) (lf 141303082745906) (lf 16577650887) (lf 16577650887)) (node (lf 140204578660539) (lf 1071934784022134798) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1270064576834289691) (lf 8043555121041219354652) (lf 130853024677926) (lf 1270064576834289691)) (node (lf 1564849) (lf 9298276019115222040654) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 639585916695986184) (lf 6376087583) (lf 6376087583)) (node (lf 3293453) (lf 3355787284) (lf 3293453) (lf 3293453))) (node (node (lf 31338833174565) (lf 7527109338470707314718) (lf 15838576690) (lf 31338833174565)) (node (lf 128107668906181) (lf 1157533965281181708) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621449416) (lf 8560199052099731406856) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457327) (lf 294934) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852274697) (lf 3539315) (lf 111055640870938) (lf 40133852274697)) (node (lf 16174686353) (lf 7527109346167288709164) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 141302814277668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107209818288) (lf 909805195020632078) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 97316511015053) (lf 6420178589958019465240) (lf 1107994367903711268) (lf 97316511015053)) (node (lf 1548349) (lf 8855337975369133785142) (lf 1548349) (lf 1548349)) (node (lf 16711885015) (lf 1126007669787672644) (lf 16711885015) (lf 16711885015)) (node (lf 139105067049149) (lf 9224416950041839468558) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1302559) (lf 8043600157037493141532) (lf 1107993268392067114) (lf 1302559)) (node (lf 1459212463857270853) (lf 9372081032898448162936) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587295) (lf 74769206788104) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 1044942872669356052) (lf 3277079) (lf 3277079))) (node (node (lf 1044931881915957384) (lf 9371873817837565493278) (lf 129755526299716) (lf 1044931881915957384)) (node (lf 129207314800843) (lf 1157516373229092878) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 76967558938636) (lf 68726792233005) (lf 68726792233005)) (node (lf 3547567) (lf 130849266024470) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3506557) (lf 13288128538) (lf 1155085)) (node (lf 1499191) (lf 9298086849239174463532) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 1157532867514368038) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672183) (lf 1107963581577773070) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 17044108140551) (lf 8855247886883911794712) (lf 16778215460) (lf 17044108140551)) (node (lf 16980091053) (lf 9298140900131284402234) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 13557309514) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578889951) (lf 111055640641556) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 999903581619609742) (lf 8043708243428550230044) (lf 15972810794) (lf 999903581619609742)) (node (lf 1468220762757857351) (lf 141296371269640) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 747672307484622856) (lf 1810641) (lf 1810641)) (node (lf 3359007) (lf 1126010965704917012) (lf 3359007) (lf 3359007))) (node (node (lf 90673421238059478307602444) (lf 9297942731852075089960) (lf 135253218738246) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 10805690382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1125976880844029964) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195211) (lf 909835981346619414) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1171471) (lf 6346391609265000529936) (lf 91262820859940) (lf 1171471)) (node (lf 3825639465) (lf 8855364992568851546158) (lf 3825639465) (lf 3825639465)) (node (lf 14564368581) (lf 111061479538730) (lf 14564368581) (lf 14564368581)) (node (lf 2056315) (lf 9076545759876487626766) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 7600770212876601507868) (lf 8707745999584586399782) (lf 84626873552489231146975240)) (node (lf 12819292319) (lf 9372062992111659581512) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 15973228654) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 3355738132) (lf 3227907) (lf 3227907))) (node (node (lf 1315079681447600132) (lf 7527046288075924013086) (lf 1062958370958917682) (lf 1315079681447600132)) (node (lf 57729259970569) (lf 1157560353292206088) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 1071931485487185928) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 3355656214) (lf 3309863) (lf 3309863))) (node (node (lf 61027123585067) (lf 9371846801737359360040) (lf 130857453863016) (lf 61027123585067)) (node (lf 8117504253868195217548) (lf 127554154201110) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584177088541343790) (lf 9395585036) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3359067) (lf 1108015258624950294) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 2617319431) (lf 3244399) (lf 11140382746) (lf 2617319431)) (node (lf 3288702993) (lf 6862999537914772619308) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 141304022384666) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946225) (lf 9076861010750892507148) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9346855575561) (lf 7600977371862391160848) (lf 129749620244516) (lf 9346855575561)) (node (lf 67624193450011) (lf 7822347327737772490804) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401685) (lf 1056818) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663316666) (lf 7453367389375915655182) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 51129237069845) (lf 6862972507520915324956) (lf 107756703334442) (lf 51129237069845)) (node (lf 1548465) (lf 9372081013107238862932) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 74768267247624) (lf 8523604047) (lf 8523604047)) (node (lf 3293455) (lf 135247849406484) (lf 3293455) (lf 3293455))) (node (node (lf 57727649128485) (lf 8043618172535514284062) (lf 1108016358136594482) (lf 57727649128485)) (node (lf 8560262142083443769540) (lf 1157554856002420748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621220008) (lf 127552476479496) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3277107) (lf 91262820859926) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 409626) (lf 79791760533807327459983364)) (node (lf 31339638579237) (lf 9371783753541599313964) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965263) (lf 1318948) (lf 7583965263) (lf 7583965263)) (node (lf 974899) (lf 9529622542) (lf 974899) (lf 974899))) (node (node (lf 114908697043081) (lf 8043492068447412797464) (lf 1107996566926999588) (lf 114908697043081)) (node (lf 4094074925) (lf 8043681238323460374586) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 1157552660871446598) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606779068) (lf 130851414065166) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 34636696870927) (lf 7822257242551085383708) (lf 1126008766681628714) (lf 34636696870927)) (node (lf 117111747322053) (lf 141302814277665) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056863) (lf 882780298318888968) (lf 1056863) (lf 1056863)) (node (lf 3473689) (lf 1107993268392067092) (lf 3473689) (lf 3473689))) (node (node (lf 32438747504683) (lf 9150566932148176764958) (lf 9076870048736472842308) (lf 32438747504683)) (node (lf 128657491853515) (lf 882794047180668942) (lf 128657491853515) (lf 128657491853515)) (node (lf 139104396091627) (lf 891789696731086860) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293509) (lf 107756703334422) (lf 3293509) (lf 3293509)))) (node (node (node (lf 42334217805837) (lf 3408255) (lf 1062977062656868378) (lf 42334217805837)) (node (lf 34638307581975) (lf 9372026947921477763116) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027399313) (lf 1157555957258895398) (lf 14027399313) (lf 14027399313)) (node (lf 139654621749430) (lf 909805195020763150) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 47832447000599) (lf 9371873814539030609944) (lf 909818389160345638) (lf 47832447000599)) (node (lf 4228341807) (lf 9298276008120105762874) (lf 4228341807) (lf 4228341807)) (node (lf 16846151899) (lf 1157555961688080488) (lf 16846151899) (lf 16846151899)) (node (lf 9445881518900173848766) (lf 180244) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 270361) (lf 8855419025868775440412) (lf 16778215466) (lf 270361)) (node (lf 118211393167559) (lf 1157532865501102088) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 1062924286098178056) (lf 2105561) (lf 2105561)) (node (lf 3490079) (lf 1126027458379579412) (lf 3490079) (lf 3490079))) (node (node (lf 129754989985965) (lf 9297969753449839362088) (lf 8781713139655863271498) (lf 129754989985965)) (node (lf 114912724082829) (lf 8657256468) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167084) (lf 1125976880844062732) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342667) (lf 1126008766681628694) (lf 3342667) (lf 3342667)))) (node (node (node (lf 43433863553039) (lf 7379454313390888255504) (lf 1071947978161569828) (lf 43433863553039)) (node (lf 8120639529) (lf 8855419035764380090414) (lf 8120639529) (lf 8120639529)) (node (lf 48934106488855) (lf 130850541649962) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615707) (lf 909805195020812302) (lf 8389615707) (lf 8389615707))) (node (node (lf 101165808427144) (lf 8855148809891132719132) (lf 108862791794726) (lf 101165808427144)) (node (lf 17114325151) (lf 8855419052257054507084) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 1157562559160598638) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 129749620129812) (lf 3318163) (lf 3318163))) (node (node (lf 30239724199943) (lf 6862972508620426952734) (lf 1044946171204288562) (lf 30239724199943)) (node (lf 99135754527527676485861384) (lf 88520081440780) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361844068098120) (lf 891787497708077064) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522857) (lf 127550328356886) (lf 3522857) (lf 3522857))) (node (node (lf 91277957943850287122169870) (lf 9371873823335123632168) (lf 130857722298476) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 1318934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 891789696731332620) (lf 132507192090799) (lf 132507192090799)) (node (lf 3318163) (lf 16509747222) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1409359877) (lf 3490145) (lf 3355738138) (lf 1409359877)) (node (lf 131403384938639) (lf 9150666016837537234984) (lf 135255903092846) (lf 131403384938639)) (node (lf 61028197556239) (lf 17247272986) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773485231) (lf 1125976880844259340) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593105864873598982) (lf 7600833256674315042832) (lf 107756703268900) (lf 9961593105864873598982)) (node (lf 12416622761) (lf 9372080992216517935150) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856315822102) (lf 141303753916458) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 69827243499579) (lf 1107963581577904142) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 32437673631771) (lf 6862945485923151052828) (lf 8781695105466144456742) (lf 32437673631771)) (node (lf 499761) (lf 9372062994310682837068) (lf 499761) (lf 499761)) (node (lf 16980353229) (lf 1157562559697469558) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 91262283989012) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 6862999530218191224862) (lf 1126010965704917042) (lf 100617059377319)) (node (lf 128107132035271) (lf 747686058225090572) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 1107960283043086344) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309867) (lf 2818867222) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617434119) (lf 3408241) (lf 127550328487962) (lf 2617434119)) (node (lf 11879702697) (lf 7896017206044386557996) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 10804936740) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991730552880) (lf 78066802130958) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44533509398537) (lf 5829873772398985314328) (lf 909834881834975268) (lf 44533509398537)) (node (lf 94905178124558541550665754) (lf 9298113875234985246772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 1157536168062566468) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019261) (lf 8707773007988211138574) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127663781805736280076) (lf 7527082315773431414812) (lf 130849266090026) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 9372026973210245202010) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 909801896485748744) (lf 17114587355) (lf 17114587355)) (node (lf 3490065) (lf 127550328553492) (lf 3490065) (lf 3490065))) (node (node (lf 97318121824393) (lf 8043681222930297585694) (lf 8707773037675025088580) (lf 97318121824393)) (node (lf 50033081294923) (lf 1125988426924900364) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 130851011411976) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 11140382742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 1062957271447273498) (lf 110512261177481)) (node (lf 33538661720085) (lf 9150485875051465343020) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965257) (lf 137449758998564) (lf 7583965257) (lf 7583965257)) (node (lf 8121147479) (lf 882783596853772302) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 7822194189957278826520) (lf 1126027458379579428) (lf 29139004497941)) (node (lf 8389107741) (lf 8043708259921224646714) (lf 8389107741) (lf 8389107741)) (node (lf 51133398212635) (lf 1157560357452955718) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827243728991) (lf 1745010708) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 86441664369572614550798358) (lf 9297996768450533867548) (lf 1107996566926999594) (lf 86441664369572614550798358)) (node (lf 116561924391109) (lf 1157502079175065608) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 1107960283042856968) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293467) (lf 13288128532) (lf 3293467) (lf 3293467))) (node (node (lf 26941055131685) (lf 6641602578033813061672) (lf 8781560015069509140550) (lf 26941055131685)) (node (lf 51132458688581) (lf 1044913185855119374) (lf 51132458688581) (lf 51132458688581)) (node (lf 130307900154029) (lf 1125976880844013580) (lf 130307900154029) (lf 130307900154029)) (node (lf 3293511) (lf 130849266090006) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112711552868493) (lf 6346364587667236257808) (lf 15838576666) (lf 112711552868493)) (node (lf 104465954168998) (lf 7600959373956556062766) (lf 104465954168998) (lf 104465954168998)) (node (lf 1794263) (lf 3355787297) (lf 1794263) (lf 1794263)) (node (lf 113643749955258445145505848) (lf 747675606824828942) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10256777044238889312262) (lf 6346391615862070296604) (lf 909818389160411174) (lf 10256777044238889312262)) (node (lf 8523341871) (lf 9371864833728054919240) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 1157562558757945448) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 108856348983316) (lf 1056881) (lf 1056881))) (node (node (lf 1319057) (lf 9372080982320913285148) (lf 1062957271447273522) (lf 1319057)) (node (lf 14362984647) (lf 1157552656710696968) (lf 14362984647) (lf 14362984647)) (node (lf 1925349) (lf 747672307753074696) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 1108016358136594452) (lf 3260709) (lf 3260709))) (node (node (lf 1433647) (lf 9297996775047603634216) (lf 9224444004624952574026) (lf 1433647)) (node (lf 130305886871693) (lf 141303216979988) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 1107962482066227212) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 1107996566926999574) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 2483134469) (lf 3309929) (lf 129749620129818) (lf 2483134469)) (node (lf 1071961176731410574) (lf 9372080988917983051816) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100949364644900102929432590) (lf 111061479538714) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788374702) (lf 108861046964236) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 113811198828687) (lf 9150359758868735950864) (lf 344100) (lf 113811198828687)) (node (lf 16711622825) (lf 8043618184630142189620) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 141302814277682) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067163867) (lf 909805195020877838) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1270046982769180699) (lf 6862963500321660567580) (lf 129753513033766) (lf 1270046982769180699)) (node (lf 96718788214909369626001440) (lf 9371927887421373104206) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 639585915353808904) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 1071947978161569812) (lf 3211529) (lf 3211529))) (node (node (lf 12215238823) (lf 7527091324072197799966) (lf 1108013059601662002) (lf 12215238823)) (node (lf 128106595147913) (lf 882794047046451212) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 9224254817156718952456) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506477) (lf 111055640756246) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 135247849406490) (lf 13745036271623)) (node (lf 16174686381) (lf 9297969755648862617644) (lf 16174686381) (lf 16174686381)) (node (lf 8781587041621250719886) (lf 141300532297764) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856721) (lf 78068681179150) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 82209907429036952849072136) (lf 7526974227183351070744) (lf 1107993268392067108) (lf 82209907429036952849072136)) (node (lf 137451705696443) (lf 9372026952319524274228) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901657) (lf 13154656324) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025498287898684) (lf 8707908115977032499214) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 120957017759884) (lf 9297969746852769595420) (lf 909834881834975274) (lf 120957017759884)) (node (lf 9445588753034933305504) (lf 9298276037806919712880) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 9126969352) (lf 14967038111) (lf 14967038111)) (node (lf 3293461) (lf 135247849472020) (lf 3293461) (lf 3293461))) (node (node (lf 128104447402121) (lf 9298077834343338311710) (lf 9224281871739832057924) (lf 128104447402121)) (node (lf 120410416455883) (lf 78073982795790) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 639588114242846732) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 107756703268886) (lf 3473729) (lf 3473729)))) (node (node (node (lf 109962438246537) (lf 3416479) (lf 1044943972181000218) (lf 109962438246537)) (node (lf 1507509) (lf 9371864818334892130348) (lf 1507509) (lf 1507509)) (node (lf 14027448521) (lf 141298384584742) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 1071934784021905422) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836931263069331460) (lf 7600869289869380583448) (lf 1108016358136594468) (lf 10182836931263069331460)) (node (lf 12685058221) (lf 8043744288718243676218) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 1157552661139882058) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186097745982) (lf 3355623444) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 122056529404046) (lf 8855355975473992138780) (lf 15838576682) (lf 122056529404046)) (node (lf 1630279) (lf 74775447896072) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 1062924286098096136) (lf 2105567) (lf 2105567)) (node (lf 3473693) (lf 1071967769371164692) (lf 3473693) (lf 3473693))) (node (node (lf 59926403964941) (lf 8043564134837543878696) (lf 129755660517446) (lf 59926403964941)) (node (lf 59928551710733) (lf 1062938032275816462) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091565) (lf 882782497342144524) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490121) (lf 1062957271447273494) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112161729937549) (lf 6862891436130552741904) (lf 16509747226) (lf 112161729937549)) (node (lf 135252682399910) (lf 8855355985369596788782) (lf 135252682399910) (lf 135252682399910)) (node (lf 51132995510293) (lf 141300398063658) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315055288) (lf 8707610878401625505806) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 31337759301653) (lf 6862900449926877265948) (lf 1107976775717503014) (lf 31337759301653)) (node (lf 12819325087) (lf 8855419050058031251528) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1157560360003092588) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 137447140966420) (lf 2105585) (lf 2105585))) (node (node (lf 29140078338053) (lf 6420241643651337650206) (lf 1126007667169984562) (lf 29140078338053)) (node (lf 57729796874311) (lf 10805641224) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 1126035154961088532) (lf 3211559) (lf 3211559))) (node (node (lf 25841409253391) (lf 8043681228427855724584) (lf 8781713156148537688168) (lf 25841409253391)) (node (lf 130305886822541) (lf 2105364) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 76969169731596) (lf 69826438094895) (lf 69826438094895)) (node (lf 3359063) (lf 1126027458379579414) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 4630814725) (lf 3309933) (lf 137447141048346) (lf 4630814725)) (node (lf 3288719401) (lf 8855220876281263800364) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 1318938) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 9076842996352382992396) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354318991) (lf 8855247882485865283600) (lf 108856349179940) (lf 927837191354318991)) (node (lf 33539064422427) (lf 8855355988668131672116) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804653068487) (lf 141303216980018) (lf 135804653068487) (lf 135804653068487)) (node (lf 138004481663163) (lf 9529868302) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1286173) (lf 8855211860285916020764) (lf 9224443984833743274022) (lf 1286173)) (node (lf 1564833) (lf 9372062995410194464846) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 639585917232857096) (lf 6376054863) (lf 6376054863)) (node (lf 3326221) (lf 107756703268884) (lf 3326221) (lf 3326221))) (node (node (lf 22542605918217) (lf 7600896314765679738910) (lf 1108015258624950322) (lf 22542605918217)) (node (lf 119310502109321) (lf 909815644810723340) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621449384) (lf 111059801817096) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162419) (lf 135247849357334) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 127550328553498) (lf 40134926016521)) (node (lf 3691421747) (lf 8043618180232095678508) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 141303082745892) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 1044913185855012878) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 114908697059469) (lf 6862900447727854010392) (lf 1062960569982205988) (lf 114908697059469)) (node (lf 4094124077) (lf 9150485880549023481910) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 1157562556342026308) (lf 14564384921) (lf 14564384921)) (node (lf 139104127525053) (lf 8781713106670514438158) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 17044242358287) (lf 7379535384781250838556) (lf 1126007667169984554) (lf 17044242358287)) (node (lf 1459208065542299652) (lf 88519813898248) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 778333) (lf 747672307484508168) (lf 778333) (lf 778333)) (node (lf 3293463) (lf 1062957271447273492) (lf 3293463) (lf 3293463))) (node (node (lf 1044936279962468488) (lf 8043735266125826129950) (lf 9076861041537218084932) (lf 1044936279962468488)) (node (lf 1053962173398221003) (lf 88520215838734) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1639378441600868396) (lf 76968230027276) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3178821) (lf 344086) (lf 3178821) (lf 3178821)))) (node (node (node (lf 24740957921293) (lf 3539325) (lf 1126008766681628698) (lf 24740957921293)) (node (lf 30239992635415) (lf 9371873825534146887724) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948557) (lf 1157533967026012198) (lf 16174948557) (lf 16174948557)) (node (lf 136905775308983) (lf 1125977980355690510) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30238650343447) (lf 9297969744653746339864) (lf 1126035154961088548) (lf 30238650343447)) (node (lf 16980091037) (lf 9371927876426256826426) (lf 16980091037) (lf 16980091037)) (node (lf 14832853195) (lf 17248632906) (lf 14832853195) (lf 14832853195)) (node (lf 9445881521099734106334) (lf 127550328324116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1318945) (lf 9371873816738053865500) (lf 1108016358136594474) (lf 1318945)) (node (lf 1468216364308684806) (lf 1157516372826439688) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 2105565) (lf 74770146426888) (lf 2105565) (lf 2105565)) (node (lf 3408159) (lf 1071984262045827092) (lf 3408159) (lf 3408159))) (node (node (lf 130304007577741) (lf 9371729708147047514152) (lf 137452242026566) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 17248141326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 76968632729612) (lf 130307497500845) (lf 130307497500845)) (node (lf 3244363) (lf 1044943972181000214) (lf 3244363) (lf 3244363)))) (node (node (node (lf 17043571204103) (lf 6862900443329807499280) (lf 882796790993436708) (lf 17043571204103)) (node (lf 3825639449) (lf 9150512897748741242926) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 141302814277674) (lf 14832804037) (lf 14832804037)) (node (lf 8523849851) (lf 9224119712466432475150) (lf 8523849851) (lf 8523849851))) (node (node (lf 84628054252200188107210772) (lf 7822131141761518780444) (lf 8781532975879558823974) (lf 84628054252200188107210772)) (node (lf 17114325175) (lf 9372081006510169096264) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 17248927854) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 107756703219732) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 7600833264370896437278) (lf 1071965570347876402) (lf 1368103)) (node (lf 57729796874249) (lf 1125988426656464904) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 9127149576) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 107756703137814) (lf 3326247) (lf 3326247))) (node (node (lf 61026049810447) (lf 9371864816135868874792) (lf 9076870068527682142312) (lf 61026049810447)) (node (lf 8707800064226900869260) (lf 141302814277654) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648386740299874350) (lf 1107962482066276364) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3391835) (lf 1126029657402867734) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 4764803079) (lf 3285391) (lf 3355787290) (lf 4764803079)) (node (lf 3288670225) (lf 7379508371979579588652) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 91270269943844) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856913457) (lf 9224434963340837355532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175854093) (lf 9371864802941729341456) (lf 130849266090020) (lf 26939175854093)) (node (lf 32439015923739) (lf 8855364995867386429492) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401673) (lf 2105394) (lf 5973401673) (lf 5973401673)) (node (lf 1135045110511911098) (lf 107761669537806) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 33537051025421) (lf 7527055294175667142684) (lf 108856349179946) (lf 33537051025421)) (node (lf 1548449) (lf 9372026971011221946454) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 74769206771720) (lf 6375989279) (lf 6375989279)) (node (lf 3375377) (lf 137447141097492) (lf 3375377) (lf 3375377))) (node (node (lf 57728185999397) (lf 8855274911780210950174) (lf 1126030756914511922) (lf 57728185999397)) (node (lf 7969930299079227113608) (lf 1071945231396356108) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 9076842994153359736840) (lf 16040960235) (lf 16040960235)) (node (lf 3309875) (lf 882796790993436694) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 135247849472026) (lf 79791760605864921497911300)) (node (lf 31339638579221) (lf 7527172396562072010796) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465169) (lf 1056804) (lf 5436465169) (lf 5436465169)) (node (lf 1007667) (lf 78067741671438) (lf 1007667) (lf 1007667))) (node (node (lf 7674638256168252850316) (lf 6641584554839210524696) (lf 1126010965704917028) (lf 7674638256168252850316)) (node (lf 4094074909) (lf 8043699252721969889338) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 1157554859894734918) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513899808129212) (lf 9224443971639603740686) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52228882915343) (lf 7896044218846057807900) (lf 1044946171204288554) (lf 52228882915343)) (node (lf 125907840344261) (lf 2105377) (lf 125907840344261) (lf 125907840344261)) (node (lf 761937) (lf 891787497707847688) (lf 761937) (lf 761937)) (node (lf 3490073) (lf 1126007667169984532) (lf 3490073) (lf 3490073))) (node (node (lf 163830319906859) (lf 9298140884738121613342) (lf 9224444001326417690692) (lf 163830319906859)) (node (lf 128657491869899) (lf 1157532865903755278) (lf 128657491869899) (lf 128657491869899)) (node (lf 132507057873101) (lf 909804095509004300) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342661) (lf 108856349179926) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9887797121270329483268) (lf 3441023) (lf 1071984262045827098) (lf 9887797121270329483268)) (node (lf 65424633159703) (lf 9372080991117006307372) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948497) (lf 17248337958) (lf 16174948497) (lf 16174948497)) (node (lf 136356019486902) (lf 1071934784022020110) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 30238650327047) (lf 8855419023669752184856) (lf 1062940778772643878) (lf 30238650327047)) (node (lf 4228341791) (lf 9372062984415078187066) (lf 4228341791) (lf 4228341791)) (node (lf 16846119115) (lf 15570575464) (lf 16846119115) (lf 16846119115)) (node (lf 2105473) (lf 135247849242644) (lf 2105473) (lf 2105473))) (node (node (lf 270353) (lf 9150566931048665137180) (lf 1126035154961088554) (lf 270353)) (node (lf 117661570236615) (lf 891801246032773128) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777825) (lf 1071931485487136776) (lf 1777825) (lf 1777825)) (node (lf 3522847) (lf 1071986461069115412) (lf 3522847) (lf 3522847))) (node (node (lf 129754184654988) (lf 7379517376979811090472) (lf 129755928952906) (lf 129754184654988)) (node (lf 121509793849541) (lf 17247191060) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855504637150434525356) (lf 76969169682444) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3391821) (lf 1044946171204288534) (lf 3391821) (lf 3391821)))) (node (node (node (lf 43433863667727) (lf 6420241635954756255760) (lf 11140382756) (lf 43433863667727)) (node (lf 8120639513) (lf 9371927869829187059758) (lf 8120639513) (lf 8120639513)) (node (lf 65426915254295) (lf 141303216980010) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389615675) (lf 1044913185855193102) (lf 8389615675) (lf 8389615675))) (node (node (lf 118757994471560) (lf 9150296715071022415900) (lf 8781559997477323096102) (lf 118757994471560)) (node (lf 516157) (lf 9298140910026889052236) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 16510099574) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 130849265975316) (lf 3326211) (lf 3326211))) (node (node (lf 10846928735012546469894) (lf 7600842271570151194654) (lf 1062960569982206002) (lf 10846928735012546469894)) (node (lf 114912455614661) (lf 141296639574028) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098088) (lf 909801896485994504) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162411) (lf 129749620047894) (lf 3162411) (lf 3162411))) (node (node (lf 91277957943850287122137102) (lf 8855419032465845207080) (lf 9076870070726705397868) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 1056790) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 909804095509250060) (lf 140203907735759) (lf 140203907735759)) (node (lf 3375457) (lf 16778215446) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p33470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc46544a9b864e0c646008c5f193e099c54d4af38dde1ba4579857518a52bce37786e9167e2bca98fc6ef0dda15ac2ca531d80f64c6e2a380ad0e0e201298cc547262f1cec41f88028e0f1c1c392475590b61d52989c7050fda11ca630c0fb15f604a2580d31506ea2c02629c57b14152cfe2bb89f4960f1bb437586e9166a19345904b038a8e19a441e880296030db465e4a4f8dde1bb42b0855d073e1652160c6e90dd62c2416086ef16062c042d89313149d2c061608cec95cf0e641a44a8b951605ca562c6ef0dda06bc2cb4a9b84ae092a4fbc70b0e51254e630863d18a5227e2b0832d0656011c06142c185821bac37793170bc11c2619b8a8b02e10b0637586ef0b5a1ba43768b0716122c0c36f8557065a0c8402a8ac5005a1c2497b8a9b0582338459f85750aee2b9c4fb8047113e088c22580b10e421c0c42686af09ee04c44a94afb8e96213c39c4ac58dde1bb43748b0716060cac1938709037627dc538c57719c11c2637586ef0bc201542d686e916061b7c2b0854f06560c642b9856b0bb64bcc2d085a3158a254c031889f02be088c2258629105a1c2439380ad00ea083c2188a7100fa2bea562c6e90dd62c2436f85570a9e0c8418c815b09ee0b1c35788550e121d4409382af09c22b140858b008bcb1c1c41445e18bca159c2f0531786560c840ed531596c22d741b58b668f9b20ac3e65311a6220df2989c32b06420772988c33108f11df6385877ca61f1574196832702014c36016930b86560c9c0dd53098f6e1f02983c55d0aae11e2982c223089618a2981c2c10d5d4c0616384f70cd21abc97fc83b25fb213c42652fb8ac20cb4195806701854be6938818295171da43dec7fd0f79092e37483270642092c5458c9f1882090c5f747418e161d0297bc3270642092a63dcc7b173a072c61b52f59996100467e52f38dde1bac2cf85daa5e31bb4374865aa5df03b4423c00300821bc4386c8470e19325631f8c94a5db168467e92eb8c7e325a974c6e90a621592973c58f0ce52466275850f25c10b1616282bb056e2462162c90f058a251a972c6e50942143c2a352e3861e199c41e87aca5a7115496952e1a53e04a2961c54f0dd24b0a96fc3190a9e054a96ec5d30ad14b6e37084e50d0e4b5e2a392d70d994b662a3928b25af21643ff52af8dda4aba96ac2f3257922d603e807b11694b4e19e839ea58b113c29292cb258a15941d78b9189720d3231cc6ef08b618e25c7cb8f17220cba968c33d0a020fd2967c58b0ad14b363778638a59713e427d834c917722ec03c88c88f571eac18752c98c3217ca962c44f258a1592963c3af07f14ad695a830ea58b0e0421652c3885a10cc2d3860e9e27095c78952c189424a7a95fc70b10154af60c38266907b1c1441e529f8a8e1d2c427880082474a7c091478b909e1e2a95dc5a70ad14ae62a3847110021fae42787ea900f1c244038546a56f0b1427985b503aa0f5c3c787e390121f8a95ac7a910b3216c42c473390921cca3a1c8370e8530a66158c29065d4ace151911ca56315b41a552af8b2619ca5c1cb8517060cba623cc4718960cba956c165252a157419752ab8b424a62954c5a1254f15ac2b442cf859e092a07ec16501f905360b0814ca54b0cf41d152a38b4215a2950c40306ad4a7e3a8830f0e121ec2627cc4d189e0cba175c2eb05514a7634f86eb0a0e1b0294dc3c1075548ee1d4923b03814a662b78568a52f05942608102a52b059408142ef82c20bbc0a647198e3221243ea52938ee24a4641b871aa51f1b4c330528d8b4a15a21e9c3a707a51b46370851d0da14a2e37086d0a513213c3a552878dce189c942c30f105220ac3d745b78dc61b9c2db52838a8e1fd442d87fe8fdf216c3f747e790b61f9a940c77f1027211c409527fa4760eaa93ed2410f0149ee3b98735903e1cd293cc6ef0dd61ba458c85eb162549de0f881fb17711f1e3fe87c6a4eb49141d646f58dea000a939c1ef038549c63b0876ca4bb003492e800324df490c3a1478983861c063808788a4db1e1c37ec0030df71bf437d526b875a493e91d81c2a493492464f5237a46e0d5a924d24902ee493a3bbc77706b61c043e4526990921c62933c02b0dde1bb42ca859706d206441ab81810f8e1ff43ba4cb386d20dac1a48cb295731bbc37685790af62ae23ebc8370fad1e0e00b81748def1e0c0b886f70ec91dae380876aa4af1bbc3759256a4cb0f8c1a652638dde1bac195832107c6176c0ee8070a4c3073492fc1750ec21dfa914c003245205d2395c8470e55497608c8112a4b700ac0c1525983e206fa92bc3e10bb5495601181fb0309494e67c8401198d49461b58356a49f1bb437483270632099c32e524da4421a6a925c119001a034a924c63d1a01491e3cb8761908e1d82388c8470e211e7640f879ca48b000c3eb9243906e1bd2920c76f030148fe00b8170a47b48d419b523b8f0e1f6e3fe87daa4730d6c91bd21d0fa948d63e987b7908e1eda919c6ed0dd2125432d523181660252917c02704be060a916c1732457000c914c761108e1bc2913c01303a20f3c912c11900c1488e1e4833aa4430c8418c82a8a43f1e1c0e1521d90921f0a90dc8370f0548662d985b51649485e0f89211030a48563c0876f90921dba909c40106b548460f881c2a41f31dc0f88cdca41b111c11085790c4d) (ReplayFast.packedGroup 6 0x155c19583270642019c06088a50422041409988e312ce1dec04e46098dde1bb42ca409d96fe2d4404e8baa84231bac374832d0a9e0c641088155138915061f1806c84231bac374932f12ce01542b0832b065a019c06088a50dda2cd4125855d0a9e0c9c08288e30a820cc44148af7074215b41088bab17c601e403d8b27150e2c645f3842d0c12498a414c4af0896088c0af8575006a02c41be87290f6a1f422a0c6e90dd60cb4193855d020a238c2b08557073e11e457b8b1d006a03245a840678dd61ba43768b3504960cb42ab8321005a019c2ba857715ee283c5988049008e238c452827f095e112c2a0932b0262084637586e9064e0c84108477b818e1c9e1298ab08a83015412586e90dd61bb459a80670aea2bdc2bb8a0f0092238c5f786eb0dd20cb42ab8327064204cc108c25312ce031c55840678dd61ba43768b351536282c54d8b3115ae0e642a086e90dd6019c452815f005a08444048727015e02c452f8829105621043768b350dbe1dec507804911c612bc3344a5f80aa092c37586e90dbe15842ab86270c522c9c2d68abb19491dee0c880550dde1bb437586e90ac2155c19583210b2e15ac1fe81e51612016c52f42118dd21bac03388a515362b5c1cc8541166200b43768b3504961b7c3bd882d0c4e179c1088177035e283c13e81a280cf2a6c56b8399005a1bac37486ed166a0cb42b0832b017e011c0228055141e238c13e84af00ce4c1c58e8b1f14be018c4b38b33057e4bdc5584b1f8dd21bac584824b0dde07142d985e119d9019e37586e90dda2cd425780550aba155c033806514be259c1618b1f166703242788c608a8300b437586e90dda2cd4125832d0ac215742ab832b0a8214fc2258443114a2c2405f8047008a019c0328055141e238c52f896704fa0b0c63080c9163d2b5e54d8b3104961bac37486df065a15842ae854f06562f341ce8cbd164e2b5c313844b087a110c4528b19161202fc1f1842c95af00b437586e9105220ac56b930f11c52b5e39e8841167a32f437586e90dda2cd436f855d0a9e09fc257866701f2190c2418ad69663092c37586e90442088c507804711492c9e37586e90ac2153c2f3840908662c62108c5610a9e0cac18c82109537338437786ed0b3a06bc54d4b1f88f22c72108c43304221bac3748b1904962a1c2f686eb0dd22c643778a870c2601f45e94b1b905a2c1e404872695b7088c22580ac95af126459049038dd61ba4193831912050f4e27383d295770f441fe8b08941709f413f8a0f0092238a481c26912062aea4b1c1cd1869240e37586e9160e240c590475190121d424a4c38500a1240e06e8c028e971d2c4b18949021a240a3a5c74b134a042456b49e9867a0ff24b2c96513d20a8c1528c6a93d3322414f8ca29387043460e475f8dd61ba42ab854f09c2168434d470b8e161d7a4b2cc09183a0a8460548e1a50a18a2451c24b0dda1ba456f857713d11d2e085810713811ce615281c08e0b1bbc374860c8e070e14026424b8642092c2ab832d0dd21bbc381813312c91c0e12586e90dde1584196832b0e06030c4518705058201645d247058ac2092c39c855707f216b437486ed0dde2cc4195831906420c9c38192ad11c209fc257832d0186228c3758b330dbe2dc498080330e951c0e37486ef005a1c1458d930f11c21bac59984f7058e1c0c3768b31095e09fc42680c7141521360ad8ada8e071bbc374855d0a9e0cb4193831902a2270c0848b270e062132382c7390dd61ba43778b33058e13dc3768b310dbe15742ab854f065a0c9c18c84a7163e05444e18109164e138433a86ab10a21c143f684730192213258fc6e90dda1bbc59886eb16660b1c27b855d065a0c9c4268afb894e056c13f80c915b703ec57d8124955f0c8418c82aa8e731bbc37586e90a9e0cb418c815113861ce45938109155e30742d48698955f1bac37486ef16660c8418c86750d024cb2426c10111c11ce64268c1a8e071ba437783190a9e1c0c19681510e72270a52ec2c709ee1aac97f8664909b1ba437783190a9e0cb40a889c3020e2b6c19084df05591ce606c8461163d1c0e37586e90dde2ccc27b87390e061b7c426930b04961bbc374832b064e0c8418c81e514ba2abc9938b83039a2e2a993caaf0dd21bbc12583210656079452e81cf03a23092557c6e90dde1ce4381884d0dd62ccc27b86df155d4c2e2d68aafa606282a39cc6e90dde1ce4505d2f7155d1d2e505857326151ce619683270dd21bbc3768b310e721d2c99388e08e9709e40ad84af018e03da125c6eb0dd21bbc59986ed1662015498788e102ba12bc13f92f7155e092c997933484971bac37486ef16661bb459892f7155e4cc44e1930f11c209fc25780550dbe0c9c18c80d7049609a4321866510761c0c3a59337265e259299bc15d09ee031c6004c6182ba318239dc83f0e754cd64b284f7018e300457d80f6a6671eb418753318a9e0cb418c8150a65f155c196832102614cb61568adaa5871bbc37485612586184a995c15d01f602c4994c73b107e1c8a3d0c85b0f414c9e2ae8100a53f4a7c093473f90121cfa992c21b0c51483e990932306d6483c62c532398ae31cc0f88cc0a64331bc65681f118a94c5637786e9040e183a5b1c37108022d8a629ccbd199e100466e4c01858e04a259fc2790cd12c065809315194a)) (q (ReplayFast.packedGroup 6 0x20dc389480b90922032387c8490e1d190641a8640900b20c43204803906619022a3c80b0a8d200640285468fff200c2a347b19002151a3d7c7ff0a8d0c3e3d8830e8de31ebc18740038de2000a37fc6ff00051bce3798002828f05640a3414982b20522057c15f015d052e0ac814a82ab14bc0aa4a5f8dd6297a538c16714e104160b2810495b7057c56d477b89d61dea5f3c6e726092f8e25c92d2859f11549684287850e0b3a5e2c5ed24f1030e0b380c28183059c060413182c604c205fc167017d04be0b1812e825b058c096415182c2054231bc6ef0c6d18d637786348c671bbc31946318dde18c25d5c6e7241903fe0b280fe820305940804b7f8b46495a360c6eb0d8119ce37686728dbb1ba436e46718dda19c2337c6ed0cdd053e0b0814e82a705840a946db8dd21b6a36cc6e90db11b5e37486d68d7f1bac35f46bd8dd61af235dc6eb0d751ae637586b89563059c558496782ca259a3d6c1a3061e1eb43bcc83f0ef11ece1878547257e1eca3d4c7a9061d2dc618787b50f652d462138366886b02cc037442f800205c2109c4350a9a10ba106c20d062a084a59fc63d1915293e5628a4e8f27216c3c94b3d8c7a33e259acd05166318fc64f4aed8dda1ba41258b170aea2bb24e9c9d308022f1237cc6f900052cbe00b833895971bac374869a942f285c5668aca9593092c37786eb15912b2e37586e915952b26564867b16252cb634c8c648eef1bb4374865d0cb6095423d87768e3b1ff438e4b2589060d6a575cc7318ee0dac63749b5936a01e44504ab98dd61ba49264a0187c60eea4f6c6ef13da28042bd857715d1280637786ed162215e457549ff8dd61ba426f8698939b1bbc37689cd14ee15dc53a49fd84962c5c2bb89fc93df2ae467349d18dda27424f6c6ef0dda27b24eac6ed13dd274e5958b25198127464e889d513a615d44e449ef93fe28042ba89ee9657101c2048cb8964b100c6694b238dde0b042f58ae2940b1bb4374824b165615dc5024b198aae153c2704b098dde1bac1258b250cf62b4257ac6ef0dd22c2240ec83710392bce26783ac93ff1bbc3768aef164615ec4ff4af193f2332a4e8c6ef0dda274255cc63f191d2ade0c286fb80061bec3ba4ab5801e05c23bbc02b0eed29ae58b8a770bd62c42506c6ef0dda1bac57849d78dda1ba41258af3141a15e457a49d58aee15e453549cf8dd61ba44eb89d50cf2273a4e8ca8113a215ec53449e380220cda4f0c35b0f87000c3e188490de5277e37786ed13be2ae455a8577156d277e37786ed13c2278c2ba89de961f1bac3748a7b14f227ee33d867924d527e631f8c8a93db27e44fd857513d9283637686e915e62832586c6c50bed299e37786ed14ee29d42ba8a669037212440d47778eee0612578cb2f141215ec5784aff8c7618fc6504acd8d0e1a04033467f8d0a19fc0334acb942e2c3c33d8b0c94e733a42008cbe942f1bac3748ac7159a19e456549c38cee2b524bfca170bd22852196c32b00ea0c6410783a50aae153c19082af09c225fc1968a61158e07dc58c432d874a155c2a784e1065a01d496f84071632267403f8a6292ff0e942ab854f09c20cb403a92df0dd61ba457f81f7080e25fc53d8a7914e619ec4e14b278cf228ea526c1cf14992c861b58336963f2ea41e78cf2963b49fc0e045ef801a017a2f6c5ef0bda092a58ccc15099e33f257fcc15054a33f244ec3a106912246448889d00fe21e24d9c07b00fa26024bfc6ef0dd226d44d985eb12fd2bf657f8afd0b62292a584ca6715da17ac5744af7826e008438dc0870006490c38d4ae782b6032413d80fa95af17cc1d48abb8fb62082558c45f046a030254dc45509f61592313c6e70c4d05560b2815494e3117405f4a5f8a061af2099c1630265283e11681e094170b1c35649c58ada2b9a4b3c2830209240e2b7834891c715bc1a648a5896614ac227856490530ccc22083d68ef7056c15c810b02491ca625180d901ed1c9e0af805909ea04a2392c15b0586015c0944609800649bc087421184fe12bc2a3931701ed041625b810080cf1bac374832d0aae0c84033813112cd019e03386eb0dd215742ab8327064211e458e8bef019a1c9a081ccdd03e23162033cbef00ce1bac374832d0aba0c9c0818399020a238c1088b1d01924cbc4b3421188c64bc4481410380ce15b4304406780ce01d437586e90dda2cd412585610aba0c9c190810304222c742538ce10aea15dc57b8a0f0742011c024802d16622294471815f089602bc13f872510561cf407d80cb0e4d0846670810300ce01d437586e90dda2cd412585610aba15d42bb8af7141e0e8419e8047005a2cc458488a50886057c05787290f6a202c231846516422cb427392e48207092c37586e90dda2cd40818af70aea3382081c3850dd61ba43768b3504960cac19381bb14e2283a04ec1db07ea1782033c067013a08441c783830dd61ba4196855d0aae0c9c1908253020a11e455888e302062fba108c09d00ce1bac37486ed166a092c2ae855706560c9c190825319c22ac42bb8a0f03760e140248bef08f2238c081c0cb1639027604e824b0dd61ba457b84470dda2cd42558067069e15d41bd87cf1012210c36f83270642094c59f8ab0813b1bac3748af7065a15842ae832b064e00b406088a5006a040c47140678dd61ba419685610aba) (ReplayFast.packedGroup 6 0x30e45d081cb002e0dac38449d18b460f9c1dd487d8dde1ba457a85ed14d217a453647778b461bbc375832b064215ac4e885dc8c8f153c2b089c908660ffc3c485a30dde1bac374832b064221f43bb819113c6076c2f083af0d322bc44f7832b064e0c8418c89eb13e22e3c00b864693e3003c3238cb093d70cac193832106322e0c61480110c8d278e1f389f28c8f0dac37686e9066e1ee490e880b06aa160c23d865b0c8e34024e8c5db07ce076a4e5c01f27111e262b78b7e8eef21f44e483ff03161e244f18a0d13a231dc65e81030eee272a4e8c55d0ac20e7437789d113ae483c2f589f093c715742b0839d195a330466e8c5d00560dac1ab89eb0f820f9c3db89e317411e260c5855d0ac20e7443e854f139210cc1ff878907ce27d45d08cad1982337462e8011005629fe1b5833726120d5a4fac54f0ac22724219855d073a1e2443e818b07fe28345778c77197a040c3bb478993921bbc375832b064217844fa81da8eef31dc1ff85a30dd61ba41d786990eee339c67186c5161a2a1c53f88230d021e22577c55d0ac20e744e489d1241e2c8c990932302f607c41f3835717161f04008933e941b062c2ae8561073a21f42d186ef0dd61ba462a8c5918ae27444eb836b164617ac1d78aef141a19e4596487d8a9e15844e484330b461bbc375855d06560c841e085e10bb615bc0ed839d10fa27cc4facb5703162d9c02789f496cf308461a8c39184a07c44e84b578166062c4fa8b551842066c61a49f593ea2d9c0cc8b5693eb065c0d08c5893931bbc374859f0c1d21f62ae8561073a1bbc37583c10bc216b4374832b06420e9421081db13e621f40598b01139227d44f885eb19ed21f602a855d0ac20e7403a887d009e2c024f9c32b064e06ec059932f00d921f637786eb13e227cc43e844309e62b6c1ea87df0e414e562cf860ca727168c1dd5391858e13dc42a86aea71f182c36e538d82be20043ff87070e7602bc18480faa71713e427049af845618d24a8c9af020e25425dfc049051a4a525decbbd177e15929c4c7c306ad4e1e1b485989a7f00740138d3ea50b079c942538588020ea29c1c53108552fde1b4836497eb2fdc5fa832ea7034bf43d5537fa4da07029bec06126f71c4c37a52bf80364afa9bcc46b08d14dde010935aa6eb1be43a28110a6e7054404c5371a4da06fa9b7c45725994db61e783c91bf537ae1e783c91bd54dae25e8100a6d308bc31a5283a506134a137c02504dd4d9e0138182a6cb11441b152b5a56a1b3a996d32d0fb94d8e1d485b30be54d860df8d698e02208a6a4cd49053e35a29afc39925614d76005801b0de94d6e37a933d0fae2fba9acc79d0df135666ac800b000e3bda6accd59002a347a9abd22b02e14d56179820ea6a71a8434c82cd0d814d46272833aa69f00240c38ca0a69b0a143374b33882a0e1c1b1426f88062cca135c26f062609aa599cb3306ad4d2e00a8ef4a693131c3d9422580da089416981dca68f0434043534588d64b96972833a97df0da45f7534389b213742b2534180263c2a99fc7b7066d4cf69728336a677006c00386f8a67318642c04203840606a40c54e478032391a99ac71d0f0d48f61b3836507fe0da491e83a8a65b1c040df532784fe1eca992c37f06c54c5e0cb92aca61f07dc0df530b8012495a983c3c10b714c163ae830ea60713141d65301907a217a97fc1ef0046061297bc4b50cdd4bc62b68568a5cf48d41d452e58f6e000a970c1cd02e94b7e0f781bea5b730543675239804a100c91c83a881cf03b4003801b01ce1cd437c52d580321bf2969c83b25fa1aaa968c3ed06994afe00386fca57b073495e423388a208ca5f7cbef06c508ce11992cca57b0684956c00902e14a1612a818ea4ff11ec93cc3ff06cd49be0c8818aa4c7131434f525780361bf2926c2070315490e12a8ca1831e06340f38191194148361ff836299431bdc0df4c8f8ed21e1c0b88c6b837e18860c881e70315072631081c90b7130564038862980707fc3cac7950de130060e783cf0b752fbe1ff83a896670ea4592c36915f70f041a44ae78de648741ac4a5d879e0ea2505c62513a71794400491982b64b82091c15b024522ee0ad8918916b0b8496d485b8dc62972108c15d0421213e371930090930a0496a483f8bce274a41bc029164920d62548b32906713c457d4831916a22ea415c4a915cd1ca60ae8728905313b4414481f8dc6282a40ac6e52605202637393248ffb056c60047f98dda4b9a3dac281257919a637286688ccf1b94333412782b6049a092c15b024904a60ad81288d9b1b8436646cf8dc21b3a365c6e10d9502a60af80a88157057c05546658dca1992354c6e30d5102c60af80b0815b057c05646238dce188a314c6e70c5103ee0ae80fa81ef057407b40f582ba03d207cc15d01f11aae37186aa8d5f1b8c35746ad8dc61ab2312c6e70c491e963da87a48f231ed43c847538f6a1d4a3e7c8090ff11e9e40487ce8ebb20243ae46ff8f4e1bfa398c7a70e611c5e3d387168e8f1ff43a347378ffa1cda397c7fd0e5d1c563fe87148fd320ac3f447e190561f823cac82b0f291e36415878c8fe320fc3f847ed907e1fb23e5c83f0f95200e42788028fef213c3fb47df909e1f7a3d1c84f0f45201642d88048feb216c3fa4745903e1d12396c81f0e59203641b88148e27))) (q (q (ReplayFast.packedGroup 6 0x27c491989f50ebe2b2c65188a30ae6232402485610a9e0cac193842d040e06ca451cacb11922c64451475f93e2232402486ed0dd20cac19083190b3e168432e820b030e0aac682875f114527f692783aa93eb1bbc374939493e3340431e8c9e93cf167c2b449cfa65a0ea2451c9cf1145082602486ef0dd20cac18c820b0412167c213860c9147228c5668a04939f1bbc37686eb139e2b3433c8ad915ba15dc4f349cf8dd62c244e78577140619ec4f249cf8dda1bac594867b15a527361958319031a082a04ec8c90139272602481e70dde1bac0df81c3038a2b3494d85e0936b33741b58cc092ff04dc04349579872310c5868c4a91932cc44644953a466340246ec269031923262d189ff1a0922860cc936690fb07ec0118180809321f402492332492254a43ec6e90dd621f42d0869b06420bac0c7487d90fa341244fc1c50bc1224e97e87b090fb2bfc91980488f131e2437786ed0dd229aa41fcc85193e0a7c60d4777990a07dc5eb432d8662005c6ac4049809215ac2b4832d13924bb2323c6fb03050cb6024856b0dde1bb42ca83690c8e15844e4854f08561bac1958321107e0cb404e839903b6178436f83c110fa10043bb487d98e630bc0e58b948eef32141d487d5243a0d5c00f8b4703962d52196c83f0dda1bbc024856b0b2e191c2b089c90a9e10ac196887d2462224c93b877718e62f0c59589e3161e3412449c0490ad61bbc3768597065a21f42b089c90a9e191c2159231107e0cac19383210632315c6278401176a07dc58789e318c921f6195832703610cb641f86ef009215ac2b089c90a9e191c21586eb149e0fbc2ed834d0b4221f41968c731786332c59581f7161d0cb62b0854f085610042a7832106324e2c1578a1719120cb45ed487d8a9e0c649b9483f8c8e335a3bbc6ed0dde165c195832702ee499c0d89231107d1b7e37786e912fd0126323804919ad17b62f28860809301243bb89c9192e4aac31f8cfc80931ddc32385611392153c215855d13e221f41d08049080e314c2f684010f122f0c9188095113e1b7c97a8c730dde0c8418c8b19139e0aac64585770542299236fcc730ade278a024c7770ade1bbc375832b064201242d0861f8bb61774081c3ef03b5012630f85610aba27242a78647085627c443e83a10dda1ba40248c7719121b7c08189fc8dbf322443e86e90a9e0c6402381030dbe01d40a989b48dbf02545dc410386420c642f589f48093187c0f885611392153c323842b178a15744f8887d07421ddc37686e90092062c0818c650cee27f2024c1f703d607d42b089c90a9e191c2158bc5005a0cc42d686e9008e012444986770496228436f844b00aa0fbc05782c10e4213cc3ef83d68dbf1bb437486df0aae0c841258b17114223740af844b015e09fc583830f058e04cc4ab489383ee00b4374832b064228645ed85eb24622ea40ed8c4b0396295a30fc7770ac215744e4854f0c8e10ac4f8887d074216b437786ed0dd61ba436f8a7b14ea29e453b8a67139a187c0238049112623240af827f14d229b45578a6105760b845b888570d5129b63758a790dd229ec19083190cf60abc5304a698ade278c6424a678ac227242a7864708561ddc2b78a6c93e31ddc2b786470ac227242a7842b06d227c42008a6914ce29b663b8b0f13c6339a534c9f108021ddc19885611392153c323842b14d231dc081818b14de4aac5364a6f8b5a1bb437484470bd6202458b882d09561e9c986837c94db339c190831913e929a62b089c90a9e191c2158bc513e210041b4877706e22bb42f592ab0cee2866377832b064232245bc81f717b648c45d481db1896072c52949f186d21ddc2b785611392153c323842b197a27c45338aed0bd64a8c1908319199627d61558ac893e331cc37786eb0bda1e242ba824b1506278c33b8cca93c71bbc37585a10bb617741e081c514da06fa3c4c5ed0dde1bb43748a810bd22a123bbc5611392153c323842b0aba0e743bb887d0f12333c65c836b194d1e263bb878913e21004670855d0ac20e744e4854f0c8e10ac3bb887d1602299c4f18a6893e315742b0839d1392153c323842b0eee21f45808cbd194a286453383cb080e27c49188bc28f1315742b0839d1392153c323842b0eee21f45758b010dd61ba43c48a0d0b4227d49188a6914da070c149869a94db1bac37487870fb60eac262869894d315742b0839d1392153c323842b0eee21f4575855703ee28645de836b179927d63bb85611392153c323842b13e928366658cb706d6339a3c4c55d0ac20e744e4854f0c8e10ac3bb887d15d62c0437785570f12283450c8b0f080e2f0c91883f5058217a45374a198aba15841ce89c90a9e191c215877710fa2bac58081f713c62f0a506c55d0ac20e744e4854f0c8e10ac3bb887d15d62c04200836b161e07dc5e689e3a46202723c4c55d0ac20e746528ca90802299c57686771789019e33e868300cd1dde4e48cf6813b1bbc37585610aae0cac190809c8c8f272437786eb06560c843c487770c8e27440ed85e1078227d466e8c3913c606640c8818b18b927d6190832b03b615742b0839d0dde1ba443e8aeb13e227cc0e5897f93d625fc50c49f386560c9c1908319186a30a41b58c2e93e30cac193832106322e6c5ca836b171d27ae2f686ef0dd2294c2f58a5693c731fc6568cc119ba) (ReplayFast.packedGroup 6 0x15842ae85570a9e331413683a10412019c2158cf70c32100457c867715ad08262b985610aba09b41d08cd7190a331446f86ef0dd6153c1e083cf174a15fc2158cf70c32100458985b504124d84964457f809215842a7832b064215fc21680b303ba01ba2bfc6ef0dd218342d28b3484db09b466b88df013a15fc57d80668aff331437785610a9e10ac67b861908022ba2033cc85198a1bb437485610a9e019c1ff842d07521f5490e835506ae11ec015865b18be2bfc2bf931480cf1bbc37486130c1a079c2d28d050cfe019c4fe457f8b4a3412136c09d11be15842ab804907e6335c2ae85610ae60e74024832b064232c41e4826d03ba28fa136c6ef0dd62b8c2d88ae484130124195832103ba27aa04ec209013a092e2d28ab8813b027412583690dda1ba42b0854f06560c64215826d0f12082c2bf865d030e27b432784011989193e04e854f0afe1ba4376865b06560c641258561085609b43c4820b0cba0da40c389ed19722d8c4b380508aff027412585610a9e10ac1368cd70afe494c2008b3e8aff012437786ed16221864676426d8ac202742a7842b06d215cc0248557198226d46698cad192e0dc45b6834907820fe459e86ed0dd20cac18c865b0cba11ec91c8bd3246202cc1058187009d08261048d04813b08246828c8512a6335c46f8369139a09b40c883690496237c90685690b4a33dc30c857f101e1f6c04e83a884db48cc193831913ae193c4ef818b04d927360f383630ad20ffc2d289cd037e073462049cd8f02206c9648cf691bf012467648c98c8a1b3241fc04906560c9c190831919e6311c0e68c888eef190c366424b849613142ba82090eed1ed663d87b5184a073c5c247b5839a07445c5477786420cac02481dd0dde1bac374832706320aa434e8cf3188e32244b281cd14711a5e154869c8cef079c3bb923107f1177640382e710c61b32125c5750496082402485610aae153c32286770bba341c66c8c87198e0dc45ba8569196616941e083f919f210ac9298ad703ce07dc9188bd88bbb082468286e90dda196c32e89670ac219dc2a785730aea15ec2b485a508561ba4376865b0cba092c32285dd095608241b486ef06321a5c4ea88df16161ed413f851d14fa1994173883910b21b3234bc36900921bbc195832108c21a5c1a58aeb03ba27cc0e6883f147119de2ba92330496191468045dd80921bb43748cef0cba196c919847b009233441b485610aae32fc1b888c916d20f041fc923917a202cc4b3804c8413082412586770bb927260a3870b0a8d177610486eb0dde19d4557867f15b108262ee820891930da4024836b069232aa2eec5750cea1bb4374867f0cee2abc56f420999ae15d41b4820900923252104c6ed0dd6012437485610aae027458283f30696019c57f8b290207118432d409d87820f241a48cb08093232466b809d0092040c10484270bba2ee41ff81e7139231bc612801718122bdc5f949c98412255e2cf92988bbb027402481030412167c1ff81e70dd61ba459885dd1a091d7e92783a88c3f06640c045dd8d321a6c262829324d5082604e8049064e187c1958209037627349198327063209a2104c09d009208241b481030ac223242a78431011a157419381010099040e104836906c5027630f82090092153c1958319020615bc580809d0bba27d410780b302a2024a2eec61f04120da446480490ac2153c1958327085a02343af81b3009d040e02481e7020631cc2ee89e3199517764fc810382061d7c4fa85dd080215a42d092eb25e9177602481e70dde1bac4e489570bba176c0e283c1139d255e4e4810300921d7c30f820906d2079c2d08957038a171c0df89030f0e28343ed83ad098a27c65578a1692af16844e481030ebe01240f386ef0dd617841e089cf07521f543ee881b0e02070c1498a0313e2072c4ab4a038b42187c10488c907de283458c8a1693e3187c104836917362ea43428aec92af16844fa861f04120da402481e70dda1ba461a8957140a27b24e4c1030ebe27d430f820906d201240f386ef0dda1bac195832115d631dc48183ef07822bb463f8ad703b615d42ee8b150b4219dc644475f919215842a7842b085a167c98a41038c3e082402481e70dde1bac19583210632082c2cf89f525e617741ff83c1038a273c0818aea8c3f08241b4931e84131bbc375832b064208242b7861f0dda1ba437782090ade1d7c2cb804906560c642cf820b030e197457f85a11a091d7e3af8ce0914732f4195832706420c641ab802917e908263af8ce10092079c37786ed0dd60cac18c856b0b2e06441048a4f0416167c4fa92f30bba0ffc1e081c511461c246109267185d228e5278ca524ce3152104c8a307821bb4377856b0b2e012410481870b2a0e3c37586e9139231bc6158b5d001232840e285dd0b42197457f8cb693931bb4377856b0b2e012410481870b2a0e3c0c888c90dd61ba44f881c50bba168432e8a03002e0cdc3dd921b0fae341466b89c91909280e195832706420c64623863b188527c602481e713e21c245aa800b037e0cdc3db877e8e13005c38449f196b63094005870891471bb4377856b0b2e012410481870dd617840e28c851962310400b8ca08ebf1d7c4519221159618fc68248a3a4421d7c4f880490dda1ba419583191596328c4518a03041628160c3865c9407)) (q (ReplayFast.packedGroup 6 0x15242aa843094db081404882f5031d29ae20e83ba94d3293c9b2863694cf169c21083ba8c63114431847898f122082532c283031929861d1836494b7296c5308407081245c2530d181080645da52dce951d1a10047474a178452023405f42fb85f6285a52bc61504564b3252ac36306ce28162918a0494a718642dc4a4f88b618da525c4bf0ce52926103818e947f45cc1b69164947b140415943fb889a10c21fbc3fb0aaa0fda51ac5310db528661b68336942f14c49c74a0f81da0102506c1af0315281625987b49407101c1d649ff850a19ca4fec3df07020aca4fcc2f50a5e054a4f8c5330a6a18524f7c1191699084e4f684510c6e10ac10982350a6602424f6c4510c0608ac31b49eb88b618c24f1c52f029d277e29582b293b71b4c32d42338c1e1854119818a93af0f241d4464784ae191a4eac0b3086a01b44e6c2d3026126d62d483bc935b0a14954867292e7195c9a64965851e4aba4a9c4f725fa4a243c586ad024e0a940e9427984f219924a8c52d05ee196436c494f87c24e4a4a6c4c305224a52497c2350185244626181008bfb17042fe8634920b130c33948df917e276c06489049163137c1de48ab87de0d22308c62b0c212296038806d045a0302451c62b0bbd203e01092690e66021c93f80e8835b06b4131818c809301249a147b580922a6a2b2c04911490cbe02492c4856701242b242b180920cba128c2b106220aca127c2510636093a377d10f07ce37b2024c049166a16a44ff46eb804a0d5a374c3c10dbf0ffc1dd469793ea26fa2b0caa711ae032449745578212251a2a7c01706572a2c19c432787c6271218cc52105d24b5a125c73501c5019e013935a8093019c66b85610a9e0c9c18c932f0092203c919826904961a5c924846706ce0ffc2188c5f031e079c046806d00d60f040e289cf19090c8647c80d711610abe47680d9115509b64a689ab020e2afa024d32f26620abc99793310d2e0cac190804903c215842ab83f911be335c4e6832706321194154834d049a278c1368c070f6a2f7c605824314411a5e37586e906420c6434b426d8dde1bac16086df04da2b0236fc6ef0dd625442d889ad020e253a160ca351222041c4ba42af85822ea40248cd7163e155c2a784e1183a15841fc88df06560c8418c81e119120abc36f81cf113a043451a489d91ce25e40858972907f02cc026480f858234123e2c5af0b622882382c1270ddb2b6c383874e8dbf1bbc37586df1496296c2d78a588dbf071437786eb243227b2309c27f095e199c313855d8bca2102160c06724662bfa0d8c2a50385019e924806719ae0cac1938321063206c42ae86ed0dde27340338597032215842a782c1085a10ac195832706420c6456293150b4a184c6658b79188e007c4eb46138ac2153c160842b085a4c542d28aaf16320c84195804903ba157437586e912ca28dc5938a3c8abb0b042ae85610a9e10ac21693150b4a2cc441f455d80ce335c195832706420c640d84067858227340338c59139a019c2b0854f085610b498a85a513dd0b064e6806719ae1f1462c8c77101e184c16089530e0a33744da855d03ce06fc4e78781078248741a48369114515764e680490ac2157419080950dbe283c05992fb113926d666e804919b631dc1958319179a083c0fb89f88e0b16943824953939a019c6738b1913e10b0602489cd00ce336c63b8cd70dde15842ae855706560c841f9839d19520f241608a49139e2be457081e103ce17ac4da8b0124624b0a309c9cd00ce32f466b86ef0dd2314c2018613040e2f32407c9cd00ce254a3e2ccd706560c9c19083190f8a06c6627804918b6273437786ed0b2a0da42cb819106560c9c61081b1039a0e644ef8c548f8b273437786ed0b2e1ba456287c50c261c142d281e7040e061c32e8c8513aa20fc31d880e93ab0c84195804903ba335c4ea89eb1696100c5b049d580921bbc37586e9139e294c52b8a550b5e27524f5ccd712c630bc2018bb292c7002465047c586420cac02481dd139a2b1437786ed0b2e335c64287c514e627ac4b18401039a2d849a786de93d71f140248cd714e6273437786ed158a32142cb819119822db461c801f039a275e00493568f8b273437786ed158a321466b8321065601240ee859703221bac3e28b6d19d230e40e6800914a629540b885af13ad1f1666b89cd0dde1bb42ca8369158a321402487c5186e2da465f800913951f164e68a4f06622b1437686ef0b2e06444f587c50eca27f45b08c2f039a4ab24fec9cd158a1bbc376859506d2165c0c883570002007c5aa81cd02e127ae190832b0092077437586e924361f5c1d483ad079e0f1426289fd05262b3434e883f13d606fa4fec1c3038208545e281cd256d27ee1b4835693f31bbc3758a79139e16bc53a480f8092203a4facad5020e25824f9c4cf054a49aa4f6c6ef0dd62bf24f1c32b064e0c8418c89e3079e2e3c1e489e3809232ac1e58b9c93bf0f2438449d787521f6c3b449d593f633ca4e6cb310ace1bac374832106323414154869a934b005c19b4967907a1ffa4b1cc33080230ba4a9cc770092258c66d480f99de073462147898e3a021a33fc4670cb519de09b864f83864cd4043458b9336263406e88b68aff19e44d2426d8b6616c456142098096162c026409d83ba01aa033ccd711be02742b980490dde) (ReplayFast.packedGroup 6 0x18044d389b10e961a84224851d0d7e1b3c5ad8c149387098408381570f420ae45b88857063e156436082610572041c053816116b61aac4df49618ac60ca42c892cc92bf00d4224893f81f61fce08c80b08f43058437386e513762d544de46a98b5215a2130c163063e156413086c112c10a1e019821f159603ea13cc02d074109860b0816311f60b7c0b38873117a158c35182bb04c2257c13f84af04f21a7414385730d52087410c8223122a248c4ae860126d11aa6257827f0dc6055c3d042878d4609fc25782790d3a1b8c0b1816710e615440ab856306520c5c966895d0446112c5b88845050e199c94386430bce1b72143c8570d461a7405386a902c60ca42b192cd12ba15d44a58857108a058405385af04da1aac257855f0aa2058c2b18559062e13bc53b89590c860cf436e83f3073a106c57642798dc6058c0b3887302c223ec053855102ae158c194831719e209e436c874b0a420a1c2b992cd12ba088c30c92b4850f058c371816710e6055c143895d04461e865b888450cd10a1e0b0816311f614842b183290c6a179c367885f107a19a213cc6e302c6059c43980a702c2055c2b1864304f215cc3338839108a21645b8821d0432088c48a892312ba4da430085e70d961d2a13cc643014e33c4371816302ce21cc0ab856306524b34672895d044615dc2d88b71121224544228279050e24aa130c6a3117a157c19282610d3a19cc053816302ce21cc3538b77006a00cc4a5859312111a9e0b381650992164c02544c982ce0594026429980a600cc5bb42618d46154418b82610dba1b642d2869e84c30aec371816102c623ec16f816710e622f405381570ac60ca43218655126a035c1388c050da618d44ae8bf104460a7c3d487a104c1029e2a88163062e19d44e186d90532195432980a70d4e22f43f9810712b6132449a47f382c226444dc80dd17f91a9e0b0899d159e2acc264c0e117f9029e33a8551062e1b6432186db0ab20c7c35f816102ae059426484cd0d4a21042ab86e3014e0424456858b1336128c243c7ff0fe2121a053c6e302c2059c0ab816311de21bc498893f01ae09c417184a3090e2fe43f987ef0d4e1d043d487af014e03e2352c16102c62da214cc9c30ab20c7c33a86bf02c2058c14c86a516d30434085868112011a9633a8551062e1b6432186db02ce058c5b186a5115a0424437844b087e250c2ff893a8d4b2104257827f0ab20c7c33a86bf0aae1b8c26684c902ae1a925b3c16702c221dc111899e96c705840b189a1021225122abc16102c6155a456c16702c221dc225843f133e17fc4cb484182c2058c0b288ad021222da352c8071086199214cc6750aa20c5c4e186d90c86156418f86bf02ce05840ab85630652059435292cd16c20a644ce889915aa236c5698ad10dc60b1c13f84af044621044fb874116e204f409c8b5d95b6046407b429982ce05840ab8299053a22f408389bd137e21ec5ae89ba96c3059c0ab816302ca25044b0895f10e622cc4ae8299053a2d76371827f095e088c5abcb711083211433246a58cea154418b89c30db2190c36d8559063e1afc0b081630ae62d5c1518299053a1a94420891b92be041c4de4841917a190c0b3815702c61b9413f84af0cce20e442088450f4217945b88b5d12ce2d84083851f0a3604ec439895512b6098410c860b0cb2246a5b0c5e702ce058443d8a7d043226ec300898096bb179c0b3816116ba041c43d8a7d087e26ec2ff89b096bb179c0b3816310e629f421f895d0bfe2552352c559063e19d435f816102c62d6c4b086a519d52d6e08384f7137d22f60b0816302ca22f408388b292cf1b9413f84af12ce199a5abc5e702ce05840ab816302ca267444c8ad51282236c56986e309ee09fc25786671082210c2f28a7d15a217fc563851f087e201a5aac56306522d362c792cc938705840b189c30e952d2e05787070de1270e2ac831f0cea1afc59f8b3d13852d1e06b8271260a052a59fc16102c61a1c33d8696967b05840b186790aaf155c4d14b35962200ac3e48356966306bc0c680510b360a0c4884b2d8b52137c45884690a0229cc1594b2b802a033419d4b298c7a434a04ec329063e058c0b3809c964f13fc0984b2389fe273258fc1cb02e129865878a609633003c00b83d6962f14bc0a84b15893e145c2a3428b851619ca589c3e107792c4601586fe961f0d9422783669617497c0e04b09896e12f42344b05800204dc0714b018b421a8257fc3bd089a0efa57ec155096e0c4c08044fb89f60fe257dc4510c6d2be61c283649433002c50c4af587c60ee2578c5a926a52bbe23a92b095db169c1df4aeb8396492c0ba872d0ecd2ba64a7852507792b960e88ab495c71b4c3064ae18ac6156497885690ad60ff256fc16702c2024a4fdc7c713f52b760b3816500952b660b38161083a024a566d27102e122fe12188be95971cec9994ac98a420ba40a44ac58e1a000a124c325063e0922561c2dd061d2b063db87610672032c0b94ab9818e08ea195c0c9018e0caa557c6930db52a6e1ba836b16bd2a2e0d58a6500a5285e2298a16950f0e3c1b141e39c5204dc77141df83be0c740f14a85804a2a0e20189e0950310249284a7d8446112c3134a7b84fe12bc07c9329015d29e61408227030e06e253bc27f0cc929d629a815294e712e4258836494df)))) (q (q (q (ReplayFast.packedGroup 6 0x26f42a38807105a09fc0b38877064a0ca44cf8b670ef2189c2bb896b159724fc4fac02d037524fe3a089f7127d26f6130816102c6025c053831f0ab20ca428785111336265c353899f137a18143fe86bf19e2155c2d8c5b103ba22724e1c16106ba106c4c9857519991ff618f85590ff926f62a8831f0ab20c5c4a3c6dd0db6251c4d1c5510ac6125421549478b521ff6360869e8ef315cc04b816104c2210414c8b63095e09fc0b188ef09d6029c53b8557058e2dfa353c563065217fc31a429982fe058404b826102c61a9c3bc82990a1e144c4cd8b4b0e9505fe0b08097063e1564371817e8ef3058404b816304c221042af83250952128c25689991336264c5a5874b0ffa19cc3038b6702c2267c353816710ee0ca418b85730b2625ac019827b01621c8c5838779105a068c31381770bce17ac105897c8ffb05840b3887702c623bc2b1855900aa01644f489948c0f158c19486068d4f05840b388770ac60ca42258449133e264c303c58d25990a66130816102c6025c47784eb02ce21dc42081570ac60ca440387b10a8e215494489f70e820a644cf92cd16aa16344b58993043e09ec4af429984c205840b1809711de13ac0b388771082029c18f85630ab2088c3608557103e16bc2d88995113a0a644cc8249130e09dc99b895f00aa27a44c9429982c2058c477831f065203245c787fc82ff1b044d14097863e1564360817f02ce058c130810910de0a644a1844b02c2025c3a586e10a2a210405381570aae1a742748cf119f61864672860716c609fc2578b028c0f059c0b1886f0d4e2ddc01a8033126e164c483417f82ce058c130810910de0a644a1844b0446058404b874b0dc205fc28a8841014e157c1928157063e15642f386cf10c2218c2f286270ae60c6435f855709d2201c257867316c50c662d286a0853305840b180970e9605fc0b38261021221bc28a8841014e158c19481650c6a4b342f3857314ee1b3c34e885f107a0c645b18b550b1a0a64483431984fe12bc334409782ce058c130810910de05842b183290632250c31a89c30bfe247404b807917a90c66130810902c60c7c2ac860716c60c641308841095e09fc0b38163021221bc22582230dce05fc28a8157063e156419487b30d820774162460782c604244208acf1262035c5fe431989d21b044a3417f82ce058c130810910de2104053816106060ba409e813905ca0b8c3a5891d1262270c567894316c6112c53d802f006600c437e89070eea29dc0c3817f1596318c30386d315d909860b0816304c226745ae8ad106320ba4172874b1386298a18cc16304c225040b0899d0ac60ca45ae8ad10c6a29dc4fa82c709ee179c0b288db06322b4c257827f137a059c44c80a702ae2e143a585210d9e218c432880716e210fc10c8ac70c06298a5c2c563065218d40b3889902c226740ab89c30bfe298c56382190a3e10fc3d94b7fa5a619a25aec16504c2236c18c8ad3137a058c4a08167113205844ce8157063e15642a18b7e8283050422582230f660c3c08e8121160e1cfc56d813701ed050611181408a87088c257827f058e150c0a0c141027e04ec1878b070e7e2d722a1c2c709ee112c11184af04fe1ecc2a3813d027227dc56d811904210c664de826102ca236c0b1894102ce22640b0899d014e157c1928157063e15642a1827b04e227945598b55159e2b443a5844b0d8219bc4b289f50c862af427b84ad063126f61308161133a058c18f85590dc62dfa2a1c26117162e142a1816511b6058c4a08167113205844ce80a70abe0c940ab831f0ab20ca418787ab160e17f497e8abd137a279401986c10ce627d42c684f7103e2b4422585b1016228dc5c7c05503c926f61308b8b170a150c4de4b8b82c226740b182e905c61d2c5678ab2970b058c130894102c2267418f8559058e2dfe36089f4937b059446d81631282059c44c855f02ae0c3c2fe8965157917f639f8b07095a257a2a1c1671132087c11189e516aa2b42130c0a702ce05840ab8163117a098408382b910f617f429c8543094612b425789b9134e26f459d8b4b0e962dd45bc8b71043e088c4b6896113752de62af816104f625944b64b758abe0c944328b6d8d9a190c3374b4b8abe0c94329866e967705840b182db05c226443d0cacf0e9517f60b08261020e059c43d82b9117a029c1928163063e17f44b68033043e09ec3d0874b167626ec2258b4b2656031c129898a969705840b1831f0652015402b81e511391fce13d821f00660c3c1438b070fe52cee0b3816110f6055c2b183290c6a17fc4e189b1012e260421f89b305ba2cec5a547a1917a09ec0b38161020e21ec10f80330572055c2b183290dc20b841438b71061e04644328b07016214ec22586cf1376179c31a45fd82c20984083816710f622f4053815702c60c7c2ac87a10bfa0c04138827f132226f45aa89bb08962b3c3a58b690c86195c4dc85190d9a218c40386c116b52da62af934c959f157c32a934c8bfb09840838161014e058c2fe82dd05b60b844c089910e96061c53b89bf1596181c5678aed8aa20c5c34f86d8959f0584321865510b626f2565c329062e082a53bc31f0ab21b024e1c5630652180431a45fd84c2041c3d0816702c221ec053815702c60c7c2b185590652270c10e8219044622744c089bb0bfa18d44b085e70c06) (ReplayFast.packedGroup 6 0x47e37887b30e0e0484056411b82ca236c14587fd095e1b94124811b02ce22640b0899d182e025c0ab831f0ab2047c56885430446112c0a08ad5027a04e417282e30d7a29ec53187790b4200b4019803513ca2af49678a78823f05844ce8c17012e15440b1856306520c5c08f82e905ca1d2c53186010c6e093695486da823f059446d828b0ffa12bc37282490236059c44c80970b5a055c0b1856306520afc2b98637023e2dc41268857146e015c5d180730b9a1a5c27b86ae823f059446d828b0ffa12bc372811b02ce22640b0899d182e025c2d6815702c6087410c8a3714c6047c2e886010d2e2afc3a584f70d5e11142908892857f1b942d6884f0cd22b5442285cf16e2087451b428b8492046c0b3889902ca236c60b80970b5a157c192815717162d04339857311c22b443fc858d13ca014c0198b6e8493059446d827f0ffa09c43bc827b13ca0c2404b855f064a0c7c2ac87f9135a2b4435e82490d2d093608f869709ee059c44c8161133a025c2d685510ac6092456885d1157e111402c824d0e0e1f8405683d500ea01e403d83a514c62b1c3018430849b059c44c8097023e1a5c1248ad10ba22afc02c816511b60c9418f874f266e0934547424989ee1b8c08d81671132059446d8161133a305c04b85ad0abe0c940ab81630a86112c3fe8673171615cc5f3882d105e17945838b71128e09c44f2877912ca2b3c55e874b095a1484400411f8236059c44c816511b6025c2e785d915a22afc02c84f5023e1d3c0948249018e2a3a08fc1671132112c11180970b5a15442b187070fc2179456d83d50c4a01d420383a50bce10c4563411b982e025c18283070586047c15f811b058e28dc5478ad50b9e2b444c681671132112c0b288db012e16b42af80b126562c1c257882d0ffa18a42b9828a931b28dc04b85c502ce22640b288db064a0ca40168033006a279455e8961a59e06ea470c223089623824aec44b13a62f9a3efc44500b21ec43ef83d4913705840b1895d020e26ea362c16102c6305c2a883170db21d2c2af83250ce222f404b816702ca18ac2c7858d00a6258436280330072226a4b0c16102c62424083896c928f00cc13d80b1023e2dc2362cb7716e61b145b547fd982e1ff45694697982e05840b1869692630b84366491b820e24aa3fec16102c6246a3bccc1702c2058c559898d021224c235fc0970b421a7c355c5a125b91a9e95386728d03167c953464584461892303c5bd0ad116c6111844b141515fe25793268763168c1f383bc86331fd42694299806a28ca143c16702c601aa130c27b050d05fe13f84af25c5029e05386810cf62702053c57f1339025e60b855f064a059c0b0815702c60c7c2ac8165014e098404b810d0216229c435817f11fa1b9c111844b05320ec42f385b10e960c6417086bf0d9e2404430885909d217943d78627095e15cc33988fe87630a640b18261012e04340b38161021621ac0bf88fd0896088c3738165114e029c18f85630ab21b0448084e9057616c43a5869d05c233c467d85af0bd2186447988f519ca181c25484ad095e23dc47888ff067a16241f983b10ad1181e0b0816502c6229c2af81570f5e1ecc42c827104fe1b3447688ff0c864d322d8c16304c2025c08681610216156418f86c112020aec274829902ce21ac0bf88fd08961b9c053815706520d543d892fd0b621ab21aac16302c2059445384a3095e23e45a588fe8533098404b810d02c605840858551063e156418b850f0a26144447c874b11ea251c0b18261012e042c0868161063e156414c82bb0d82240214cc09704c20434085816102c6144c3a5851111ea182c47482dd0c0a179c0b288a70a1e23e45a588ff04fe14e40b3886b02fe23f422582230dce029c2af81570ac64a1c18785730aea2c1c39f88f106ba0e843fe802d12a2332405880fb031e0d540068c6316221f220bfc261012e042c086816102c6158c194863502fe144c288874b0bfe23d20bfc261012e0434085829902fe05840b18a7712020aec27486e3014e055c40388550d550a660b0816502c6229c25684af11e2181c47f417f812e0584130810d0216058c2b183290c6a29dc48082bb0dc6179c0b3886b02ca229c05381570a7610fc22488f511e21a9c30186070e9623a447f82e1043209fc95a409784c2029c0b3816102ae058c18f85630ab20ca4420809711de21dc0bf829916c609fc322853b089610fc4cf89970c6a1a9c30186c10bce1d2c4be855705ce086416392b48c8b0984420829916c612bc13f817f02c2058c04b88ef09d6059c43b80a702ae158c19487790e96144c403854710c627dc3a086450c6a179c367830312be24fc4c9803312c225aa322c26110820a645b184af02ae05840b1809711de13ac0bf87790e96144c40388551086218c13f80a7063e156432289bd0bce0c6436786bf05fe1aac2ab46458c8a199a4dec161012e0984420816311de0a645b184af02fe13ac0ab87790e96144c4cf8807014e0c7c2ac86c10aae1a749c8861919f51de6130884105322d8c257827f02fe05840b1809711de13ac2a88157062e26f440388430ef21b7432186648ef305fc130884105322d8c257816102c6025c47784eb02ae26f4403884304fe158c1948779259a15cc334477982c2025c2f3817f04c2210414c8b63095e058c47784eb02ae)) (q (ReplayFast.packedGroup 6 0x15cc60b80970b5a059c0b0815702c60594086886b114e23f447886e70446112c5f384ad006a20b42f28b070f4e02bc058837b06fa009400886ff0f7e04fc40084e726a104fe0178c1702c2058c289850f0e962d2c47c412182c2058c5b1810d11fd047e2af83250cdd029e2af832502c6029c3fc8944814f00bc60b855f064a05840b1810d0ff223fa017c097014e00bc60b81631282059c4398223113608740908914806304dc09f931901f100be0b180a7005e00c403a816111f6059c4398079124601ec4aa811f02770ca418b860b041d00c6017831f0ab200c433a86bc806305940b180a7116600bc0b38873006200cc4848035129600b404b83250652035c2d0896081af0c7c2ac86bc8063157c1928031053a058c0b380a710e605040b088fb02ca22cc192831714f6035c13489348063058c0b380a710e60504057871f10b22c1c4a0816111f60b7c0b288b3182e190c01887fd14f6035c06c813b126a256c36686590e9500c60178163014e25040b088fb05be025c0ab803102960c3c15b8915049317142ea85688297058c0538941182e025c3738b431136168408dc5c90ad100c60b28163014e22cc1388935159e047a017c14102c6029c4a08c1702c223ec16f816710e61a5c08d853709e613bc13689590492052c3a5869d051600bc057871f057221643bb402f82ca058c459816710e600d4018802f12964cf419e8cb48573058c05389410d2e0aec371816111f60b7c0b288b30abe0c940ab8b07061e09fc14ec66f0ff90a2e0a5869d02c2058c60b8249014e23ec09b8c048297058c0b08c170d2e046c279826d014e23ec0b388730aa20c5c1458955029601e4491860b0d7e1b6a0a5c0a702c60a2c4aa8697023613bc4ac8161182e13cc136853712820aec371814111f60b7c0b288b302ce21cc0ab8b47126a2b3c3fe827f0de20c3c383875d015e052c016803501b2252c4ad835d17c50a2e0b180a70d2e046c277895902c2305c279826d0a6e250415d86e3028223ec16f81651166059c439815700f62d1c49a8acf0ffa09fc37887070fd202bc056802d006a01544a582cf17c60e941a7840c8493058c0538941182e0a94641411b82c6029c4a0869705761b8c0a0816111f60b7c0b288b302ce21cc60b8157049219ec3a5811b12aa01ec28f8b470afe24d456787fc823719d42a8831702c2058c60b8697014e250433d874b0db2190c36d80970abe0c9408d86050d4e2d82124c163014e250415d86e302c223ec16f81651166305c04b85ad0abe0c940ab86ad1096215c42c8b7104e209fc49a87fd159e1d2c2908b6c8283058c053894102c223ec16f81651166059c4398c17012e16b42af81570a8a14fc222844b087e09b444d89550ba2173434b82c502361ab442b8b7104f609c413f8909126a1ff42c789fe8237305c2a8816102c60c5c33a867b01531d2c2ff86da814f305c04b85ad02ce058408d88bd020e21ec0a08249014e0c0414e82dd16761ff4257828b0d2e2d6c40f885110a6215c39d8707057203ec49f80f90232031421f8af701510ae660b811b020e05840b3887b117a050412480a70602025c2d6829d05162d6c34b881f10aa17f44d388530bca0b744c082db132200b4019896d14f215cc2c88be711350a2e60b811b117a041c0a08249014e2cec3fe84af02c2058c170874b05ba260416d89910536059c43d82b9012e16b42a881570ac60a2c44d844b057e22742ec89ab00b213d4182882d160e1f8c40380ad07aa101403a83a51362182c218430582ce058443d844b06520c5c31486450aee179c4b682e3830e082a15fc44b00ae074c3c7878b160e209c0588629005a00cc2b98a7912d90a2e0b0816710f6058c2e685cf135601cc02c8b888493059c0b08c170236041c43d809702c61b9c371889b137e17342e789ab00e6016459c41d58c021a7c36d414182ce058460b811b020e21ec111889b012e058c10e889d0243172c2e08568814f058460b811b020e0ae445e815702c60c7c2ac80a70a72128c25784ad13721ff44d38b4b16f21d2c5b88b750cea1af459f40a782c2305c08d8107117a025c2d68163014e09c413f89910ffa2b3c3a5811f0d2e2d6c34e8b3f103e21544258859024214644dc865716d104860b38161182e046c083887b02ae201c22586cd1136190c362411f812e0c7c2ac811d96021af2053c16702c2305c08d810710f60ae445e80970b5a157c0ab81630ac61bc45b887ab061e1e343f085e510ae4a2439f85fd134e04843f9811f014e1ecc5ad84f5023a13c413680fb136e1734016833d11360e8c2b988e0814f305c08d810702c225b44d3816710f60ae404b85ad0ac60ca429b81410c4a226c2c8863703aa1a5c35680a70bfe18044d989b083ab059c0b08c170236041c43d82b9117a025c2d681630b9e173444e89ab00ae075439283d716320caa0a0c53700ea058460b811b020e059c43d80970b5a15440b18563062e179c20589b1086210cc1d285a306ba26e428c874b0db61a7c35589ab00b20f5208fc15702360ae43d5812116e2215c37885e50e0e059c0b08c17020e21ec04b85ad0aa2058c18b811f015a14dc02b8059113a09b42ec85d10d2e226c35686450cea029c2f386da8243059c0b08c170236041c43d82b9012e16b40b18445089609b444d85cd0ba21a5c44e805712a5) (ReplayFast.packedGroup 6 0x2a417085130d0e01dc0b0816502c6229c25786e502ae1ebc42c88c88153058c0b3816110d6111422588f30b9a23f2018c16702c600bc60b80f5021221bc4208097006213a427384e50aae24e449e85c3015200cc08e89068153025c60b802f006213a42ab80f50212058c27389390b860c7c2ac86bd09ca24f40b3886f0152250c03b85ad024201d403c807b123a24ec09d86a0823b058c49c816710de00d408e92cf126d04860b3816310de112c111855f0ab202bc583882d17ce15d423c833d126d04760b3816310de157c2b1802d006a4a9449b403182ce058c0178c1701ea042443780a91286112c111851500ee210413f84af0dca025c2d6832502ae0ca409e895d0a8e241c2b989f713ea00c405740a982ce058c0178c1701ea0424437851500ee210413f84af0dca025c2d6855102c2055c18b813f0152241c08e85471002201c4fb87e110aa0504487821d027224e42e681210aae0b1433a86790f661d2c17286db0c0224720a0c13f02c616b4192831f0b9e155c40a81408273059c0b1886f0abe158c10e805b01620f5c0168035066224dc2c883a2824304fc2d681630ba2173416286ad0aad04760178c1701ea04240b180a9120e059c4378077108209fc372809702c2111421f8449127224ec49b85d10b22243c090821d0e960ba40a5811c8153025c60b802f021204fc0b3816310de145403b884104fe12bc372855102c2055c18b813d088a10fc49c893b0b9a155c09c86750cf202a209cc10902c6059c43781571082145409f813d088a24e42e685570ba20b14019821f0b5a0474356813910a21cec07c413f82c613a427385570b9a24e209ec033043e00c42a389f7015d04760b3816310de16b40ab853f088a24e42e885cd058a155c5b888570d5903d603b8c17005e210413f80970abe059c0b081630ab221dc47780f512d600cc09e874b023a052c222844b132a267c2e885cd113a1a741618057174e20d41f78479133104f60b080f512d6059c43b8077005e305c04b8551062e04f4222844b115a26544cf86db0b7e173434f413d908205840b388770066087c0b188ef09d609fc25786e50b5a055c18f8559127e215c4178547099a144440f89970aae1af408f899f2552048208fc57717cd03d60b0816710ee305c04b81630ac60ca407a8b67043a086444e897d0ba22654222811d023e180431b40f5805e05840b188ef09d6059c43b8077182e210413f84af0dca025c2d6815701ea1d2c289813d132604fc0a5811d088a112c21f8995133e265c2e885cd13da22742ab897d05861ab41739380823b305c017816102c61d2c0a5851311de13ac03b8841095e1b9404b85ad02ae0c7c2ac880710aa207c08e855682970c7c2ac86750d7a2cf209fc16102ce21dc0ab85730b2204fa09ec035089224fc2a340f5805e05840b188ef09d6059c43b8077182e210413f84af0dca025c2d6815701ea04f42b9811f027f25744cf411f8aa20c5c08f413d82c2058c477816710ee157c0ab8563065204f44cf86370242179c4568601132e1ebc2a3897d0fce27dc3a0893f00fa103c4af802d069e0e844c9413d864a055c194844b1596151a07ac161182e00bc4208077012e16b42a883170a76132c288850f132e266c07a8121133e04f436e86db1346168434f86ab136904f60b0816311de059c43b827f095e157c2b185e713861914416882f0bfa24fc13c89928243158c19485ff0c6d03d60b0853b0b5a154418b857301ea18a44cf811f8c56093207ac161099a058c47784eb0b5a0c7c2ac882725fa207c2ab80a7a5521af203bc02f182e025c2d6855f064a059c0b0815702c6059403b810909d6042c43b88b7134203d44b286730ff2264c2b980a7133e2d9c25686e717ce20b42fe880704e2144c3d0877881eb00bc60b807702120584085896b182e00bc03b810b02ca058408488b702ce21dc019821f1342025c2d6855f064a058c33980a701ea02c402a805700b222744ca85c715c103d60b0816710ee0c942af8673014e15cc0b288b70066087c2ac8723160e1cec3e5882d105618a44cc899f0b1a264c2569310814f112c224899f0b1a264a03bc02f182e025c2d6855f064a059c0b181210ce601dc053884110de03d408f844b0892250c2c68936823f059c0b1886f120e00cc10f811f015d03d60b3816310de241c019821f04f6058447783250abe19cc2b985ad02ae0c7c09b813d027e250c3738be711c220b4417873f0efa03d40d282470283094c492413f82ce05942c6805316a5047e0b3816310de241c019821f02c223bc28a83250abe19cc2b981570ab205943918b0713ee1f2c4168629128616340298937166e12b41be85470662139423c893c814f0c942af802f0ce615cc08f8643182e059c0b0816302ca043443588a7027e239401980a711fa16340298b6e814f05840b28163182e00bc08688a702ce21ac019821f04f6025c2d681570dce112c5f38825105a20bc42c8b070efa02bc05881a50346003c01186f90dea1cb438980a706aa1d2c3438930814f003c39f827b100e03ec27384e5249605a40304077982e00bc09083250abe19cc2b980970b5a029c4b2814102ce05840ab8163108221bc4778943126e1454373822308962f9c2568035105a2c1c3d38807015e02c41be84e709ca01dc00892e482830c942af802f0ce6))) (q (q (ReplayFast.packedGroup 6 0x1a6037806d05a601a2104c8150ace02cc3c887230412059440f83bf083e2c241e9481f875e1e3a322ca0107c60ef42928644902b3a5c31e863f1d8214dc761464589ae119432282b30ffb0e5c1a3479181660ef43c889d48ff3472c2b591ce8fe71bc42a4854d0a9627543ef833f073a15ac1f947df81661f7a3f4c36d06ad1f8e0ee86ae8857152c21547df907e04e609c804e844b02cc11284348f5715242aa842a8f431afc02540f58be603d430f479189fe01b23c7c0b30de214a4049478d803648ac95e478b84520ac239fc0270e7d1df600480131a451de62b386d314ae09e23bbc02900260dc40d08a0e8e7f07c49b84725838a026c037472387c60f9c2b8471f838a10d2378c0b32462024c17cc2f902a11b1675c81cd1d0901a609880690d89019609880650d8b13fc1de46bf81fa0404260804e8d5f01ac0378509026115161f882b282972a1c0d7818b031a052c2a246ad87924d6a355c22f046a01ba353c36b0cad1a960e692288d370734650469780521bf234ac0291ca116ee0ba85bb07d720343b240bd87d602f4037467b898a119c93c83ac8cf315ac2b384e907ce27441d884d708221064159846706ca0e34452813105ae0b4c18e865d94d2178232bc02915cd0f761b6933c83530c5419181a911b90f4e1ee83d28c8f06bc0c6464587ba0eec229806d139a01ba308c467091a0ef41f286108c4b189432288eb0216262a322c10d123518964928a8f0212261a308c3bf15fe277a301c1d905db0bac15482ed031d17f62a4854b08f117662aa855b08f1175636986988ba3159c30685c90d31173e3df83388b972a344c380d911951716294814e8b6301b4169806e8a8b0d742a285b08b8308a406045bf9c7a090c74b45b186ba167422886030c6915fe245838b06c915de16480728aaf07140374545845616722a1c5670d820bac34d453f89fa1ae229dc11700e114e60ec81d7056114de1ea840a89ef1b4c32e44f3835e0142274c41b099b0efc52a83ba881b07c430f440b8ace0e8426f83bf15fe14c4219440589f214041de43d7871e0d921eac6d307410f4e1f282b2874728141df43a189be08741d883e515e10d561e083bc8657045c0e28070860b0f041b4933c8607057c3ef430182ba15fa17fc6e712b905fe0ae817e84c3057c13042e7801a2baa172c0270c8d0b8e28988b4859f05744b342c588762c52161c01715810afe1bf89fc84231b94108411f8446047a15dc00f163d0ae61f08ae8853b0094540428b88720f4a018c4af006106de2d18b12836b06dc19181b484f31694571426d872a2bba129c59f0c21093614181008493073c0df421d8b5222c20eac02b0301025e178809683a70bd458b41a585fa29d20d1c4bf12c9055e1488904829712d44b9414188be24ba09fc56f115504f61488910827713045df4139851a0402090c36b1349047e22580ad1636191208ec48306b103d640e877081af12ac2ba8666815313f435e40a78436189a04bc6950a4e1b6a03bc0a70d8100c613f8666805f15440b08163062e025c2d68c17005e00c4085810d01ea1d2c08e80a90a6e14ec28888f500ee240415d86ad10a6179406b86db0b421a7a06bc16302ce058443585e70bfe191447e407782c2058c60b802f006204340858097023a02a4265853b0a6e01dc0b288a704fe059c43586e50b5a055c06b85a10d5615a447985d5113a01cc02d83d50fca2e2414d8120823b0c7c2ac86750d7a1a92054c16102c6305c07a874b00ee00bc018810b02ca043445384af02ce21ac37280970b5a15440ab8317023a0bfc16e88e9027e02a448086ad10aa201c222844b11e623f42df81d48153025c03b86e5182e00bc018810b021a05840b28163114e12bc08e82ff05b623b416e88e9027e04ec3c8829b0606059c43585ad02ae0ca418b80a91002179409e88f3028222742e788fd0b62047c09c414180b6074a09ec0a90b5a05840b185cd027a23f209fc16102c60c7c2ac84e909ce240447986ab0d7904f60b1816702c221ac1948317023e189409cc8e50bce0b8a08ec16102c6305c07a874b00ee00bc018810b02ca043445384af02ce21ac37280970b5a154418b811d105e04e444e82b7043a04ec29f84e909ce240447985cd11fa18942f386ab0db504ee42b85ad02c2055c0b185470d5a02a4480413982c6059c0b0886b02ae04e42a38445089623cc2e888fc827305840b18138823b01dc60b802f0062042c0b0816502c60434453827f02ce21ac372809702ae048444e811d027313a427389010bb223ca08ecc1702c605840178031021a055c03b86e50216059c4358165114e09fc090889d012e0474124890082430adc10e8b70823b01dc60b802f0062042c0b0816502c60434453827f095e059c43586e5012e16b40ab82bb0d5a2dc442a8223043a201c47e889d088a174447940f580ee305c0178031021605840b28163021a229c13f84af02ce21ac37280970b5a055c343851305c203d448084e905761ab442a8857100e2dc4222844b043a23cc47e85d1113903d601882e1005e144c3438077182e042c0b0816502c60434453827f02ce21ac37280970b5a157c0ab856301ea139c27288f311ee17342ec88fd113a088c15b88e116e215cc2ba886511e21b3c366833d0bd219241ce88f506ba23e207ac097182e00bc018810b021a) (ReplayFast.packedGroup 6 0x24ee8ed856b23bd01a603486c5802e00547794069891a0f248168f1b126201a437f933d0fba0db41d483ff211e01a400187110dfa1da42d68065069e090c0ba92270d8a35dc3f98df492731fcc71e4937a46e0ea23f5c7eb17da2fa43d84935866215c2498c0250dfe100c497c7dd075124963ee93849247005c0088de2891b01948a2434380ca4162034c0291f6d019603490a100ca01a424686450685247642a8de08c8b37940068f00891b01a436f43438c8a01a4032848d1bca0d0c459d0c90ade42b21a1c6fd0f0e073c0e0863d0c7e0a7c1a190088c8b01a403286450c230044308464580d2191436fc0291f29191603486df0c8a1cc62b590c28c8b0194034848d1bca000c38890131e02191486446e9839e0182246c069211d0f4e0e781c080d30f4c7e483d300d201946e98f811dba003c0e5829f04862c2a1e9c3d3005201a403286e91c0a003c24686fd0ed21e1c15d8191033245ac2b790ed0e624652374c3d3005201a42b38017123a072c1ee86ff11661ba4464d1950ad64632459c0170dea1c4c37e87690dfe1efc45983d1119124761e980651c092326595806087bb003c0e5922887a700a403480651192246c1e989110d2d0f4e3b483dd0b5a0f4a464c0690052247400b8697002e072c464491d802e00a40348065123a1b7e1b586de923b1a5c3b483d30ad6385248dc00f0396237634b88c9a4521e1c11cc239038101a67db8069225112368b5856d23190cee299815080d323240078029067615bc03488dd229d0d0e2b7856720de305c838821d09be0f7c1ec8343077e11a4578848d25d10cee19d91329223004c6e148f190de06643b6c76d0ec223ba46ec1d1245122c670a856d1c150cee014833b1162005c2b388da916301944588e048677005c34b88c90c7e005c01485670ed20cec46dc6ff0dd10cee00b86f3000648743db833b1eda090c0ba81d123f615ac90248aba0c215ac833433b8ace087426f83c1077e0cec1ff846b11560d6a464c0651be922ce00b80030f6e1bd438983d103a24cf450c805f156a0da446d8d209163005c8c6856b207a3cb48ca811907a207449be4855801e003477b483f83322b3430f47318316079c12446d590aa1982322c119039e0f440304611802a36da29bc697053e22ca205c4c507790f7670d856f1c150f561218dc287a7370c4398e1a87430da4464406984863c6a032c567074215b42b783e3013a01a403a864500c90e861ee916b0a6e0f741a78567195e3cec0038d8b0c7a18fc8e091c30c220f541d0821d09be102c36a846907a61c8e25c84bd107d14de39885730a6e01a61a7872300d11cc6398853707ba0d3c1048f3b215a224c48a88dc8e630f74899453787ba14dc85643dd8e6223fc4588731069e0824034884b07820f746c248b18e6223fc39888f1004a1bf43c38769116215ac8ca90a1039a4b7c0b881bf0c4243b2478c73122511e3e3c783be8dbf159c37f86de86ab159c08a810f098a0d545954731869e23c4034820907820f9c19689150e620f746b04731922a1cc44888243267a48a41b681cd1b41245600f80291a8924461ee8d2e8e633c6c7db8d7704861cc2478c0250ace23e429b908f187a404c7ca829f026e1bd43a1863d022a434c2628611077a11a41e093448a6f01d41a788f10c7a18fc4888915053e22643c39273223614dc88c48f1804a01d41a7863d0c7e244437e87690f0e245414f81c303ce07dc0c5819111de23c47b24915a0e214dc8374911a2b614dc8ae490987fe2bda483d09500263c82458c8b12319241620481fb15ed1cc6014836d01da28643dc87bf0e1e1cc43b5803d019e05d404d8117038a01aa480c63f20e123fe00b934a91fb005c00a8ef091f3005c00a8f0091ef090c0ba9247047523c67b583d51ed919de014840903ee19da477c013048605ca476c24311c923ae842863f21251e36004878c9097007c42548e9803e4cf2472c29f11c3073458548ad843a137c45648dd839a090c91448db8322232604d804e917b07343b48787116b31ac91f48b38f0e0702458c36b004a159c42086dfa67a1f241e086df06ad22b61e083bf25ca0ffc23589e1115711ec23446e986d61f243df83570dd20482452c78725bd226e06580e489ff073496f43e587ca0ef427f807081a7042c0694899804a1bf2449d1b50ad646c243dd137209a0a7c8b748738026090c970486f84ae2282140c18f0502062a42bc2310f81215636185f690a33cec2b68f58908b02cc0254841804a1bfa40ac29f03811f060c5818f050206ea392c63d0c7e435a0cdd09b033641d2034c8150ace0eec1ff83bd04122104422885110aa1194034809b011a1c941b48371068e46c2392c009003e0d5c3e0870d0ec200fc01e8725032206840c58f0d01da3e8a42ac56d22d60874429c63f23852146850821d109f18fc86a484b805234ea420c56707760ffc4208017108a007c1b683570f821c343b08725003e159c1dd83ff06da0d5c3e0870d00d2026c046803f007a06440c58f1101da3e9a422cd85043a18fc6d648419ac20db42b383bb07fe007c1ab87c10e1a002c034809b007a3c040768f948e4b065c98b8725007d1fa600f87e8905f012c1b481910e1115e62dc8579247d0fae1f585b880cb0eec03484530182229418e8064904f095411d481f8c7e3ad23c8c63f1cc9)) (q (ReplayFast.packedGroup 6 0x108c20a86b1056517d636185f4860713d41814959839a22d24aac021201a409431681cd2036229637e88a4929701948bc49458ace1de2175c56717d60bac71e45798f6e269440987610af124f60e68914927302cc0364543804e150a48ac02103ee4dc23c4c789259123e60a583d68c73159c19885ad0c72428464d91292336073439f90ed0c5a0bac74b48dd80424cf242bc427040e493446e8857012923762138207249a0254023836291371d1408a489383ce203a40ec3ff010d201614f9210891f123c401c38d06c91de656c82ea8d572d441038a49084e074c04c46a184ae4952331c2a3227919160e688148c73106c27483bb0ab2158c04ec09d07f918b60e685f1802e008400186f50ec2486c45a457d8afa17c433186c30cb513de01086fe891b197c1e6c2f714690e8e1c582ef891e0d92175ca6b083a0d8c1d1836680d3154c2ad83f313a901961e684f705de0194034848c80cb0bac177862d0c720dac00b802900d201941a786ff00064cf43e4870d07960d5c3bb8e0507fe100c74b87f31b0918e603488c88c5b01a47964615a09615bc833448da2d615bc8ca42ef85de0f3603490a085df0bbc27b43c58cc227fc32d436f903a4b22177c48d0ada0bbc014806900ca0d3c8c68c992306327479680130dfe000c3e487dd0e1a1c443bb92271b0a38141e28e970fe60ffc41b8af313c20d5c1d48803090211f41b783cd0f610f1601486ff0fba1f242018a83075220dc579848108fa0f341e285dd900a1eba246c48d09ed150e0cc935689ef01a47e4448d891a0bac1e48017005201a417786ff0df24b9499e87dd0e6a0eac1d483511e5a44a446e86a5021a226a246c06922d510ae30c80f485df01a481e42eb80ca460c034c2ef05d601a445942eb85de3e5424685ad05de01941a790131e02423c14f863f1652435427b8645000e358417590cd0cee39843f987ab13aa0cfc226842b0fbd0bae2b685670da60bac23384d913b64a3c0ab8543050a0c443398267072e08cc424805089ef12341778065217615b48619013211e18fc86a8b290c7a30fc61d84f7219a1b4c30a44f7880200a437f89e10fba120423e83ad098e1772175c6d30ace1a8434c82cd0d820aa41758553062619cc27b4615853e00a42d682ef0ace1bfc29b86970fba073c3c38de50386079c307861507fe11441d492cd07821aaa2eec6190f92208c1ab92c90be20dbc2ee448d85de01a4856435b878210d213cc2790ef218b431c42ef80d20bbc1ad848c8fd71f84400448d9fa215bc7f9435b85de0d6c7db81cd10e61d9490d88151f010d6e76e82ef80d20bbc1ad848d0ade1fac1a188f1221d1fae246856f06b6004c12182ef0052419c37c80030f3a1d84477914f03220a7c413818c891b01a4177835b091a0d0c47890f8891b0d6c01480690026090c82586f900061e743b088ef0322063412a823b053e44ca1adc2ef06b615bc7b0435b80d23cea1a1c8930ada15bc8f842ef80520bbc121801306861a941ad88f10c7a40b4870915b0d2e1bcc91487690e1e074447787771bea06446bb818b031a079c131848d1d0a171605987a0891b100c57b435b86b615b48a5435b80d244ca1a1c2ef0026019449e848c85df16b4032834f068615cc47c8f1b039a1e342b88eed1a5e14dc40a800f0f021e1c6e1921d24d21f6c1778dc31a5e2fa45f68eed00520ea41ad835707820f341e2848108fa0da41a3854708ea27dc3ef8e3d026e021c04181e901610bbe1ff8403127106962e282ef034a1a82239d2d70be10d0e4288069922a1fac1b58473002a00a41a1806920260a7c37f86970df21f243df879f0e8a0d6419c847b08d611a4262811502260384066823a8fd71fac1a187318e6243223f5c7eb122b0d0c7ca47eb80d21fac239801500521bfc3df87dd0a6e073c1a1806521760f244eb893114320ffc1a18065069e37946b087f31cc11fae1a1901288e73c041a1c06900ca0d3c00b847304860d0c3f58fe512960a7c4a9836b161607140e58bfb17fe374c4a28025122a39443f9843507fe0f041d492351641251600186ff267a1edc3e4863d078e0f0c19c846d1289254e7f9856b1fd9252e1a18f808fd7005c0e688730ed21d943b087bd0fb6486c40a8f7b0792275c3f58002928b0d5c1ac8517090d195e0ad815d019d0d0e2398243002e01a401483430d2e000c37f86f924521da43c3879f0f6e1f243a281cd11de06444a2829f038608ec0f381790316251c1b58b2106ae195c1d380e10229251e887856b22112516239801700d20d0c01482430dfe1f24001870d07ba01941a7894506d61ddc1ab83ff0806394c6ed87f31aa125160348029002e11cc1219229039a22aa1a1c02908e6090c00b806900ca25141a1829f0dfe1a5c37c87c90f7e24ec3cf874506d608ec1ac833908f603842358115098a11a24a2c069002e019449ec1cd0a6e4162239c4731db9237600b81cd0792070491d87870f7a1bf43f5c353066d11ce00b802911ba0dac47c80030dfe4cf43db87c9078e0f0c19c8359090211f43f58472926b15cc49a48dd927a3d84014801700d2073446e48f980ca3d42034c8f9211e3edc246806906d63c6c01486ff11e21a5c3e4876906ae23bc201840103224384742924d22a901a603489438ad6452a034c069229d250641e8030927f3d8449ec56b1eb1) (q (ReplayFast.packedGroup 6 0x7040df85b90b6e3144784819f048e0b7430c8c0287e716b473c90d91ae21aac89386190b7207140e88def02571a6405980690d5e01ac3ef812b07120fca2bcc5f10ba208240de80971d1e439c89086ab039a1e348c08d7f0c320f442bc88f687a316b41e083d10d3237fa2f8c209012e005c8948f2d081607341e4935b0d46006c3b48787102e05c40ba81c1037e25642db8275048e0b7410b8c510f59174610483a5081506f604b801700421bf43ba85d11192257410480170042050c37a92910dfa1da43798137012e1c7c8c190ed2252224c0c893770be20aec1e081c51c0a01c40378117013618240de80808e3f082404b8143002e159c64d9129099a13a41ff8639233519ee1ff863983ee2bda2e8c20912ca102e04b80170c72460a175c375141d08264a580978286025c1048257004e005c37e87690eea1e7c43782eb081625142e8893f048608ec14f8943229d174600b86fd0f0e1da435687d910e64512205ce3d0fe621cc74242eb804e005c37e877510de1bfc3df86f30e661bd43a1820904ae04dc40786a101c603a40f7915508f60d941b3836908360ce48a2846b12ca11a449f84c501920442104c01700ca25b43fc88f11e8d025e0a180170412102c1758097128e3c447398573048625148808955221e43846b7829f0ba22c2c31e823b038a072c88c82550a8a37b432f83650166055c0d1804a8ba3005c3cf87970d461d841e083cb02ea1c7c6f64097927624d4127856b0cf6090c0a1820908160bac2e886ab002e0cc44aa863d0c7e25cc14f8b0b038a072c2a28367084a025c530897d050e2e8a4bec367084a2c3c2b5865d056638941f88434812f0d94539838d097e13042348dab0cbe196c04b826502a2172a2a2c4950922122c6d58cff1c4602f42a2843492e715ac6bb915b22ba320c24784950c06197249dc9350ad6050c104840b05d6174435585670ef224ec66f863d0c7e47e48fd84950c060d9432e8a73071a11a433c8d9c926b19ec10482eb0486005c198863d0c7e15c46759203240a15fc24a8b0f07ae01246d0846901da4cec235872d01a119ee0a1820908160bac2e886ab0ace1de449f8f510ae624d45f5863d0c7e3dac7b684950c061974539848f08d219e4697465d961e159c15980490d6211a434f850105da0c74164865c8cf319ec3eb935c8ba3005c19887f31c7a090c75c8bd51d0a0a7c4aa8d1b0cf22c2c0e281cb0c7a18fc6d88ec11d8602f424a848f00920d9c23485d114de11e233ccbd50cf225cc6d847f39d7215ac75942eb82860824205801705d61fcc121896b91ca43823f9ce2b128a1fca175c2eb002e090c472896b0b5a0cc48a283c926b6006c2b888f91aed25ae4a28bb70c7a18fc74382b71d110bae17587f39ea20f2435187f28ddf0f24351453b8782269215bc495056d102e00b8021026e000c379876112d625f412188ef245206440e2889308164404870829f07ba4d6c304853b1bd9102e00b86f90e8a159c870829f07ba0454377840a930307dc0e1497d802e008400187610de604dc788889312fa06447a8923f038a3c6c14f82bb26b618246e1853b878214ea4bec0170dfa1e1c2b38f1b17d60a7c0e184e903ee3d924b5c0170042000c3b086f3026e25ac477887303224384449c18d03160954449496b802e008437e87f38f0e1f663228f1a8413050c00b806504120e944b5897d0ff23d1c121895522760a7c58581c503963a8c6c98e0f0fe602cc21a83ff00d60f041d481170fa61f643ee872b0f3a1bfc06780db047525f600b806512db3d1c476913a92d725b40a14209802e01944b5896d1e8e090c89d829f12aa47246c982091c1e25ce0e58b0a922f0464284891692db005c032802100061be43b0879d1e8e090c477819122760a7c11d8255031a43f24b5c0651e8e090c89d829f11c21fe24b3c6fb10f922ae21284170565180e24b83db884a0d9a0a1c143207a0f6c45585bb91e23bb21edc06520aa009c00b86ad00ca4154013801720b2251472983db0df61a821edc567182e13a483641438286407215bc96d06cd050e032856707b616ec455903d20aa18f431f8eed1832050c72982b707820f2c4aa906720e2305c8378d511bb6125424789d5086a2c3c02486b10c061a7a4aad30b03421da447742b780ca4154837819d892a0d941b3836907fe051697389a48287090c00b802126ee1bfc00186f90de648a41e383c30f7e1cac3b0879d06e6195c4778191033a067c0c6818b04aa079c11d880f056e05140a187b28b770f6c2dd903c91ef1dfc47b45bb8792005c31e863f12aa40b40e68ca104aa3bb443985bb0ed241cc3de849517ee26924aac0651dce415c81181cd248616ea47bc3eb12b11a8e3de87db17de26921b9c37308da0ce22ddc1cd0ace090c43988f70b761da414986a30fb6498c1d543db8ace259c4aa9059207a18f431f83db182641a44b9906a87b7159c8388c1720de0874266849507b625aa4aad03d12ce18f431f895520b2159c4a28bb11cae25cc72a49558ace25548388c1712e641ba4aac01712a925ce266849512db2c3c4b5c4191659259e032905492cb005c1e4937692c3008437e495f8a5e024a4aec61f03de44a2112c225086a2754059854900da02441698151062a07724adc1ef0c3d1a66059822514da024419d92308ba3159c36985d10d32) (ReplayFast.packedGroup 6 0x38a43558ef0866b019c77a85cf0016019c19a8d1f06ab23dc1eb43358bce019c1048be51e9634a41aa83c90b5a01a424a848f0ad20d941b38b0f06d20ffc1d487d30f6e0cd42358469009216aa2e7c0670b9e205c47bc4950d3d173e0338ef886ab18f47ad406780d20d5403392bb1f2601a403383550d5200542e78235002a01a42e786a90c7a18fc90445cf80d21aa424a856906ca0d9c2e78369083a0ed4234846b06721efc27b863f1d7d232631f8fe8905f0f24417435580ce00541aa80690d5215a481e87978c7a18fc398849520e5133631e91f886ab019c00a80690d520d542664699a25618ec89644cda10a3e243cb849506ce0ffc20e86391cb50d5603486a90bce005431e863f06a90f3632f865b079a0d9a033c015041201a403384cd21323e2484d83c926b6006c4528d56899b019c00a820900d218f485d83c926b61a64266801b218a358c452c38f1661019e00a806721323e24449907480cf005431e90bb07921a6426680672101224e01386ac908f006c50742eb80360baa274c5a709d1173e2d385ce905f2fbc19b4817879248f2266c3c90999200e14f82a3212508261048f008e3f009c38f47f98c7a18fc7b747f39e2a18f478e469f9dea18f4781457d90264c1a104c69f002a082403485690b4e16a42be8fc7046a12542e7c36506ce0da420e83b51d2a11a427b846b0b9d15f603485690b52005430c857d0f73468431d91a28f2f428c31d90a48afb12541b2836706d20ffc1da846908d60ce43dc880b103615f234fc2090c7e18f400a80690ad216a434f87318b520d941b38369083a0ed4234846b06721efc76184f71ffd0d567cc90d1202e424c86b829f092a02ec1b39083083a0d54732420984123c0238fc29f04ae485a2a2ce990c763a6a1fbd0f10c7643ba11ad19d0c76467a104c2091f121c7c0348569079200542b985ad06621334851923d26b6151431d8491004e00846ab90a520ea396c2d29085213e08d41fb471f84124262378c02704ae2ada351c4070c71133600a84cc8d3f125490542098c7a0054104900d0792133480a42098c7a42ec1e482090d3300542668f96841300541e480670a8a18f49ad8021247a124424a90912102358c1048e6281774844013926c80d3019403480bb1fb519e60cc802312cd17c601188a4817702ec0348fc88a9f1d8443942b78c1628d205dc0bb00d23e0205dc5f10d3219e415b801504860a7c58581cb038a18fc31e806911ca254c2b98dd31ffe3ff424a836506ce48f41b483ff0782153c0378191033206847d38d4503160634247843501760bcc4ff89db041d1a660348fb68a9f090c477854f0ed211ac3ed930308d119e60348f948cbb0a7c011926d24e517c60348edc856f17c40348bfd0c7a18fc7fe82b71ffd17c60348fe487e707ec043406980d20fca1b7c6a103f60dbc3b845d388f603a2034c0690be1052e30c8ad680d301a403290b30296174c12b8015004e01a437f86fd0df21efc3cf874520260a7c11d8b29092a0d941b4833908d6033423484c50225193e00585448297052c2f8c0691e01067e47c8570829701a403290b300d241fc00a80690ba6404c1aa8e610296174c35580690c7e2ca424a860306ca01a43988573033e30f486490d50cba0e3425c8d610cf211a22e9c0692141052e00a819f00d20f2491e8495029641d431e908082970cc403485ad033e089400a83c9029648f2104c6ab0c7a433c30c82090392073c6f3414b8ae2052c6b043f78c3207241fb8ddf03be29322e8d0ed0af318f488c454586ea006c99e44cd892a48f20cfc19f00d2019426690b30ace1de473044cd80d242ea205c811104615f20cfc0690ace0084205819f183e400c83c8ef120ea13a414f801520fa109637e81f7243d0d5609b802103c71be439a86fd0f3e1e1c14f81c30c12079c0c782551572038a0cfc02100d2159c20581e3002a13dc37a87bf0e86067c8069099026e0a7c31e8115217a131424a836508d20da42358338833f00842b380690816078c00a86f50e861bf43cf878709ee1efc809813706aa309c274819f213d0d5614f835503864a1411d41e3804201d477c8ef517c23b8c0f184e9099a0a7c77f83ff03ee193a205c06900ca42ca1f9c069211d091e032913a846b18cc4f58235034e013a112c00b00361ab2104c815250216e20e4c0b30de229b41ff820903ce2b5a0dec4070f11067e0fb89090999050e09b829f0c9d044637788bc812f07340df406b878201bc038809b022e020c1d3811080d3005c0328143012e06f40cf88c91e5a45e474b8945230644a40e48069004e06642a186fd26b607140e587750782187c9b381f104be01ac2a28b51233501ae6c082251c0101a60329179128a460c894801700d243b46c2806b194202f41238e04817b02cc5368209030e013c025838d049901ae64d8567038a072c70280bd016610d453686af00d60f042e982cb0d461e1c10481e70362468c34f846710060122104c0b324620244212815080d3251400b833121d636041048ca100d23804123c3cb0d46323a034c3310d3202cc03483c10fbe09344174209838a072c0958e008393005c00d837501da0684423419f802e08240cf80270d5a102c104419f8be2174410481bd012e005c198857907924d6c351801b0ed21e1c40b83f3039a25640e4817102ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f7418f831701b622e2160c3cb19a9061e0b3816303b601cc5d1405393b6059c0b181db00e6061c02982c110fe0a7c5c642c1852605840b183cb0582219c61181d118f216844de4867852605840b183cb05820a7c490418782ce058c0ed807317fa059463a8b971862072c43a80d510cd014e0b3816303b601cc5fe802700a62e1c62683cb13be072c60f405382ce27b40b0831f062e024404981e707fe014c1e5887f24d6036e262888680a7079c5fe801b02ce05840b280db0ebe2d6461183a90fa61edc4d2836900a6061c4c780d511b127b65fe802117a925d600d8021169121fe0b3816310fe2e22454c4cf1135219e454886690eb059c0b0816312ea239c02c887480ff01fc4f249df97fa05840b281c1118a25d44ef87869153058c0b288a900b223124f2d26d038522e61e583aa81bf008409b937481b72ff40b0816501b6037c45c49df81aa1bf24edcc9b0c7e340a4e9c1cf0a6d27365fe8b8d17022e245cf8b7b17260a7c33b49a9892a0d9248fcac5007d075601586fb03a9224693681b08f87059c0b081630f8622444d48a1300ae247a4d4c07900fa26a247ac8f524e5178e2b785e29227059c0b182870b8e01b2065c90d1152032c48949218396309a443c2a9005d21fe0ed807290e30f84481486d8012065c91647c382ce05843e1887110da017443a807f10fd21b60b3816102c621b403f886a90e305840b1805b00f6016447347c390e201643e1487182ce058c443805d10e123d690a92fe8f8705840b1892100f223d2375c7c30dd5272e1a483691669270e24a836683b70c7c19481db0b8e059c0b1806c907f07bc41f49c1804a4a82155c5510ab21384155495d803a25724dfc01500222df2155c02f063e0c5c15549bd80d215a22ebca9b16ca0db465d45c7863e0ca40ee85c70bae15a24ddc4c5052600ba4dcd245075126de0f88401139d26ce0c68227031d26c60d38201031526b6471839c935708c406149a7854a0a8480349a38962140c15944e7874e139c3d887f709a9267e044818a881f0d4420745ed8bd2189c2f686ce933702244cd499d874e13523c5c2f30f15266e0c582669333005c1b58b34932f07c40c04995a4e207524c9d0d12022133c85c422d90362c320f2ce611f2a04dc8094063845a018c0f2433b81220cec04a41338a1604ca161c5050261010600a870d032e0b0c02040d181da001c06849538ad6254a4c8c5df0bb60b5452f498d93b64a3494782850ada19ca2eac5a50ba9262e1b889ca823f100408f44f989f212c429182b2930f2bfc97483be92db0d2c1a484b1147925961f1834885ff07bc0fd912682bf057c17f4847800e211a42ac01110a90ae62d182b88a7702cc027405f86d214ea01bc03700bd02f60cc80bc8837106c1b3495da4564c5a20ec41d06cd1a6634c871692a718ac2ca4717805648743b783570e2e07524a5c1cd0a6d250e2d19124927f0994102818e908b1afc422493b82b2057407148f780221bfa0c4c25503220622452c5a30b4e18d2449c77510f9203e92086f28ff3019c7f947978f2e16842d191868f2f46642d4917e8e7f08c406047318c56166238bc191270d0bae00a82ea8ddf06bc86346998c2e17ca316c6fb24a90f4612c9254866f04dc40742358016495a112c1370229067631f8eee82fb0a8c8a9417b82fa070a095cfa90c7a3e7205ed2f902e1019e095817b00ce18ec8d0406780ce02f4034812b0ad216a40bd8699039a169c11a80171f9624f439f8e9b07ee10744a9836306ce1efc19b417b817a04ac0338017092a252c1b387bf083a3a5c27b8fc8825702f403485690b52019c00b863f0c7a1cc43cb849522be23b43fc40bd817a04ac033817b033a44820e4c63b230906767e0903502ee005c03481cd127e1cfc9469180817b04ac033801702f63c9481a8fc121ce44840e6862d12ba328445e8e8f1afe02f438a83d1244a37fa0bdc17b0256019c8a2801711ca090c7a8417b8c7a04ac0338ee920b6250c3df90250ed621ca095c19d0256019c00b817b11263eb20cec12b00ce005c0bd889312d905ee1e48067002e1bbc9ad87690f0e05ea095c3c900ce005c0348965127604ac0ce901f102e20bc112849509221c5c86c87f31cf235c491386ab114a37bc89381c922450676033811121d904ae4b2893b00ce005c19888f7033a205c4178225092a1c5c3b5812a92fb0644477412b8c7a16b43f98d7921c63a1c121922702ea37dc0e2812a833b019c47b863d033a40ba47bc11111ee3b9437789738f0e19124b2c9651f5a25b631e8fb9033b0f240ce806692cb019c0888ecb11ee3e721f5c3eb02e105ee0e6817102f606fa0e4c619039123de43986ef0ed10cde1b4846711ee0cda4aed121257e22f24a9c7010ed62562417c7bf0fba20ba4a5c067002e01a424a836706ca15a41b483b5128f4de419c494380ce005c24a836506d20cdc1e49058927f439c8c38027054a4dfa49dc3c900ce005c9bb4735804204dc39a86f89137008409b889b0df11236246865a8b2f26bc2cb47358e6a03a249ac5a9077d2426330860506cd23de1e083b881770a9405d45cf899e0eaa1aac29f0dfa1e1c908420996e21902033c20900ce3bd403486a9066b18fc782420980ce3b24033833504120cc41aa8d588413019c1048efa866b0cd40338eff1df20f249ad8021004e) (ReplayFast.packedGroup 6 0x230a375c2d5059a0b4416b890d0dca056c18e85e70bd228ac31a86370b9a15cc51084f508721ebc167875500f2230a33fc50d0a6214942958a311452289c34386490d9904f6083810b12e228a42948152819b0ad43ab9289024e0154385875505aa0b44066846b018e0c6c18e813d02010bee16a82d1063a10dc2208447144228ac0acc5070b9a4dbc9af83fc827b156c26184c1096e030c5168a1f144e010c37289c7058a09f451187a9142e085c5084079943a0b7c083815906360ad418e8147029201d408080fd027a04142ad849b098228b45138a1f0dca038450d80791102010c05f89c700aa09f42bd81270e9a1d443a9883d061e0b1433382171446190c3248a1105f628c203cc6e5143a0b7c0838159056a01e42248a110f624a24093809f0f6609f442489c68ca711043d89289024e015402c8651817e2202063c0c71186032451240c7819a031c463464f80f20864057462b8a6a05422edc50108aa03c227dc50117c6115427d4577886a0b4c03642cb859615da2ebc4c3052219ba2eac6510d99103e28b840e8b8f057425788068897194c97b4211889608422b2c44d258d158e4a7856f036e058c438455f880207c493545598ad61cc22a8c4bf089e03c22a0c25b1e25125e24b83668a73441c0d0907c8337066c0cb81a121d10dd651f837106ea4582285c1cd139d105620a80f089f7124407841d5832e00240ea44f98396003c9b844f3802e488a274c7870e8e044a264cf5904864632233cf610486465220dc62b0bb50fd601380e2876b0a7c0e6919887670ebc703829f1bb90ebe15282a11bb10e762f386ce8723419c0e6902c865f143c24e93130ffd0ca6288843909cd0c9685483cb216d0c2e06082998532022c046896e853325dc0448a1484ef086c56141ab8936152c2ad815d08f609dc06380c9145228745128a1f1456143c08584bb0dce151c3ff8a2d0ea61d0441e87cb04fe15d409380d700aa06ac07c848306f509de24d855b04ee00b414c8a5906521b9c06080c300aa246428d851712f2022c5284299805a126c2ad815d0a1e0c2c45d854700aa1d4c061877b0532220a185c6e71472042c5ee427789360574192850f04ee151c373830b1472042c42642778ea61d043bd80fb04ee2872192c49b0a96057451b8a291486296413b86e7109a03ec083873d0e82227438382c502a6294403a808b1116084611180ae8357057401680c303560c9419484eb0a1e0cbc37287b1251208440638a1f006a2202108c21101b204940a8889c865f291c01a888e8653290c01a888a864b0c94522844b11090c9601a8447111906ae520803511110616032856881d3009c0c2927b01d1069e0d381ab01bd0c8628582d702610c7e6b083179b0a090c69742c1889a0afe1c88348856714ac1a4844d05550ac637b81c0809f0e3c02742ad8b521de2008c0110f150aae008896c851f00444d142878022261a141c01109f108d600888aa83c3004427441db802214e20ddc0111409061e00882be80930044024416780221ed20b2c0110ac9058e008832e81e7004497440f180220aca06fc0110561036e14784bb0ce5027632384f305064daa03fc0250dd5017637f87dd00fe0eb202dc3211265014e20183a88023004467f863d193500de2008af2805f0f842d185da802300442af85510ab200dc029802f00ca119c4c684e10836330a017c053063e156400880370ade1b0418b802f0baa0ab2029c011006e15b42af83250ce6190c2a8831f062e014c33a82ad0db619fc017405382ce0594029804b0652158c008856f0ada4b3418f85590d82157c192867317fa058c0b28c3d19d633d466f8b6f0c320684460890b1412281c07880f310b5014e03280110ada0c940b3832902ca06ec3818cc2806f00442b4803717fa059c0b1831f06520c5c154802f00a615042d183b30b4e0ed40f08adf1386083c4e687c317622f045db8bcf13a62eea02bc4650699014e0088569055616840ed831f062e0aa4017856308ca0a1c27d834c806f244c01b800f00262df201bc325063e0ca418b8b83001a2f82008c011006e016c029831f062e0aa41b183af005d004602d8053013a0f9c00880db006e2b6465783c106d20e3c02e933c8023305c02d8053013a0f9c01b8ad9195e037c5cc8bc90022015c08c8be481bf2ff460b805b00a602741f3803715b232bc1e0864f01be0da42648b45169200444f7805682c32bdc942873481bf2ff402d809d00a60f9c01b8ad9195e0f044df88dd17a902762ac8563013a014a01bc0530b8e158c2ac8037050e0ff206ac0ed26761cb4067403781aa30b45fe805b00a60f9c06f8191195e2e4c00883c118e2072c56e8b5f00364d7499e8713006d037e6578b9317fa014c1e0816702ca31c415d81cb0ed21c2411a8369009a2d7a06ac0d500b6168c02983e715c1036e4df8cae81ab016c02983e7195e26fc5fe802900a632bc1e0933d195e175c2b1855f073a132202ec97517f9016e02985590ac6244c1fa405797fa008437c874500b9014e65780530022061a029c9db043a061c0298bfd063e0c5c0ed805b0582015c06a86ff0fba303c06d83aa80b7016c43a405782c60594457816702ca231402b886880bb04dc08789bb01bd016e0b3816102c6016c479805710f1016e0b3816102c6017402d886a80a7061c0298cd511ee)) (q (ReplayFast.packedGroup 6 0x179c21e40a181e21434050814712e214a429a8a2914620b8434384d30ff61f3c0a9c7a510c60a9c31e86cc828f03c428682df00f6288c0b280f30a4a289c5188a290dc21a1c26987fb0fea1f3c38587af10c6051c23f86cc814b287448680f1042614343a488590fea054c0dc897100f6288c0798525014906e628685290a6a14cc5148a3114460b8426a41538e921fd43aa8a1d121a084c28684b112e214a429a80a5945228c434384d280670b4416a8045110204ec16b890d059a287415a831d0622152c24d84bf096613042538a2d144e230c13f80a300ea00cc63080fb00aa016439e8a210e0e084451585cd259a0e541fe40a3827a04943a6873b0e52054c4b8403385a20b5426088c3097e28b413f86e50966289c16b890d094e126c2a5815b059a287418d82b5063a0c4403a8033014602940dc81ff850604920dcc74d0ea24a2439d830f0f621ca416e851701f325c4508808f144500ce26088c30066271c01684bf145a09fc2598a27094e126c09487490e9a1d3c3c9873b0e0e03dc56d80dd1456286c2c88a790372293c50881770bce0b7410c81fe808b0b5c16a82d1121a056c1668a1d056a0c741888045118603e42a5849b097e12cc2538a2d144e1b9413f839f005a030c060805502521d343a887530e761ca44b880890116284451182dd04ee145c1878a2b0a8e085c21c89c7144216442e6936e873f09fc4268283820e05360a8897081f30b4416a8045118604ec16b890d059a0ad418e80f1029a29c40618075005a011c4e3827b050603e40634283943a2434109884d024a128c3a48a270eaa138a109c107021625c42948a2881f30b54168831d029a030c023802d14e204ec078804511860b3416b831b062211e419e89c5070a28843398a2d0dca12bc14182b901f210e42218a23145610a410940f9938e09ec03a850d121a056c3d785470eaa1d0427180f9144e037406c8a1b133625c2141c50d05ae0b54168890d02b60b3450e831d0d724b3433a84dd145628a4221810b2505053609d80f105a20b5402288c300aa0e7c01680470166271c13d82d505a20ad416b890d106a28941668a1d062204f4093874910b21d543fa8283029a25c2141c50d05aa0b341688a1d05be051c0a480d9144e14ac1418a22873f011418e80c1027603c403a805505a20b5446182d7121a0b3415a807108ca289406384a902521d243a687550fda138c1cf833108e10e7e1ed839e89c7143450e852f0a4625c431284b185be0522232c4fb07b62f8a022c31b008904ee16b82d505a224341668a1d06360ad418e85530a0e140c27e8a211452042c232874d0e9e1cec383813b0962011602292968963243451288c3096201c406144b1805a011c41589c682772434510813b143a28a40858073110201646da413b818e4a5409d802d008a271c4408059088a087c0584465824e049402c80c71102011494a40cd82ce0b54168809f02b2288c1668a1d05be0b5c486810702b60ad43ab875d2512218c09381250cfe119450f84a701e2141c2818a21144a01640668880894f12e426080c688cb0ad40b382d5059a0b4450e82d7121a041c3ab9289024e0154385809f02b2288c372815b063a12ac2a384490882111c4408a21145602fc28385cd0c6a10841fc416785aa0b4416b890d09e213ac51284651451027e16a82cd05a2287416f82d7121a041c188854d0ab6027c27a84eb144228a40b3845908ae113450f88811456288c2ba807b02921d6c2f28a7d0bce17a4518868d0db5027e21b82d5059a0b4416b890d0dca056c18d809f0eaa1ebc25084af01df15ec513409f886e155450e82df020e1b940ad8149013e4a243d884ab0942287c513816508ba288c03d8880813f287416f81070292051c21b86e5056a049c092807911860c0425780ef0b8e027c421888108be11745158a1f0aea19a2244ca1d020e1b940ad82b5144a129c3d8854725121c2c0928079018d056616a82cd05a2287416f82d7121a041c372815b056a0c740ac8a27096212243a4928910b21d543fa814900ea01ec44080c1005a0a0c51284a710661ec4461843b008a287a141c2d5059a0b4450e82df05ae24340838283051e28a42968a3109ab1a1c367840709a912c616882d502b2289c16b890d09e2138c2588a2489130b4416a8159144e0b3450e82d7121a041c18d82b5024a1224082c105018d122616882d502b2289c372831b05060a3c514852d14621224257857b820a230a244c2d5059a0b4450e868705be0b5c486810702b60ad418e865106521b3c51085e70bd228ac21ec5cd0c69056616a82cd05a2287416f82d7121a041c372815b06360ad418e84a10af61d5c3aa870b2512122409382c50f5e015450f843f087a10e44408a2b1442030c0ac85cd0a0e27a2244c31d06360b4416a82d7121a0b3450e810705be15ec3ac87f109420c4427884eb144a28a4271854b097a12e44618a1f01b20d4424486430c9228c434686d889c70b5416882d7121a13ac51484e30dd603c22bdc4a10dca056c0a4814700ea01ec06c888111860304021802d008a271c50f857b08760d441bd87cd100213c49b58a248ca3056c42e886325121d744038127029210fc02a80750ca11bae16a82cd05a2287416f82d7121a041c2918527144e28c425086490dd61b44431875d028e038406c8a1b049a) (ReplayFast.packedGroup 6 0xa3c050407b8bce15cc16a82d10066287c01c8a2b088e01e406682d7121a0b3450e82b5063a0c44511868100f628a40218503051e03c4050ca27097a06ac461407b89fa04a430685a50d71010e51284a5088e056c0858511100e151c4168753175629f43bd8127138e22040638055008626aa01cc079019a0b541688033143e0b5c486815b059a287418d831d007228b4255807b146202942f385f90c0217fc5088a230876028408d92cd0ae603645138129145214442a38753020a1dea094c4fd0d1a1ae206cc43b06a2145c3ff87af0f961f9c1bd840f005a01d403e812881430b541688033143e01ec5188079014a17e401c8a2d019a0c74281828f01e2289c25e88c304fe028408d92cc814b0c7418886db0d6618d2050c2d705aa0b44486815b059a287415a85f90c0217fc5088a2305ba0b145b88569042e161c4e3407b85aa0b4401c8a2d00f20b3450e831d05c2029407880a11442173496686350ae6179c03d828f097a289c46185190c924a2c980803080f70c7416a82d1014228842e686350bce4b342b98079014a03c403d82cd143a0b840198a1f007228b425580d9144e1464324928b10be20f4333827d138e1ae42c3928c81b30b5416885cd059a287416b890d06360ad418884b71186031c06c864b04d2286a094cab1110103661708031107220ec42c92890da21dec0948a23145201542b240a180f20294078807b05aa0b4401c8a2d0066287c16b890d063a0f0406c85210a3225c4513828f096e2894063833303a6286c3258f3d068a15b405040d981b20b5416682d10d0a287206cc2d705aa0b44486815b00f203340198a1f007228b425584410f5e21641e080a501e20b3450e82e1063a1b3436786490bce289c31a828f096e1acc2e48a25018e0d141998f3e815f11040ad810b0d0e0ca428986531446151c03a87530e1612c4093897100b2022c44040a585aa0b341688a1d05c200cc50f8039145a12ac03c80cd05ae24340ad831d0a0e1adc27e8a210c6a28a422085e70d0e144c96d407b85aa0b440198a1f007228b4255807905ae24340ad82cd143a190c03d80f10a0e140c27e80d880f700e4019807b014a0c7431a85c90c0d02962b985530c860b5416682d1143a0b843618a2d0bce254c35c86750cb61b2c25b885f1282230a03dc31d0c6e4b342e489e680730c7405280af063a029403c80cd05aa0b440198a1f0b1e271c03d8a310ad216f431a85e70bf6169451180390a3a0b5416682d1143a0b8403c82d7121a190c33586d101e214fc42e850714521fdc510810b0d0e267206cca21144a28a422082e280730b5416682d1143a0b8416b890d02b60c6c15a92f70cde175c513849b0976230c0638519144a00e413d8261106a03ec44080550e76050417d87fe80f70c74052831101b201ea066c2d105aa0c7418886e70dc21b945158a31145a01ec05280cd01b319ac36c868b0ad1033618e80a5015f18dc4f392cc814b1614050c5c9259901ee18d831101e21ad436d86730bf216142b4407985aa0b440198a1f05ae24341668a1d056a0c742a4854b042601e451080a100f61b9c3708a2b146203cc2938a2314520e9c60888a5076d02862a582d505a20c6c255849f145a289c249866e80f71104109850d02b6194c2a380750e1612c44b885290a6a14cc5148a3114461a1c273407985a20b541668a1d05ae2434109854b0a1a15240198a1f02b60ad418e8079110201ec4b882df0142219405280af0a8e10ec2238a23145603cc29285cd146228a431a8687073902be16882d5059a287416b890d0426152c2a48a1f0dc228c4079852d1446289c1a8835f181902962a5850d05aa0b341688a1d063612ac24f8a2d144e19bc291852d0c8628a451886870d99028615a831d0ea61c2c09384b100aa01d405f407b842614340ad85290a6a14cc2978a291462288c51386870dc20b8421d82c5093e029203cc2d105aa0b3450e82d7121a084c2868033143e056c18d82b50892028403c88c3095a01ec4b885290a6a14cc2978a291462288c51386870dc20b8416280a5900e054a03dc54b0a1a152416f80a500f6288c079852b1462289c37080d9139102960a4875b0eaa1c1c3d7830d015d01e616b82d505a224341668a1d0066287c18d80a1089214340ad831d027625c403c80a50eb603343838a2d042202bc515821f0b9a2d344e3413b8a96143429485350a5e09345148a31144e286c34386e105c2127c60a85d4814b11242a5850d0a92056c03d807914461d54079852b1462289c370849f0f5d02862a58045805a00d494a88c280670b5c16a82d1121a0b3450e831b056a04ec0228881006603c410980a5024a049c02c8a21014200b494a80c7067a17f2050c2b505a20b541668a1d05ae24340ad813b008a220401980f104260294093805914420284286831d028e28c429a80f312e2288c16f8149087e1d6c38382110c9e28ac50886010879051e15a82d105aa0b3450e82d7121a056c09d8045110200cc0788213014a049c02c8a210142143437081470a5214940dd89711446289c5648159087e1d6c3aa8a2d0f5e1c1c2518211118628ac2c68156828f0ad416882d5059a287416b890d02b604ec0228881006603c410980a5024e016451080a10a1a28a434384d305aa0b341688a1d05c20c743fd87cf13ee218c10886cf1456))) (q (q (ReplayFast.packedGroup 6 0x10dc2aa83110086116422a844d1102287c5118223095615d435c85ad0c52209423087ef144e0d4428b84850c86192436c8a3080f312843738031086e155416b82d505a224340ad82cd143a0b84082404385ae0b54168890d144213d401c8a2d0dce185c018854d086e15540ad82cd143a0c7418886b900861b6451882e100f2177c2cf8461144e12843248519013e4b644b885e90bd6288c508808f041d010e30b8043132201e62b785d8808715342cf86db020500e637386170062156c2a6855505aa0c6c33980390d7215ac02185df0b461382021c5c30ad100e618d80310ab619bc3218673086e0b5c16a82d1121a056c1668a1d0cea1a343478569146216241708a1f08c2289c24f85190d9a217c43187f1100e121427a835114421134511403182ce00c2019c5ad0a7d00c616b82d505a224341668a1d06360ad41888033143e01e40668039145601ec0578a31006203c435a850309fa1b6c3398a290bce28b42ba80a70086288a018c2d505a202bc518807b0066287c01c8a2b088e01e416b890d059a287418d82b5063a0c4424d80a1006212d42618a271186031c0d5868d0db61b642f386551436037413880f701461cf452485e503662eac4e3403185aa0b4424d80af146200cc50f80391456111c03c80cd05ae24340ad8311145a15d401888070f5e210c41687f5014a1b6c36c85e70c86189c1848666814b0b5c16a82d1121a0b3450e86750d1a28a408584d280630b5416880af146201e418880310bce1b6c3468a290a2a0532018c2d505a200cc50f8039145628b42ba80a1015e28c403d8079019a0b5c48682cd143a0ad418e831101b2289c25b88c3018e00c43468a290a220292018c6d91eba190c018883b1e4e4a24151812481b30b5416883110a3618ac4b840a185aa0b440578a310066287c01c8a2b088e01e4188828f0976028425e8a27145a1a3446185750db61b642f386430c260b3c10d85171422182c51140af85aa0b4401c8a2b00f200cc50f80af01e203e425d8a2d0aea036207cc079015e03c424d807b05aa0b440198a1f007228ac22380cd05ae24341668a1d056a0c4407c8a2d0aea03ec2d686b3020e146451384b71186031c7ae86c70d9200c42ae8622820f16b40ad831d0622201c244815f105a220431188090bce17a45088299041d03e624d815b096a130c51380c70a32151c3a981fe80f70b541688033143e00e4515844700f2033416b890d059a287415a831d062215cc03d80f90b5a1acc2b586b70db603c451885950976126c0ad84b50986289c0638519100e151c48c815f105a1d4c02a88810c46202409280bf0bd2041c14c40f980f60b541688033143e00e4515844700f2033416b890d02b60b3450e82b50622046c516812914620b8405780f1093612d426184bb0d72289c06386750a32201c2a388630ea61b3c09285e90bd6041c07c813c815f01e406682d505a200cc50f82d7121a0b3450e82b5063a141c28184fd1442289451484a5015d04a618886db0dba1ad433580f0823701ec2b982d505a200cc50f80391456111c03c80cd05ae24340ad82cd143a0ad418884ab01f628c409486db0dba28a435a868b0c86042c07892f102360ff402a81270e9a4a2441e87b10062143c46184b7144d046e50e8a2902160c4436d86750dba12ac0ad8a210652288c4da83a3270503ee16a82d10066287c2558079019a0b5c48682cd143a0ad418e80fb01e2141c27e8a21015e28a207dc2d505a203641668a1d05c200cc50f84ab007228ac2238079019a0b5c486815b056a0c741888553020a289c25b88c3018e03ec28e8521144625c40e98a1b0c9605fc0188223043620ec4408a112512023409e812481f709fc0ad87ff0602246439d822300aa03ec440802d0185041628c8649100e218c36686750d71036616a82d10066287c01c8a2b088e01e4281828f01e2289c25e85190c920b3c461407b8ae60b541688033143e00e4515844700f2033406c84fd01e20414461811b025201ec5188a25051e12ec5138a2d0a321924167411b8936179c2b982d505a2287c22382d7121a056c18885ad0d66254c311866b096a20b436c8a27100e1464518407b85a20b540198079019a00e406c84fd01e20414461849b00f6179c50f8a2b088e0b5c486815b059a287415a831d062204a451882e1023612d435c8a270cea146496d411b94620b842f38573143e28ac223815b145a165413f8567250e183c1118881011a030409e802d1065041624d85e705aa0b4450f8a2b088e0b5c486815b059a287426184b7145a254c513812914620b8428c864925b1036603d83ff0bce15cc01c8079019a00cc16a82d1059a0b5c15a831d062228a405380a101b202942618952814f179c16a82d10066287c01c8a2b088e01e406682d7121a0b3450e831b056a0c7407885070a0628845128333094a02bc518860b1422029c41687510f4e1dec1be80c7005a4a5206cc2d5059a0b4450e82d7121a28a4085807b07fe179c2b98033143e00e4515844700f203340ad82b5063a0c442a9849b0142029425b8a270a1e1ae43d7867506310296512849b143a2434514810b143e28ac223815b1186031c0d5877b144e1d3c94484b50bca1ec45168a7d014e14544198881005a0c2a050c2d505a200cc50f80391456111c03c82d7121a0b3415a831d0622) (ReplayFast.packedGroup 6 0xba629883c485c701a48d841bb86c6159c1b383bf03760eea170c36712be024a16fc4d701e10b6e17a8150806b0ecc01a8def054637e2018c5b30b5e00c446b42d182b60c34183929e82e706840048172824b0a941da407789fa01da07bc01b024901e625f80788197002c07b40c7818e032a167c023107d010600e804082a714840a940a18c7a0282017c56f005d0b3600a8372858b109c1b142c18972176a15fc1cd12c50abe14f823a808f1174023873e824b005407681248557096c87d42998486397a148c20701310a3e204840323b90a0e14f89e484ff004c00a891c84fb18f47b5427b84e245e213bc243219909ce201938884e342cc1218f4682ff05fc1eb894c84430884314422f89ca0cba070c22f0c6d016e02d82af01c20374453426584ca098c06f426187c215bc5c88870849b101c9a38a0281df03bc1b2422d892a10642a88364844726040fb822d0f01087e39c82a509d1086e02484688433007c1b684012711085e47e934120ed084e059833a83ff0dac99c41d383de4b7c011927c81ab001c06a41278706049a04ac78110361a0c2fb409381260be404a41b983ee4c3c6b492c88367002496a41ab84863f220bfc4c3052219c20b3c1670a7235b20b3c1970332366a0accde507aa38120abcdf302ab38440e68de282a70ba4366414d87b203c20a4c41126490476014811c828f124423b80f0828b01b4591806e828301ec312413d8fba04ee01386fe8253104c1dd41278ada0d941b182c10ada03ba092cac50079048e21184148237140407840ab88a602aa083c401079224da082c25f01d1040e204863881f71f1c3ed826e81f30d9c330853105e2181455740f786da23a2077c52b055503661c189a881af0da4598409d873202749af40cd87960512057c3ef138902ae04685c0814f18f483740a58c7a3ff2051c63f23d5028631f920a813f18fc31e91c4811f3f9c24a8fd481130d9c58780f280f70bf431540798ab612d41b2843280b30c4418e820e808b0e141b140438a4a10c201cc407004249d201acdd7075e3772019c477069a11dc234834706ba15542a985490ace15bc2b68065077a12643d5842d006643f47a391791fb642cc47891ca806729241038659046500c616a82d105ae0c6c48680310ab600e403d82d505a200c4019888108ba287c01c8a2508b22884199845f14561b9c18d82d7121a01e4278843702b64ae416a82d1006200cc44084531446117450f845f14560b5c4868039144a13c42a6843702b60b3450e831b056a0c4428e85170a22147c5188a27145225c4346844b12a21b6c36c8a2d1436179c32182730aea0b6c06b92871076086c9448a11024a022409e4033807200c416882d505ae24341668a1d06360ad4188808f006a14f40198a1f08aa113c22d8a21144628ac02c87270a3a145c28882230e9e28c45138a290e0e1a342258adb12a228b403a8a1b04e604f416d812280670c4415a831b05ae0b4416a82cd143a00c401c808f006a243403c8a2509e2010c09e81250e9a20f43f6803314560114511844d14420ccc23840458062153416882d506360c4428e85170a22147c5188a27145225c4346844b13f21b645168a1b0c8609cc06b4033856a0b5c16a82d1121a00e451284f1059a00c40478311143a010c09e81250e9e1f8418d803508a2115c5118a210a3a144402c8a31145220a4346803280870c4415a831b05ae0b4416a82cd143a00c401c808f006a153421b8555121a056c03a80431446147428b85111462289c514868d0896254436d8a2d1436179c13982db008a28ac22b8a6709c101161118575250d010e2268451144228ac02c86ed0e4d00d64868079144a13c42ad8043252a230c02286e7169e28ac01a845b143d01162ad843702b624642a380590ea628840928455027a287c03a80452719010e4868a2509e210dc0ad802d013e28ac37388010a8e1c1c3a982110086049204fc09b144a243422d8457143e0d1c5108073066601646dd408f863624342ad807b8202031a03cca2509521274077403980620b54168831b007228ac22d8a1f00f212b49b588c280f30b5c16a82d1121a00c401c8a2b08ae288427a845f110201642288a2308b6287c2ad8437059a287418d82b50622011403c87e500f61f44198837905160d440478a2880f7176401840798ea627dc09380ab008701d409e40398062156c21b82d705aa0b44486815b06361b9c01c8a2909d6010c22c8455089a220450f8a230a22118c513849f06a21ffc3e5804506f20cc42ec404385aa0b341688a1d05ae243401c8a29021613ac0188437056a0c4451080430a1e144428a8a27144625c4229844f1102287c02c8223024e1c143a780750e0e055405880351185010e16a82d114420b3450e82d7121a00e4514810b09d61b9c018843702b60ad40218a2d013e25c403d888100b201e409392c1144d01ee16882d5059a287416b890d006210dc37380391452042c275815b08ba114c50f8a2309560e9c3d787f509a101e6373815b00b2049c382928900ea1ec457e84af1185010e018855b063619cc2ad855508f215b415f403980620b5c16a82d1121a0b3450e8039145a010c33a86b30d1a28c4170807b144213d403c808f88c2289a03dc43708b211542268881143e288c11185750a3a17b2021c2d505a200e451680310a9a)) (q (ReplayFast.packedGroup 6 0x2be20f1c0311e5906e6010897e81cb00c4044856d0ade46348ca9183225207840dd81cd23360ffc0dc40db81ca009c06d40e581ca390400e8d0e81cb008c01080e4837f009c0118e4882e70e04177415d81120e1457c848b0fbd053e4f1814f0a660d9a098c28d14c902ae0c782810f820c541344031815605dc018412d83ee03a2072c0191a6d036e010801b1a2503161f68346815702ac044856d018a4184044856d1eb2132400988e52295031601880c5019316ec7c040c5833202ac044856d018a036c0648369067e0e141c08341036a093c76e80ff048623bc46f89d90ec60c8440589dd0b5e160206dc0651fb503261b284950149031605588f110de1dc490d87d8815700c4044856d0ade47c47b088f11fe500c606280ab011215bc018914e80c702240318b0f06ca010c063c34108d1018e1ae80630a560fea018c0311e35018e0b980888063091c07281bf01120e041c280ff06820cfc2b7856d01b6067c121824f00c604b430c8031152623442d985af018e2a9c16a86c10d76136410e803315462a741d38fdf01da3652018c089049e090c2b7856d01b6067c1a0812d0c320cfc0ae80c9119a00c42d785610d821aec26c821d0066234c09888ce82bb022412782430ade15b406d819f068204b430c833f124e16cc2d780c70ac20b5436086bb09b20874019892b125204c61d391da825b2a9449680c911a9018e044856f00d20c841128aa5155a2a5c46a84ef0dc616d40ae84a914560b4c0318131025a2c9c44b805500662aa422281e3153d0896044856f00d21b9c30e861b044a16bc3e28a93119a0b4c03184ef02ba12a4098812d164e225402a846900662a541708a9113c6144498e8988844b1b9c1908aa71532235c2d984ed02ba12a451782d3026204b4593805500662aac55081e38a221fac14541bf811215bc2b680db048e067c072824f06c60d9429584950916118c1a3844d01e20fb428480890ada452c1218619125a029c08c8df4833f27ac318836281cb036c8aa40ab818a02242b780650156473c03280ab04e23d1c032801311ca4152055c069015603941a18243002602242b688e520c1039605582430026036c07281cd10e623943b187651016486c40681bf03ce062c0c8906d0112294c99c83c106d205ce1a3846306c903960cf8228815702242b7856d1dda3d647b086450efe18f43b08f6b257a02aa06dc0890ada036c072885702e6067c1218013045207349148f810042394a0cfc24300262394044856f00d20d0c31e92031fe612541848af91b4105ce07280db048602242b6863d22963edc8ad8309092a2be46bb40e581b6019489d80e50c7e01948eb40e5811215bc03291cf0ada15bc2b388730eca486c072810f8c7a4752072c6d30466079c04b40db80ca3d1c78d80890ade15b442b8f611c7a073476e80db004248a437a921b0471036e044863d1ed60024055c0ab1a5d031678880890ade443c121801312d64072055c49515f10226180819f061a01a4187808922660a7c47a82571fa1022603490f92266067c18682fb0ae60bdc1808069053e05cc7ca8021026e078c04487370e8e02ac08784c5018a2c14072825504b611ec0c691c108d2036c32f408980d205cc45985ad011246ec180829f05f615cc2b38787038618f40f391c104661b4c429417386020a7c0cf830d05ee01a412180131fa2008437e879f13ca4a1415741438332004c91588ee81d300840a140ab853e0892044c30100d20224034819f061a05cc17b8291015603a41558f9f1f2a008c0fd842a855701a40cf830d02e60bdc14880ab01d20dbc87c417382e60bda114c0690c2905ce17d82290556090c0b942ab833e0c3403488b320263e5409b82c10156067c186806907fe101c0dd91aa8453067c186806900423f420b9c01305f602ac2f3819f061a01a437e876911de05cc0c8818d03160bcc0f3820f064608a413486bf1386012c1ff8d4d15ee34f2074c19f061a01a41ff840706ce06ec23d90f303f6125418090431f9a0aac09b80e885831e240fb913285230d0c45990f9004607ec0cc876d0c3d067e0cf80aa84f30ffc148419f84f21aac03491bb06020c1c17c82e3033e0bdc16080690c7a22cc6c591c10c32006c00389c3092a1bfc17e430785823e5217cc2c100d215cc17c8f8a833f0b0403488b30b5a067c13cc30705820bec2b9806900ca0c0419490131f2a22cc38f85ad0c7e18f48d291c323764704162842704f10ca603491328633072c2a142c185820c3e034904a85830bdc180830f0c7a01a416091c0861f01a4044c0891fa10b06180806910a615cc1808243002601a40328fd1234a15c447883091386180c24a90f91b16109c20b83651362123c8998a69046a012414f86b108d22c2c160889e861b01a474f430b839a06e2184c17326161da2180c06922d50bf61ff836506d2102a17dc2f900d23f4217cc069011245aa17bc0691e750ade12a86d481130224055c06900ca4692044c069060201a417d836700d20b8c17c82fd071e16242b392cf071603fc1c3824f0cbe196c17b80890a620c240c580ab056e0124234846b05821414036904b1e7644cc45882e784860b9a184c069060e362c79d80ed032e22fa183c06921f10c0624a82fa85fb0d9424a806905f718f48e042ab84ae0aaa17cc06921590bd699d872d01a1) (q (ReplayFast.packedGroup 6 0x4164200895920550d4e8328f7f047310040f140f585ea03d48279023206641440e6823900620f2440c928d14a6414a17ac0f50b42061482a40f580ce00c4951906681af0324809905901ea4aa400b8031251a035c1e49055205a22f43de87db0dfa26941a983a881af00c48288f7f20ca00a420082192712035c6a740f5a55212542bf80671efe3bac1eb8b0f2072090c6a7821b08d60bd2079c0130d2d03be09082390f7d032680e838f01de404c1da80c9207903be1c780f52556404c018928d20c2032481c901f077240ea019c49501120d945878367078a0124077803301e50ee60e68392876f007443642e183960b821c7c0f5014e0eac82c92ab076e03641c7902d1dda004c37e876920ce21cc81e43b7a55615b494690052022403c06c81f1201600ac1bf84010f021f541d4925907824d8c1a489fb10410ed6831863f206d03d607a83aa875f2c4449243ad9aa618fc6a543ab920240f211cc1cd0ed61c0411c878280830db4020439f8c7e3dd21cec6fb08190e5e00b86ff24ea1efc2628946872706640f892590f021dfc3b78761085e187a1c3c1e704250dfe0f8840106fd0e0e0cc81838dfa48b43ba818281eb41641c19013070e00c407a438f804e00ac7bc40f5a51a15a42d0838f208e4104822904901ea40821c7c017071e0f241c98199072e073438483eb06d618648294397a04640ac015840114fd0e4e813905f06f6413a1c7d05d20ca41442008998870f0e0c8098031251a15a42d08387208e40848228f7720920734013840d242a49621c3c067071d0e0e82c9013072600c49468383070e0f2481681cd20da26dc82a4383a5524a341c1439380624aa4809928d071e019c825438fa08e41947bf9029002e07c43789038871707341704383a08e41448329029002e0e0a1c3d021209241040f88401012e0dfc3c0438380560e0620081f10de60dfe40d869886fb0f044e242b395f20e14159836281eb00ac30c840103e203d204ac1f10802025434286890bee2aec1d64095880207c42af80950385017e0e2855900be091a029c3c900a507460e8878286f707344db437986d214ea053c379014e40fa1bcc63d20790dce0d7838f0ab10dbe011862c86bf1a4432d435d83be0b6217cc39705f10d4600a81e2827304e4026428787fa0fe423a85a9050e2bc208dc44d0235096612c82571fcd0a6614c8e3a868f072c007937e868714c436b42418dca09045ab43418c7e3eaa19fc63f1f750cf60e681cb1c010cde1f789d4865f0f3c0e78ab5001e1da415887150fb6018408583aa82fb0cbc19b817d20510cde150829f20d50cbe8929199054a40e216bc5a30bc504ce16b8132865311444a740a98ade168c01781b70152177a16ac56f05a903ce22780f285ab168c4c8415d88260572054c2d501510c8619081fb03ee4372190ce6b03e239f2177c08905dd0c5657d894f0c650c3e26b803307710c36018834885bf0b7c1de430188ea1ff2177c30d02920c0416f841905dd0c360a38567069a11d423b836506fe03c420c836681df11342348031067a03ba184c2550c8d0c1e23a82de829b053488f866320450536183814d054a45ea183d0330542415a10fc119043d08b6116848c829b0a8c14f913c828f0c1c248848b029a10441ae8147068d0c1e99284910916053416f83b88603052416f83b6808b114c02242f7870a0bda062c47701890bf623b92d083a707340e942fb839a0ac217cc39301e10bde018834a829b0f7c0a642ef806603c2171c3e90726240a148cb0f05220d92170c00912b90b7e26d82de85a721ec162c2c5054a0a8481842c5a5664082160cd3100123c0a155c1cf03964322148c38b01e10a3612183dc8517072c3b5870111690a06059857684e737d46f281cd1c3509c631f8e2484a70094139423784b20a7c47a4183846e060a082c1370209045e0fd86a101ef4a4c0dc407380360f0400b922905ea03540e28333022e03dc04d8072818f094c12383ff018d067e18a819e848f167c2b588a2845307bc407422583ee260419b878084470f3c08c800d0dd10796200883683c700a41b59388837700c493289651402101425c815d883e03c207ec63d216901ae0b9803106c6125c0c380f125960ee2031c2a5044500c603180311f29018e031806a818f0f041d440898702122c1b2406b80624282031c03100ca018c8594069826203f2031c0630062022431f8b2921aa05cc24a898c80c7018c4a280c702ba06ec1ff80690062398401081e50f1207dc84740638062022431f8b2921aa05cc4e1849500d6018a0aec089006215b486140c780624332035c41706ca01240634069806201a4459403180d60194018917881cb1d8c387884680d701ac018903c80d701ac0188d85001203940ae81cd011215b40f1801b0f1a132491441e380623f220cfc231067505760358031011215b42b7918908ce36041848fc480d70224018856f232a01ac0188e97011215bc2b68385058a067c07281cd15f20d8c018918d1e5a466c30c8463091605741a3823503be245c70240e5806244a2035c0312252078c00980e5006202242b6856f044a46242338fc5004204dc18486f30dea48a41ee8d8124d21d0c0e28e01070a01ac1b183ff137108960f18013039a17c401880890ada46347e490ed004204dc3c6869b0de6361412a87330ba6) (ReplayFast.packedGroup 6 0x2c691680b1271103ae402837f0f0102c60c88378815f00ac37e879f0f0e0a0c0c1881502f205a4157405f8dfe1efc914805f2459021e32291de810b4aa46c0404d87b601341a94051801e004c6dc404fa4c2025a026c3db0062013c05880af00a2004c0428e3d0012004c00b802b0062100c043819901f6095c09b811710de1dd43e3871d0e6e27040418b0506d2026c075804d251a34b2043c0311dae045c9468f56810b004c2258ed5251a10b47a74051805600c404286fd0eea1e7c028844d0706090c7258257055e39fa028c02b0dfa1dd432e814304a60da401586f30e6619d40bb808701ee095c09b82e507ea06440758051251a059a07bd28d1fd50216042844a815f00c405780131e4a38bc7938ecf033203dc086d28d1e5502be0158031015e04341108e90821b00ac37e8775006204340a9861f251a0bfa0a9c031037102c602783db037e02c400b8013001238f4018815307aa3c6a0a9cf351e860acc69440b1806202c40a9819905ca389c4778765243608a494684508453201472141538062392c0a9871f1cfd02c601180b10cba1bf43ba82290287050c4378ecc845319740188675010e4a348a441bf809e00c41ed81bf002e004c00489071a420acc79141bf806206fc7488e45004e08869468e79073a3a520dfc03100461bf43ba8429021a4a3421741b9a51a462a07dc0311da203ec0afd28d1db503ee018887d01f61dd20a9d28d1d6103de20381fb01ee21f2086c679080e07ec57b8fc2810b00c4086802b0dea4a442248967081207ec0c88b3507420212058c0310162043694682288163008c37e87870cf2201489f40af88523a3a027c03107b64a340df804f0162005c0078013001204347b281531b5e38c468680af1c59054e08b84551da104361a7890714b638bc7678f2b1a420e6418681fb078206e438c93848163013c01581bf00624a341ed86fd0f3e02c408681531c9e0a6412b82af1d05054e018928d021a00ac001872b0dfa1e7c58887c908020ebc9098b3524ea110423d849f098a132c263846908d6054c12b8e3d0486034c11d4153975e2eb431e8486821b00ac37987330ae619d41298403021a021c1b48fb504ae04dc17283f50322065c07580511ae902c601586f3069e00c49468a5b01623a541bf8e78816315cc086912716221f743e48031120a057c1378fbc809f06fc018928d009e005c00980b102a6088408b8e33024e38c2110cf39024e3d120a9ced1024e3b4a058c907024e3c8a027c031251a013c0588221004e054c75e42219c4e390c12192a911ca39320a9c6fd0f0e201472182e5032e18f473d8d15087e3a1a058ce8d1c8a049c95480270dfe3a2c4178e92809f00c494685730cea008c3798733009e19740438fb5026e105c12b847b07ea3d940768d7507ae44e2043c0230dea4a4437f87dd0dfa20843ba81fb080e0fa44b383d108a6021c04285f30bee064c0a9844310c21c1c2f280b114ba0882027c0230dfe00c4946804f22ee049c9549169105e464a027c0230dea4a440fd840707d2259c0dc8085032234ec7df809b009d06fe018928d07b606fc14380131c6a3b547a7842d1e490a1e1ed81bf00624a341a58031251a22643c382870846109c9518446850f3f044829180837f06fc018837b050e005c0098f41024e3cca1bdd28d06973a3c7248ea90e3e39f2143c031251a1bf437a87750f0e4a44143834b06f64aa4223437b87d21a847ea8d41011e0f5a143d171050e3f041bd918088ab00c407d8787100a3b320afc253150a127c201802b0dea4a4437f87dd0dfa20840af4453880e0ea21bdca87026e07ec40e40af8ada2714057928d078238e41bd8e3a88a3393c74a88f11d61113e1ed8eaa889b389c717886f1c6d112e71a8e491d4a23c474743d5804607bc14f83d50c3d111e22391dc885f008c2174229804608a2224c3e90cf23652143c2871afd111e27f91428697008c379876f0c860f441a5443f892a0f5a21ec0131db9045e203811688773f8c43791d8886f4aa48b3442f85fe187c8c5442980461bcc3b78428882b00c4946410d804607bc20a89e5021a49d2216c409022d057e0fd83af140617cc04283c70792132c0af442b8b4a4bc202fc19100bd0d162b783448453450c11491d8885345f44ad9120884f2264410802b0de610240fd836f13c21c5c12a847b0c2e17d433044238c7a47a21a5c63d23c90a1e1f4918082cb137c2d48031043a0efc14383df08d205941a5441784ae1cd20b1c16312c90bc61788af0882b008c0f7871a882718bc2194411832e265498b440f80263c5a0edc0170ef901be0ed806e87b316a4456428787b214041f084df050d102e2d48184859f073416741bb87c604a40dd4405804e3f6a114c19904510ff6011822887f7005c48343f989260fb62fe846885e31b7418882f125390fae08d849904350fa60cb81b311250f6e01886a887ab48540e140d787820da418640a781ae0ed40534353875640f406b80a7202640b41da8352877716940c2435387763bb41a9876910e50eee9559066876b03640194353a0aa3e040798eec85eb0f043af412182421eec3eb938481af035c1d540f58042109206bc0a72096032480980d720b2005c17a80f500624a341a9905d1efa409c1c7c69711790d4e00b905906a60f2409087bb0f7e486c3eb876b0752))))) (q (q (q (ReplayFast.packedGroup 6 0x44343518e6e842b41ec0339076841308542b98039074a0324101829f2552049c31e8209092a0f5c06d86f5243644544c08e72842b15cc01c92a9024e082e86f806721b5082687d80672221080e2b98415007107e623a82de83e70784116403b803600ea0f4c3e105a902a61f080a8833f089c0cf40798a9601e20e3c0311661070600b861083530f8416b419387be0c3a02bc03100ad057e01892a280bb002c10c403980ba00e2095ce670c7e39da063c1a920e9030688d863f07ed00e609383a500720d4a03ec63d1d8900e61d28039092a270c587805f0d0201f4742405f80860fe4218403980be00e4340807d80fa44dc033915280fb0304033807d1f6503067d782d3115101f627b88a9105e05f201cc07d099e00e48938fb5054622a201cc0391f6d01f68af863d2259017e744863b1d0d017602f83a506a6017403e80c10c7e3fba060c81f053e22a48fd407d829e094409581c70f220a7c1d2802109ee22a444d86a3026e1bf414187dd13261e1c0f3815f04062ccc0e0863d0182071486b8877018e036403e90cb13ae42c2095c14f0256056e31f8ffe8257094407181158c7e3b0a071c29f00421bf409b86f305061e7c304873303ce07cc0f4863d02b6062c0c782550e6a0abc071847b094608f41b282410b26268202ec05f074a0d4c14f811500ba396484188a91f0904567d18e6d1152442a02ec05d01b60f5c24a812b004218f473a405d853e1bd43a181931f563904267805d0229064e14f86fd0f0e07040e286450506079c37f87dd03f2031c0c986a31ce5064e88b81931ce107e688981931cdd071e31f8f98835318fc84141838c7e18f4800417b9c8e34f20b4c2431ed9017e02f8e5b1f1242940c9900680bf0e941a981a900be179c0e38e911d36060c0bd843f02d1060e267927507fe270c0c141c7880e07dc35189f31f95017e0d4805f02f6071c748815f1d29071e01081ab02be3f1a02fc05f138612541ff836524ea0da42678397232203648b7405f835215140d5812700bd06ae7e181932321017e02f81932345017e7e18fc71f7a04447e28ecf0356017a0d4ce671f3a43c40c9c2a51151060e31d8e988303399c0108f9c82f705ec68b80211a7505ee00c801b1c8905a60d4864726aa28320afc37311f102c60038d56809b01340b480b100263d62056c0131ea101361ed835302d202b402680310012004c007801702f63b447668db31a3a0bf44ea83ef02be0ee476c417b80263c6c12b886f0ee21dcc90d879d102a05bc157416982d205ec058914a82f34d64157416982f602c40b480271fd905a605880ad02f60f6c1a9829f0dfa1e1c0e08179048605a41728ed682f31bf43cf8283055e05e40c1417b82f604347db417b821a0664056817b1d8e0a7c01882b1039a4a8c76c417b833202b41ed824311de1da43b2876724361e741a986fd053e05ec157410d815a066417240ad815a04340098f14821b02b40589123015a064c78a8199004e19d437e8543245a1dd46348c67030102b601880b1009a02b4007801300120fec7938db91a420bf44ea83ef1e520ee408640ad816246340188193004e1bf43ba840d021a064c01385430dfa1dd430f81e7033248bc0e381c500061c349168319009a01d433a864113ee07e4056831f03fb02cc10983110d5d02b6423803b06ee02b201dc0ed0075060615e824503022284917821504ba0822037c3ef00dd07e66dc801302b248b20c9c0b1009a00c47e182991f5a3b3c00981770bce0e741c9801d038a072c69d8dcd01661abc188831d0416084a07dc7c70fb609ba075ced3024e3b44769806725523b62058c2ff04420f6c07d80b1032607e41a9801301d610ac7b2415f8062057a075c03101d507e6058819580263c6a0c9c0b10026005c17f83db1e2e0d4c00b80131da200c438f928d1ec902c607d82ff04420f6c058835300562c443e487dd04de02bc069c031251a4552058c0fb05fe088402683db06a600c494680af190200ac37e879f16221f2403a80b104ae1bc417281950326034c6368f172262090c20083af242607e411d927527121104287847d052a4d22069c2e50326065401586fd0f3e1bc412b8c811e36090c11d82dd052a034c63e879503f9034e01580030e5610041d7927527120ccc06940b180563ebc7668fb50432090c20083af1a720f2c0588dca84db1c8c3ef40fb87b60d4c17f8031009a4a341cc812704da0e840078013001203ec1a58dbc874344ec20283a0873300c49468399002e004c7688f170e3e3ce21ccc031251a0e641e892a907aa009c3fc8fcf11da3b421ead2a90dfa0a0c3c381f10c8a47f21e8c40500624a341d0c28303e2474a1ccd13b06fe0e06033913286ff4aa48a743799e56079479742ff844201347e482ff06f200c4946826d06fe003c00980091b720d2c690437f804e0dee37f87c90fba09bc8cd437985fe08841fd8fc900624a34894919b004e0e0217fc04d1f92009c17f8127223e09b413d83b707ba35f4707834b87321f7a17fd16b22f2019c954919485334a347e34287824e3ef403392a91f8909be200938501ae0d5a110c3db06a60f6c018928d044245148f1871f1fc908a68978067228108861ed9182837f45c495481b9a2fe019c8b14167802e004c7994153802600246934143a55247f207dc013024e349207bc3cb26b5) (ReplayFast.packedGroup 6 0x23e7c7804d1f4102061a7800506a6045c047814f00421bf437a87750f0e4a4404080bf255206fc1b3816104520ffc09640bf826e02fc082898121124374086913e810300141a980c5026e00841a7808f041a09ac1eb810506422bdc4bd808107fe03741b0883107120e340bf81010092086c4c1831306360a2432682a9058618948c290bd04863d4a08bc217009a3be400a90a6808b0f6c1a98031000a15a42d08229027205840cd811703b60114055419b9d3a019c7534117822e49fc31c4161a352019c8ee41399f9a019c7f041178e6a058412a83ff136606340c78363008e01643f140ab815609fc08b83fb2131045e13b825e817f083413581b5020a0c844bd8969017e066c6bf4105a1fe460421d90b8811f11ec062808f1f823ec411b8fa0818b1cd4062910304b6439a062c04d217242f47c781fb020902fe14f825921b902c612d822481573a7400b8e5c80733b840098f9880171b141224005874a002c0028045076a076c01c4045892a123c0188af9161e0d9c946820a800b001401c80450113022469080091de9022600980b0808b048c1434005814a00e41438089008a18f40024045870a0bdc23a8139008a02fc191823126d62522044c00b0156022420a8039018a0e941a9823d022e0b0211ec0c5074a0d4c14a81178026001c6af81171aa902260058287015609ac1d280390112093c0a78353047a095c12d85410026420211ec23d0532013473042999c56004c72c423d826e26140de804d022e08f20decf11002641fa055c00b050e049c01c8123255610541d283530156079c0628137037a18f46b180131a6106f60008009000e3bfc77d81bd1df90a1e01c828711fe0a1c4838038852b0a5411b81171e310a5678780c71e0d0a1e01c825d8c7a097213fc27f002e0054764425d84ba005c00a8f0284ff3e2c0098ed084ef005c00a869e84bf091414f825d04b6089485580131e71097685780131e7909162079086818f101c096400b814212541d2800b06ce00c42b48b0f018e0f5c24783c48483004c79f400b874a02840b98039048218fc0054241865a363c0038f3e82e7125406c803102e62c3c1b385690443031c1e241db83b635620e0c017002a38a2095c85504fe07046dd400b8256005c0058d56825742540048d7a824700c415940c5818a34440098d0c818b00240038e28800b0014685800d1a61001600280071b8902261c2808906c6031409140bd8c7e46fa01cc039017a013473080390046088405e804d025612541208f930dfe101c0fd836f10460ada120c3a506a6008c02681370dea4a441228241213d0916011840707e509061d28353009a197408b908c847b09dc77f412b807202f4026812b1f2e013431e8f88825700e411080bd009a04ac01c80bd0442097c026836f0c7a427a095d0a30256433a116c04d2141088620a80bc83573ef40338fc4825707ec37840bd82563a5c110812b007206ac05e82278062279a095c221007204ac0ad4221814202f42b589e7074a017a104c63f22b1017e06c849506ce2c3c02f40bd817a038e0ad8fc8817b00e407180bd04123a5c0d5d0a1231a19e48cd40bd814212540188569017a095448440bd81c600e4013820903563a447498e5b1cf2073405e41ab8356465485082cf225106ae89181ab206d08260718039025718fc17290d5033247ea071c0a1092a0e9407182550cc21254018856906ce2c3c06340e38142036424a83d70072009c1d283a306ce0d941ff836901fe0d4c0a7813b24ea1efc26284cf08d211ac19c916f01c63a82060c3c922d9029e0d082ea80730e9401c80a7092a0ed4018928d0255029e0608039014e3a5c05384151f920e948cd83530d4644a2053c0a7030318f476040a7814e4aac052896104062ca431e821922b5029e20a80a5074a04ac23d80a70e6a095412d818f03ce2bdc203920682570d9c587843100860fb201cc0c100720e940508495138600c41b28b0f0ad2031c330865b04c6292a071c2511fa60b4c79f802112c204dc304879f157222da063c5310c0a10c203ec5450c7e01f2050c0a10f71030601c80c10ba2031c0198e6902be019c73740db8d5a057c87540c78182174406d8039018d036e24a802101b6205c0af8fa4818f031c01990f8818f1ab40af910e818304ac0608495018e036c37f87dd092a0e941b3835307fe2bcc88d40db8042036c57c8f9e818f04ac06380c1092a0d941b3836907fe038c01083410301038e37f92750f7e13149bc8b2e819318fc88d40398ae600e406480e304120884093806721290886954909c8413038c14380e3255223e409382090442019c88e420986fe038c9548e9301c64aa41d283530d4605ee20a919281c74aa447c812701c605ec71f8d351f223e2c00c86ac82f7038c95488f9024e08247f98111043205ec37e420981c6049c7e892a900ce3eca071d2a9024e038c86480672159038e10492a911f20e94093822106a6053c11380e32369089e9548eb881c70a7c95480210d4604dc071889b0dea4d6c17683a725220f041e5803101064a3404d82cb1c31088608882190dfa4c2c0108d188433073410ac7690f0e05c43108096841729bc23c821a84130dfc0938380840718f490140c984123e742b980392552049c10a83a50ae600e409392a904160324101821900ce39a449e90f68433)) (q (ReplayFast.packedGroup 6 0x140238495083a0d4c021857f0c062c3c12783d701b2076c4e1821b02360a442828049255203fc1ff806d00e2022c05a81dd05920c4418d862504ce0c7c082805b003a49d4084810b0b15019e0028047092a10741a980430afe180c587824f01b24aa4148821b0a0614142358049006215a41a7812300ce03ac0d58105010a1e7c04881410d390246149882701f10216397924b1ba5019e0918047092a010c06c92a90afe2c3c1eb81db043611ac1b2836913860ffc033808501aa024400d8d6b1aaa352447040918dfe26e43df8deb067243d2042c49507ae03640ed831f0156006c06d90e480cf010c95481df000a011c24a857f0c062c3c12780d907ae076c148821b0a06141423580310ad20d941b4893f01ea06b40a880df01860b64048829301f2079c12a8127025a006c09e823b1af6019c042413d8f3e1e6c3de921b0672070c6b9412d93860ffc37f86fd13ca1f743cf914f075208ec9b64127892a0f5c06c81db2552270c1ff831f02b2006c37f89e50fba29748a74123800a011c24a841d06a6010c2bf8603161e093c06c92a907ae076c4e1821b02360a44282846b00920d941b4806d00e2026c04580b5011a07741648625063e041400d86ff0006247c3df870d03220ce401e818b01da3c2a082c04701b24aa41a780eb1f2a090c0d54043800a011c24a836516a2270c3018105022e123425f8042822f00c42b4849506ca00cc5308a73097e0d7c2344105808e00144e1849516a2180c247810500861232088cdcd0c7e3752021c3c5008619ca082c0470202123c0188569092a0f14349807b000a011c4e1848f046a1254587821b0a0a180c08d8939009200c42b485a102460ffc20e8353049e04ac3128159020a0134086813d1f29043652e83250751041601885690b42048c05590e500ce43aa080c0051386123c11a80310ad212545878b510c0624fc4d8810106360414339848c820b168410d86b50a0a046c12783c512721a4c1ae410184ca069c0c640d59ace37a480c8f070232035207bcd3d1fa63ebc7bb8dcf1da2007426782a524b903d6100819f031502fe00e8d3481630a8414f8f8281573c44121907e808f011c05880ab014102c605080470af2013459440ab845a43b2035c20504d1011e0358047014a3f22035c005055a0282023c0a1008e049c955806b024602ac058918f232e361c3c690a28163080c2668dab0f1a2ca2055c63d214236148ca878d2319011e02380a0813f0a040d3408f8dde3592040cd891c0e006c07b407da6f6088a03cc01b1ae1011e01885690b420204023807900f9020e12188e08103020489a806722a1020604080670c7a4492035c06b22b5020631e911c80fb47a48698111240501e631e90a1230604448ca406b8c7a44a2023d1c10c7a45aa022c63f1fa5010e18986da803318f48c140058086006400282ef008e0f8c0b2807c800b00640028eaa8033010c0228019000a42ea00cc043008a0062023c14705de0f8c0b283df029207cc035401980320014021817323d100660218019008b051c177836506ce10640c340198c86001400c8045082a028200cc043006200141a982b31b2e054c8a2801900be460a022c63d2301010e002804303c201148b181e100ce00c44f3917e808b18fc02181e1000a00c494691af00ce279c8f04043808601140238079212a00c40338063213901e603c91690062019c031919280f3001401880791d16019c0318e9280f300c403c80811f7a019c0318fc481030fec010808100ce00841fd8031010607dc48a84250c7613e444881c502fa00d481f85a313a20f9424a81f28107250c2b44081a23a0b4c2124079806245bc03387970ad1011e0238043008a18fc0188fd300ce018c7fb4047808a010c023863f00623a8403380631d75011e02280430c7e008402390d12162405c782801500be424a023c031008e46fc033920100c7168c2b4404780620084023801700ce15a42d1817d084a454a02fc29f0849011e8268f3f002618f48e289c307fe18e489b4043808a0014021804722c6439c8c391811d1e426400b86790c7645f402f9184808f232405580470042059c379876f0c7e441435091e6808f18fc85f4043800a011c040804506a6010c85c90991f1e200c72e80f52111010e0228031008e010c24a805f079a270c587856900f20882021c0050162060c002807d01620d4c0a78251010202fc047836506ce2c3c1b483ff14de0d0c2188043025e14343a586e1004204dc03184f715ee000c37e86f50de6019c99e87bf03ce1d843c392910e662cbc0c5809f010612740c8893b088a0c0c477822f11f503161508424816307248c34047808a001402388c91f81011e0228353000a02fc1b28367161e0ffc218804307f2011a055c63f1d59011e05580b100fa0da4010806315ee1bf446e81e70ed20f040c58191008e155c91f40bf800a11ec24a808f811e02c2031d1a9235a46bc031912e816342e484c90bd100639740589088811f01f4010808f0e6a1bf412a8787031e079c04f91870362448204fc25b23ca47b48a382a31301023e00b809f22c501161ed8045000a0d4c01880810ad2168409c8161033608a4010891503ee055414184f9213102064918e09001e429a022c00507b60d4c0228117011e113c040849502be0d9c0b0867b04510206002844f0102) (ReplayFast.packedGroup 6 0x449c15f9192814f0284018928d000e00641d283530292076c09d92a90c7a029c6cf8d471b1a08e46d440a7803e1bcc38780ab1ff23d9c8de80a723ed02ae200805d015504ee0ed80070c7a052c09d913322ae01746bc414ba36e47fc02e8da282930524954863d099a02946d589551ed505261d2835300624a3431e814f029604ec8ff81491b45053e00980091a61052e8ab8d790293007c0234147839a00b40bb8401270a48ec4e787d305360a5c0f381eb0ec2204c506817102ea294c2db8275191a1eb20a0c01f06ea0d5a09ec63d1e7a0b9c706413b839a239406c8243003e34c209cc401003904d6703810d22dd04c6152833d056104b60048d3281fb18849164019803203f48c1801901fa108a093c00f002636fa07ec5a301fa028426f808b25520ec4095812709be24d41ff8005231a3f248b581e322f1049e09580050c7a043c05284cd024e4702031c03100c503f604c8005000e03f40039096803304b400c91e8825b001404c80a10b52137c10e83bf15fe107c1f5855305e1049e01488da824745ec34b8fca823b1bf445e411b9f82011c7e3411787920482089c029008d04460c885c4821b0a2c1e5892e821707140eb81d904ca3282084c0291235041e34b8218803b003c00e41058b4a1b4c97882328203275c3ed88bc81ff1bf410c40e18352038401740f9931647d207bc02924e903d626785cf078203aa03cc013080200a403c40cd80521a5c27c876903ce49bc572401b94920954066801b026a09e493a40eb854a1ce4195811281bf003c0098dc681b7004c4764099840e292421085a7013227c416d40d9a4da2052025c1a70095035631f91d6819b006c076824b2675032607987690575030e00b8240817f072c10f40bb83961ce205cc36d023902d66c387e922d9016e32381af141a016c142839b0b2d02ae4c591b2811f0f040a5408d800a42ca045c5a903760592025c04b0262037a042c0290dfd00de42790a0802b253c15c80a9065210ca003c007006e02348668031010a00547c488ff0052102c37f90990fba10044eb92a321390216018800b1f0e00a420590890dfe1f749c2856907921684845401580622ca40458029010a0a7c38f86770816023c00a812b03b6085c0e08ef901224a8c77d8efd06d6041a047c29f0cee1c7c01480310a6e0a0c37f86f303ce1f74387808f080201744eb81e320fe4a8c6ae8a0d2181023e0188ef920f23974951893f216e062c19d81cf0322026c6f1803b0166356a045c0311ee209fc14f808b1f0a4a8c2b48f910b523e3c200805d079234d4498875f247638fc0f381cf127e084c6e4408588160d4a040c4010c7a00a429b82830dfe278493a9389137207d4411849f0902131c22085b308e500de00390cd215a23ac0408f89214a3bd480388ff005202ec4d386770dfe41d44f286f30dfa396c3ee881103ce1c3c3c38037213218ec851893f030a062c19d85a30322026c84e81ff00760f4c84d8d570122377a040c081002a0cd2040c7250c7e190c6228c491f32405c04280811e0a00a414186ff127e1a5c37981e703ea07ac3df88110f3e1c3c0c5818f067606440cf825504ca026c15782b5007608fc999808f107a0dac16686650b05024605981af035a2112046c0072159022e0158354810b429480b8e65004a017a040d0830056420c1aa901680b7191c1428a0d035e2a2c2cd859d017215ac4d74033804a00ca003d0cd000e4282023c6ff0f921f741374007a11e016c1a98081000e1b7c14f8401006203ec03c8787102a26040e181c503ce3c0404281fd1cc1001e0238401006201e478080071ac102160068de48103016c85d407993722c949c4407187c20872036c3e100ae06da033c3e300ca015c18682fd24ca2bd425c815c80930034024405ba1420f6c4274049a4da0922023c01f005234d2021c3e10ade0b8c0fc834c806710249c4401d84321f6c52e4005808e001424a8033083a007401fc0a3230500ce0238495000a2c3c01885690b42107400e905906ca0da41a7803301b215fc1eb81bf045204e410d81db1b2e11ac00d86ff0dfa1efc3c38339102a469c0e690a68067011c24a8005006215a42d0841d003a41645a88033022e08a40dc813902c2040438f9100803b010c0028047092a0d944e18b51003a12342c983d701b20da41ff841d06a600fc024811100b63e9c07b815b019a3e2202dc18b03ce056c7e589f31f59012601f8005008e125420e835300860f5c06c81db06ca270c5a8801d091a16342c980310ad216ac2bf80ff0c060a441ff804900b604ec01387dd24ea1bf457983a9098a1e1c1e084690a0617840e28067102a4572024c1db06ca0da4301893f031605440f3804900ce133c4f9807924e9019e040916e8093093c0ed82510c7e01242e582d31006033401a4049863e05a400d8283212500fe00e80e3000a011c4e18043092a2d4400e848d0cda0d942c9841d006215a42d5860305220fc40248353049e0f5c06c81db04a20da41ff805b0276009c3ee927500062bcc262870d08d21414036809b0116189418f803f007a065c0768f0480b743b400e80c8809324fc07a818b01be02342d8401d808e12540028b0f008615fc10d846b25520f5c06c836506d2270c1ff841d03b6019c026801d00921bfc09d80be80931f743df810d0672378200ec06702ee))) (q (q (ReplayFast.packedGroup 6 0xfbc19b884b01121bf437a80470f0e1d0c8cf84cf01d500e67018dcd00f236e201ac007001a00640c28001006a0fec01e8039000200640c2807b00521e5c49f86f30e1e019c2d183531e4a22440f3818b0676084c0c8809b007635fa033c0292072459c44881e70316084c0c88072807b0fec01e80670052073408e937f058a45ba033c1cd07f63dd47e58fbd054a047465082fb1096098c088403d9bf60e3c6e64035806a00e40339182807337fc2d18e00806b16b40e685ab00ce37346dc80350052004c9bf400d806200040028055007204ac034924d0132279c0c88353001a04c401e406980aa0614003807500d20e94035806f06a600a400540698f2e01ec014834702fa0a942d1903480730154018800100da0e941a98039249a279c0c8800d065e01a4041403980aa001c00780830052011c01c40839d9e3f2c26780be80db0154018800100da493404c89e703223c948c3909906a6004c098406d830a000400380750f2e01ec014834702fa0a94036903480f73f042d18fc480eb001c00780550b5a077c06681cb00aa09447ba8ecf1f960a9408c80bf0cfa243c0998a3a80e73ca46c0836d25dd01be09a8401233d01ae7e38fbd00de3732028c05101fd01a670080c91e5100f68cc8123043100368528ddf1f12427401481cf1dea00344d3937e8073467c701800b854a0d1a000c0390776001c0af8001007a3edc034800b010a1f243ee87bf22aa00a4001840124264e2493a847b06d21314234846b229e13cc0358a5d04da37c2034c19507763edc014804b808e455201ec00100d200e2000c01900720eec1ed815f06a6001c49f829f00e6000401e8075002e004c09581db1e723cdc4d880b30802073402585b1078248ea03ac29f00520d1c49f81070d2e0a0c3b481e7031606444778f371ebe370402e82131a5500f61dd815f005200f40098f6501f625cc7b0403d8052057c083804723f9000603983db06a60a7c1dd815f127e000413f803d00ea007c03d8d431fe226c410980b30802079c02582f50b6101d614180d90dfa079c0e68769031625f476c40018776057c03a8001003e00f47f9807b853e073447282fb1942090c0c882630b8a347203ac43d01b2011c0e68ff080e70f6c1a9829f0776057c49f8fe500520d1c03980750026054c7a78f4d136202cc04881cd0c8a012c7a5877f0c3215f42d84075805214dc1418697039a079c3b48f4d12fa062a039c12702ae14da037c401021900f601e88150efe1d847f988731db901ae39587b709e63c5c6b9824301a101a61ed9144807b072c0e68dd08073006401b8031007a081c524924d0132279c12a81910c7e00e478f8fbb0026090c014922c80730d4c49f829f007200a41a380691b8e3d8c109812d020d01a600982430d2e1e7c11d40399fee00e417d403d8c7e457400c803704a200f4034863f06a63ffc014806b018600a449f869705061da40f3818b0426064404988ef1ed234cc02e8f3e80d70a7c1a3812b1b8e0a0c12180fc80d318fc1a9829f030a16ac018893f1ffe00a41a3806b05fa04fc1f7833711c601a4127816908c6232c2e58a8d01ba01ec544865b04c6068c4cf806e80d7037c71080471c2500f631f8019006e06142d1806b0106025c0618029030a168c035893f00ea00f410981e705060eaa01ec055005200f48dc8f631b4a090c1b68073267900f601481cd01b23bbc826803d0759025e014812b012d020e7fb827f010501ae31f806701be0294014810900d63774053c1cd01b1029606f8ff7010702c40418ee0812736648d78f5506da024a04bc6fd0ed21e1c04b91371bf23c7c8a9824303a1025e035895910e63cfa049c0e511dd00f61b681cd0052090c43987630ed21d9490e870f0e5e1ef440686570b6e03b43f480d11432033c1ac803d0872145c236846f05a24c6a035cf63051a387a00cc005003245e4002810f00330284018928d000e01ac00c805b80263cb200cc0a100624a3403580a7000e006402d92a9012e024c04287c9016a00a420081e52712463c1b5916c81270e940028fc71f863ef409083cb078237344ea80b30a921eac0494097814200c4946806b00323f24014837a80b701ac05380a100624a340038019074a0d4c02d8097014a02143e487dd015602d68ce91692316120c35340ab83ca4e140609196814b3f1c7e28fad1f7a0f240a34097814200c4946800700d6029c00c83a506a63f2401480850d2e000c02387c90f0e1c448ce8f2b2326449c41b809704460ffc0f392311c0501ae0508031251a001c00c80b904ba00640508031251a001c05380b9074a0d4c03592a90c7a481c31e8401014a00a44f0938924ea11ec1b484c508d209b423580e70c7a042409e81e31c2d01ae00c80a100624a3400380a701720e941a9805b0c7a02ac34b8769016a18f405586970f0e00a420089e1271249d423d8369098a11a4136806b01cf1fcc89a8351229901ae31e86450212387202dca0d0c8e016c03540b98172004c13e40b980624a3431e80a50226481a05ad1571ece21cc8ff40ab9fea3ee44768ede814f0284018928d000e0064053884b01121bcc90e80ab016a361c6c181e51a7502d605a919d1f8e02e48b440b58802017490980b509063ef2055c84b0de61c3c90e8031251a0e9408d804706f246746c184830eee039c8c582552552) (ReplayFast.packedGroup 6 0xec01e804b0062013c8f0825306d20dac0e391f2809f4a34012828f00fe0dac1a9914f0506017c0f38a0d23dd012e01e800d0c7e102c902403d8076003401e80250dfe1f740298899117a451201ec03b001a18fc44c803d117a457201ec02507b100ee01c91b5001a00e401d88990f0e0d4c3229132807700e40068067004a0194354863f017a412c02f9136807300ec74b803d12ae0034004803d00760d3c027804b00724602027c2e3013a013a01ec03b001a00f40259182807b0034033800d001200ec01e8055813a0f8c018830106920d3402b821d05fa0be42318af505d2028201ec8990f0e44a419e930f233500ee006803d0076255c75c8e85020e394201dc03d0076003475e8695008d00ee01e8009001a0d3c31f8055013a0b8c2b7804f0075015601e8e851ca63ae42df88e4807b003401e804b9262035c129403d807a255c01e800d00ce0d4c44c8787010e451201ec00d001202741a7803d05c6013c1a980250095013e038887104c20f8407089ad0a061af40f4831d062900f60068025007a0d4c025d14500be478a01ec63f004a00f4034902c807b009401e9155014e47f201ec02500be102c8ae403ba5463ab201ac3c1019500260048089001240f40048e97006a012c004800d007621043ee803d230600848d187c900aa013c1dd919a80ab100c3ee89d722d500f642087dd1afe35ec201802113ae36240af8d80807700d40258009001a015401d803c80db45fc010919880ab21043ee80251afe00846c4831725561a946c0403580123a5c0258009001a00d40368d85004a0d3c42088990f921e1c02a804f00de01cc8ca85a30ad627441d883e70a4a01d40e281d90e7201dc20d919e80eb15ac2ef8247082501ce3e4834f00e627441ff814080e7459c8c991890b4e236a037c4df00620ec49469192809f00941a78409084a013c0a0843705a5015644c878708160152036c00d009601ae0e68899042900d600680250096002401a806b0ac64652035c8990f0e1da40e692bd261e1ce48c6919b0856468a01ac035039a158c6c040559c0a02ec8d1404b801244a201ec8410fba460c8cd84030042262c8d1842b231900ee0068039804a011c8c14035862e48a2004c0350012004c6974035806a394c01a800d00763a1401c829f0dfe1bd47558d1b1022486c32283471d7200f475992a9022900f61b881a11316247c08f8580807700d4006803b007a346c06583c1043a045201ecd1b003e1bd474f921b0c8a158c75c403b806a3a1201cc01f1a3500d6006803d06a622643c380250dfe1f743e4804b00be191401a83310076028c2018021007100ee01d8403082a369c0a180f8807710548f140358096009402f88990f3e1bfc3ee8035048600ea025c0250dfe012c3ee91451aee008402e80d322b9012e01286ff0fba00948a291331aee100c010898b22ba452c215804a807b015401e800d00d6354406583c1043a2402035d04b00ce0094034c6f5243641b4062930f20e201c41c84055a05a00f600680251132015402f8069007a019c06583c1043a1e1c322863f00c6480201ec8990f0e1914012805f00ce00f48dd4069913200943cf8317007501560068d7700aa032c1e0821d00ce009437f87c9009e082202ac00d226601548aa80678b4e061202ac4091316452c2b686a900a318fc8ae404f88121fa201dc03b03ce0a0a01ec56323f900ee1578189245900e68e187e91b5900d67b28f511a5e100c010898b1eda2144946402188062bca006c005001a45e200ec63f1e910036006801b800a0352006c00d0036001484b400d882a001400d800d1d1a00748b0802122e2005c8bb90330d463efa010c01b000a0074746800d004245d426f83b11bfa10540e59161002e45dc48a8fbe8043458400b80311f7e4a3449e9176803b001400d801d255645d200ec005003600347468f2304f6004c35280211f7d006e00290b3000a3a8c1ed8005001a10541a9829f003600d4954801d03ee031c4c08ed30f0e1e14009824303661e7402782af0612364201ac41500624a8c00e8407018e3f5c1858fd8803b3d1406d91cc8037471c4c08f411faa1e1c0098960803300c450083e302c60ef2006c00522750006000800d07b60eec0038019224e44840af8f151f5a449400980850052011c3ee911d07924e1200cc019001a0eec0038675000224fc321801b0062057c00e803500720fec009808912220bf47958f290122084c4ea84011e4e079c04740398052021437e87c90fba08648c98c911926011c909938522ce11f424083c70786177201ac93f1f8e3b3c7e28dcd0802004c0e6821919421f6c37e82630752212c2e283c1013d0076007801d006a03cc10c9194806b3cac09c8f28803b3f1c2008055003a01ac9558fc4803700341ed80012305003600680012251003600c8031000224fc0068035040e49344f3833b0322026c00d80390426212c04486fd0de608643878fc51e5200ec6c040399b9a38040148050803702641a98207003224fc8528f891dea42646ef84cf0426022400d8d56806b003400c8185000224fc0038035074a0d4c2d5803907f600f40338029010a1bf437a87dd0f0e1d0c07a916f233e01749c2810b06b63622033cfc71f963ef4200805d13e60e1c69d403d9c06381c6e68401099e03da01cc3a506a6001c018803905fa)) (q (ReplayFast.packedGroup 6 0x460158007069e005c018863f00224a347cc40118c7e01341c180370021008600b80311f3600947b98ecb048623944f38fa4800f00040068007002e0054015804d0dfa18fc3c38fbb1ff620141a940198032005e00b8001004100667db8019004600541a980250c8a1dfc2a78edc804b3e140008024803300647f9402382ee005c7ca804d02b5006600c801f800a3f6a00cc00102be005400b88c90002005c0008019000e057c006863f00623fec770801300a1006620a815b0bce00c402a401780323e7200ac017002a038a00bc0170062007c3548f82803f0e7c00bc017003e00860028fbe803f00c431f80050d523f7200bc017005600047d34017803e005c31f83db00023eaa00fc01700023e7200bc0170033003c7d6401787b600c4022863f25763e647fd801706aa3eea005c00b2109005604585a900320592006d07f0007000c88a800d0b3e00140c290fc801b001487e910f203a43840e68fa721da438401685368007001487e8003003e41fc00a90f9001a008488040158006001487e805d002a440401a911a8007001487e90e1203a41fc6b7803321f2005c01d8ded1f4e040c0148e7300061d848768f1101b2008c477403b9f4e438483f81cb006643e400b800521fa407429b90ec8067001487e907f001a44040198020806b00d410e400d9e22064c870800d0b5201c404580191ce6077c02f901d025e37b47d381a5026e0464473400d8066003488d910f203a0a940de937f039a41fa019c00521fa00a47d340158c7e43b2006c957002a168c1f0819302520ae405480f1001a00ca01bc1cd01b2002a006c395001900ce1f08475068900be026908e805b004c788402180423c42007c005001745e4004c02f001e00b4005804d074a005c0158f2d006600240f783ab0be20ff44f281cd03320a94092918d0f2e4a9a019c01700561bf400187750f0e01046c2805b2336265c0119258801700b40268e0500560eac00591a2805f00b4026803f001e005c01583ab005e1bf458886f50f0e1f743a180f5234500be016804d075600fc0078e05006e0f2c01885e700aa010a016c02f000d008e0e28191002e14ec1828434801f003c01c804d0095003e8bc802d001e00cc01c804d004615bc02c8014804707bc011803903aa13e48ca8d851c0a074c1938199231900ce0168039006615bc01c804d007e015404a91a2806707bc0269195007e07340e98403082206642858d8506fa4632016c00f00720134004400f801e00b41ed804a805b013c1ed8033007600c40238057005a018a019c03100ae013c8cd81f10066014c27c8e04805b00cc27c81f12335003e007804d082a00ca007c00f005a458c8b0916f012a45a2016c00f005a15bc02483ef05fa2754016856f233607c4044804713ca00fc028814c80930d4c70280378066011c1a384f9054a07c48cf402d8b564bc40199195231a0ee48cd400f805a012c0078037009200c41a982fd13aa0f04021d195007e073402191a2809300dc8ca838b1b09003e007802d92ae012a007c04700c200b41a98063006e003c1a382a5029a05f401f80491e61018e128824f03be377c0ac83b3067a2872030c061006e0b846c240619bbe05641db8d0880bf0aac139405b8b4e10843c74049879e012202cc5e700a9015e932847503260f8c0ae8af5060e02dc0a2405593ce466a024c1cf0be200ac588807d000601249bf88190e2207b460085b900c217bc1638211054e1e8c3904053805634fa028c401075e0f044e5404b90a645aa023c02b004e3efa021c2a5099e2c7201ec051225100360068a4f063a1af201dc5a30085002608a8e96800300040044039800a00bc019c007216500be00290b3077600da012c0051f1900860098046802b001400a40119fee1a047f7400d805e0ca40704009801a002401b400d801a00241dd80068013002400880131c790026004805b0021002600880090026005c79d400980120044009800d0042100c31e863f06a63db47b58edd2556009478d810503ce03a2012cf1b1eca0a7c33b8edc80430024056801080130044009801700120f6c010863f1e7d008602a800f04e100460108e970022008408a4011882a0044010800d00723a2c2058e8f069e296c73c810102be3a4a008c415004200e4004800d1d3e00941a9818102be19d4019803b035e191c50681ad00b200443d0403b807600f47588bc717963abc0408e4a807b00f475b82391c9900f61e480ee807739fc74181171d0100ce73e8ea712963922012c40b00190086006803b0042167c0c2402180ae00f401d800d004a00241a7805f14b60d4c37f87dd009606bc3238a0d255215ac179820f045616641b48033233e00848c0404b804a1bcc93486ff0fba1f24025807f06d6462c029917c80bf168c0c24057807a00e48b4800d007a00e48188409223a18e47de403d8076089c01e803b001a009401c800900ae094c1b481c706a6018c1b591f500be452a031d13300be46ea02bc63f00624a8c8f5404f80624aea01ec063007700ec00680250072002402786ff0de61f74934803d224a45fc1a9806d02f6014e0fb824d084900f601286ff0fba00f4029811d2241013e027916700ae019c8c94057804a1bfc3e48409053a01fc8c48369038d013e01e8025023a44a2025d127053a448a01ec06b223900ee004800d0c7e) (q (ReplayFast.packedGroup 3 0xc8474007800218fc026915d00070004002800700120134001801c80130234003c0031e0200040038257001202bc00682af0f321e6c3b7921b24b605ac40a400d84ae05bc0b68815242a4d9a004c001009a0674001c001000e095c0138039009a004c121817912010006001808d00020032001c005001a000489d800d000200147a3800d0062005c9518003000215a4004801506a60014009824311ca473a00bc00d0002006c0014015800a168c3549057227a3d2406d91d0801318fc001c00522f200240008002801300140048011809a00f2003c01f003209fc0038001002e008400a8011005e0cfa00ac01506a5) (ReplayFast.packedGroup 0 0x4001800f000a00440054003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33470 : (runProg 6 (evenMask 217) (s33470,get4 s33470 0) p33470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [63] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h58 h67 h73 h82 h85 h89 h105 h115 h122
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u105 (R u73 (R u65 Z441 65) 73) 105)
  have u75 := (R u105 (R u73 (R u65 Z447 65) 73) 105)
  have u77 := (R u105 (R u73 (R u65 Z450 65) 73) 105)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s33470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R Z7397 u75 75),(R u1 Z3 1)⟩,⟨Z1180,Z5409,Z7845,Z1180⟩,⟨Z1989,(R (R (R Z6284 u58 58) u75 75) u122 122),Z1989,Z1989⟩,⟨Z2822,(R Z6987 u89 89),Z2822,Z2822⟩⟩,⟨⟨(R Z321 u5 5),Z4800,(R Z7499 u82 82),(R Z321 u5 5)⟩,⟨(R u96 Z1444 96),Z5581,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2207,(R (R (R Z6481 u58 58) u85 85) u122 122),Z2207,Z2207⟩,⟨Z3115,(R Z7113 u85 85),Z3115,Z3115⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5071,(R (R Z7609 u58 58) u122 122),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1628 32),Z5810,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R (R Z6704 u58 58) u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3328,(R (R (R (R Z7212 u58 58) u74 74) u82 82) u122 122),Z3328,Z3328⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5230,(R Z7708 u89 89),(R (R Z959 u17 17) u51 51)⟩,⟨Z1846,(R Z6042 u77 77),Z1846,Z1846⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6834 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3519,(R (R (R (R Z7304 u58 58) u75 75) u77 77) u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R (R Z7424 u77 77) u85 85),(R u1 Z99 1)⟩,⟨(R u32 Z1219 32),Z5434,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2019,(R Z6352 u82 82),Z2019,Z2019⟩,⟨Z2853,Z7033,Z2853,Z2853⟩⟩,⟨⟨Z357,Z4882,(R (R (R (R Z7519 u58 58) u82 82) u89 89) u122 122),Z357⟩,⟨Z1484,Z5630,Z1484,Z1484⟩,⟨(R u48 Z2248 48),(R Z6528 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3157 u121 121),Z7136,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z680,Z5107,(R (R Z7635 u85 85) u89 89),Z680⟩,⟨(R u96 Z1651 96),Z5862,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,(R (R Z7238 u74 74) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z1005,Z5265,(R (R (R Z7730 u58 58) u89 89) u122 122),Z1005⟩,⟨Z1869,Z6088,Z1869,Z1869⟩,⟨(R u113 Z2712 113),(R (R Z6875 u58 58) u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3572,(R Z7324 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z165,Z3862,(R Z7444 u77 77),Z165⟩,⟨Z1312,Z5467,Z1312,Z1312⟩,⟨(R u48 Z2041 48),(R (R (R Z6392 u58 58) u82 82) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R u57 (R Z2916 u41 41) 57) u58 58),(R Z7055 u75 75),(R (R u57 (R Z2916 u41 41) 57) u58 58),(R (R u57 (R Z2916 u41 41) 57) u58 58)⟩⟩,⟨⟨Z404,Z4948,(R Z7552 u82 82),Z404⟩,⟨(R u32 Z1532 32),Z5721,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z6588,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3210 u122 122),(R (R Z7170 u58 58) u122 122),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z740,Z5143,(R Z7662 u85 85),Z740⟩,⟨Z1752,(R (R Z5943 u58 58) u122 122),Z1752,Z1752⟩,⟨(R u48 Z2465 48),(R Z6771 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3439,(R Z7257 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5306,(R (R Z7766 u58 58) u122 122),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨Z2764,(R Z6912 u74 74),Z2764,Z2764⟩,⟨Z3642,(R (R Z7345 u75 75) u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3884,(R (R (R Z7476 u58 58) u77 77) u122 122),(R Z272 u5 5)⟩,⟨Z1383,Z5534,Z1383,Z1383⟩,⟨(R u105 Z2110 105),Z6444,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R (R Z7092 u58 58) u82 82) u122 122),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z531,Z5053,(R (R (R Z7575 u58 58) u85 85) u122 122),Z531⟩,⟨(R u32 Z1576 32),Z5753,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2345 u77 77),(R (R Z6664 u58 58) u122 122),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7187 u74 74) u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5185,(R Z7688 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5996,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2484 112),(R (R (R Z6803 u58 58) u82 82) u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3488,(R (R (R Z7284 u58 58) u74 74) u122 122),Z3488,Z3488⟩⟩,⟨⟨(R Z1145 u85 85),Z5359,Z7811,(R Z1145 u85 85)⟩,⟨Z1956,(R (R Z6178 u74 74) u82 82),Z1956,Z1956⟩,⟨Z2784,(R Z6949 u82 82),Z2784,Z2784⟩,⟨Z3675,(R Z7372 u75 75),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3763,(R (R Z7401 u77 77) u82 82),(R u1 Z38 1)⟩,⟨(R Z1195 u85 85),Z5413,Z7851,(R Z1195 u85 85)⟩,⟨Z1996,(R (R Z6304 u77 77) u85 85),Z1996,Z1996⟩,⟨Z2829,Z6993,Z2829,Z2829⟩⟩,⟨⟨Z334,Z4807,(R (R Z7504 u82 82) u85 85),Z334⟩,⟨(R u96 Z1451 96),Z5587,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2214,(R Z6492 u85 85),Z2214,Z2214⟩,⟨(R u57 Z3124 57),(R Z7117 u85 85),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z622,Z5083,(R (R Z7620 u58 58) u122 122),Z622⟩,⟨(R u32 Z1636 32),Z5816,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),(R Z6720 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3337,(R (R Z7216 u74 74) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5238,(R Z7718 u89 89),(R (R Z984 u81 81) u115 115)⟩,⟨Z1851,(R Z6054 u85 85),Z1851,Z1851⟩,⟨Z2668,(R Z6838 u89 89),Z2668,Z2668⟩,⟨Z3525,(R (R (R Z7309 u75 75) u82 82) u89 89),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R (R Z7429 u77 77) u85 85),(R u1 Z103 1)⟩,⟨(R u96 Z1235 96),Z5438,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2023,(R Z6362 u82 82),Z2023,Z2023⟩,⟨Z2866,(R (R Z7039 u74 74) u82 82),Z2866,Z2866⟩⟩,⟨⟨Z374,Z4906,(R Z7526 u82 82),Z374⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5643,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2255 48),Z6548,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3180 u58 58),Z7148,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z697,Z5119,(R (R (R (R Z7640 u58 58) u85 85) u89 89) u122 122),Z697⟩,⟨(R u96 Z1655 96),Z5866,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),(R Z6758 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3399,(R (R Z7243 u74 74) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z1022,Z5277,Z7744,Z1022⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6100,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z6879,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3614,(R Z7330 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z187,Z3868,(R Z7449 u77 77),Z187⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5473,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2048 48),(R Z6399 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,(R Z7060 u75 75),Z3005,Z3005⟩⟩,⟨⟨Z472,Z4971,(R (R (R Z7558 u58 58) u82 82) u122 122),Z472⟩,⟨(R u96 Z1547 96),Z5728,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2305,Z6598,Z2305,Z2305⟩,⟨Z3225,(R (R (R Z7174 u74 74) u75 75) u82 82),Z3225,Z3225⟩⟩,⟨⟨Z748,Z5147,(R Z7674 u85 85),Z748⟩,⟨(R (R Z1761 u66 66) u97 97),Z5958,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),(R Z6780 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3451,(R Z7264 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z1099,Z5330,(R (R Z7773 u58 58) u122 122),Z1099⟩,⟨Z1930,Z6146,Z1930,Z1930⟩,⟨Z2771,(R (R Z6918 u75 75) u82 82),Z2771,Z2771⟩,⟨Z3651,(R (R (R (R Z7350 u58 58) u75 75) u89 89) u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z293,Z4742,(R Z7481 u77 77),Z293⟩,⟨(R (R Z1409 u75 75) u89 89),Z5547,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z6451 u85 85) u89 89),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z3078 u58 58),Z7097,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z538 u9 9),Z5059,(R Z7582 u89 89),(R Z538 u9 9)⟩,⟨(R u32 Z1582 32),Z5764,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),Z6676,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7194 u74 74) u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z894,Z5194,(R Z7693 u89 89),Z894⟩,⟨Z1818,Z6012,Z1818,Z1818⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R Z6807 u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩,⟨Z3495,(R Z7289 u74 74),Z3495,Z3495⟩⟩,⟨⟨Z1151,Z5372,(R (R Z7815 u58 58) u122 122),Z1151⟩,⟨Z1962,(R (R (R Z6221 u58 58) u74 74) u122 122),Z1962,Z1962⟩,⟨Z2795,(R Z6959 u85 85),Z2795,Z2795⟩,⟨Z3684,(R Z7376 u75 75),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3800,(R (R Z7407 u77 77) u82 82),(R u1 Z42 1)⟩,⟨Z1199,Z5418,Z1199,Z1199⟩,⟨Z2004,(R Z6319 u77 77),Z2004,Z2004⟩,⟨(R Z2836 u115 115),Z7011,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4817,(R (R Z7510 u82 82) u85 85),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),Z5617,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2226 105),(R Z6513 u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3145,(R Z7122 u89 89),Z3145,Z3145⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5093,Z7625,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),Z5832,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),(R Z6734 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3372,(R (R (R Z7224 u58 58) u74 74) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z989,Z5253,(R Z7722 u89 89),Z989⟩,⟨Z1856,Z6064,Z1856,Z1856⟩,⟨Z2673,Z6851,Z2673,Z2673⟩,⟨Z3534,(R (R Z7315 u75 75) u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z152,Z3833,(R (R Z7434 u77 77) u89 89),Z152⟩,⟨(R u96 Z1244 96),Z5442,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2027,(R Z6370 u82 82),Z2027,Z2027⟩,⟨Z2887,(R Z7043 u74 74),Z2887,Z2887⟩⟩,⟨⟨Z379,Z4915,(R Z7530 u82 82),Z379⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5652,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z6560 u58 58) u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3192,Z7159,Z3192,Z3192⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5127,(R Z7648 u85 85),(R (R Z720 u74 74) u77 77)⟩,⟨Z1712,Z5870,Z1712,Z1712⟩,⟨(R u112 Z2435 112),(R Z6762 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3420,(R (R Z7247 u74 74) u89 89),Z3420,Z3420⟩⟩,⟨⟨(R Z1036 u82 82),Z5287,(R (R Z7756 u58 58) u122 122),(R Z1036 u82 82)⟩,⟨Z1900,(R Z6110 u77 77),Z1900,Z1900⟩,⟨Z2749,(R (R Z6898 u58 58) u122 122),Z2749,Z2749⟩,⟨Z3618,(R (R Z7335 u75 75) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3876,(R Z7456 u77 77),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),Z5483,(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2064 112),(R Z6405 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3018,(R (R (R Z7065 u58 58) u75 75) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R Z483 u9 9),Z4984,(R Z7563 u82 82),(R Z483 u9 9)⟩,⟨(R u96 Z1558 96),Z5743,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2317 u41 41),Z6612,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3236,(R (R Z7178 u74 74) u75 75),Z3236,Z3236⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5163,(R Z7680 u85 85),(R (R Z773 u75 75) u77 77)⟩,⟨Z1770,(R Z5964 u74 74),Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R (R (R Z6790 u58 58) u77 77) u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3456,(R (R (R Z7269 u58 58) u74 74) u122 122),Z3456,Z3456⟩⟩,⟨⟨Z1114,Z5336,Z7790,Z1114⟩,⟨Z1943,Z6152,Z1943,Z1943⟩,⟨Z2776,(R Z6927 u75 75),Z2776,Z2776⟩,⟨Z3660,(R (R (R Z7359 u58 58) u75 75) u122 122),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4760,(R (R (R Z7487 u58 58) u77 77) u122 122),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z5558,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2158 u41 41),(R Z6458 u85 85),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3103,Z7103,Z3103,Z3103⟩⟩,⟨⟨Z573,Z5063,(R Z7587 u89 89),Z573⟩,⟨(R u96 Z1602 96),Z5784,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),Z6686,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,(R (R Z7202 u74 74) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5209,(R Z7697 u89 89),(R (R Z906 u17 17) u50 50)⟩,⟨Z1828,(R (R Z6020 u58 58) u122 122),Z1828,Z1828⟩,⟨(R (R Z2574 u82 82) u122 122),(R (R Z6818 u85 85) u89 89),(R (R Z2574 u82 82) u122 122),(R (R Z2574 u82 82) u122 122)⟩,⟨Z3501,(R (R (R Z7293 u75 75) u77 77) u82 82),Z3501,Z3501⟩⟩,⟨⟨Z1161,Z5378,(R (R Z7834 u58 58) u122 122),Z1161⟩,⟨Z1970,(R (R Z6246 u75 75) u85 85),Z1970,Z1970⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6972 u85 85),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3719,(R Z7388 u75 75),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3817,(R (R Z7411 u77 77) u85 85),(R u1 Z89 1)⟩,⟨(R u32 Z1209 32),Z5430,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,(R (R (R Z6339 u58 58) u77 77) u122 122),Z2014,Z2014⟩,⟨Z2841,Z7027,Z2841,Z2841⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4854,(R (R Z7514 u82 82) u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨Z1476,Z5623,Z1476,Z1476⟩,⟨(R Z2240 u75 75),(R (R (R Z6521 u58 58) u89 89) u122 122),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3152 u121 121),(R Z7126 u89 89),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z676,Z5100,(R (R Z7630 u58 58) u122 122),Z676⟩,⟨(R u96 Z1647 96),Z5837,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z6738,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3384,(R (R Z7234 u74 74) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z993,Z5261,(R Z7726 u89 89),Z993⟩,⟨Z1860,Z6078,Z1860,Z1860⟩,⟨(R Z2677 u115 115),Z6862,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3555,(R (R Z7319 u75 75) u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z161,Z3858,(R (R Z7439 u77 77) u89 89),Z161⟩,⟨(R u57 Z1261 57),Z5460,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u48 Z2032 48),(R Z6388 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2892,(R Z7048 u74 74),Z2892,Z2892⟩⟩,⟨⟨Z386,Z4928,(R Z7542 u82 82),Z386⟩,⟨(R u32 Z1522 32),Z5702,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),Z6572,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3205 u122 122),(R (R Z7164 u58 58) u122 122),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z736,Z5139,(R Z7656 u85 85),Z736⟩,⟨(R (R Z1736 u33 33) u50 50),Z5879,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R (R Z6767 u75 75) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3433,(R Z7253 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z1040,Z5298,Z7762,Z1040⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6124 u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6906 u74 74) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3633,(R (R Z7341 u75 75) u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z262,Z3880,(R (R (R Z7465 u58 58) u77 77) u122 122),Z262⟩,⟨Z1375,Z5499,Z1375,Z1375⟩,⟨(R u112 Z2071 112),Z6428,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,(R Z7082 u82 82),Z3044,Z3044⟩⟩,⟨⟨Z519,Z4993,(R (R Z7567 u85 85) u89 89),Z519⟩,⟨Z1570,Z5748,Z1570,Z1570⟩,⟨(R u105 Z2327 105),Z6624,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3260,(R (R Z7183 u74 74) u75 75),Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5173,(R Z7684 u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z5982 u85 85),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6796 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3463,(R (R (R Z7280 u58 58) u74 74) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z1141,Z5343,Z7804,Z1141⟩,⟨Z1951,Z6164,Z1951,Z1951⟩,⟨Z2780,(R (R Z6935 u77 77) u89 89),Z2780,Z2780⟩,⟨Z3666,(R Z7365 u75 75),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z308,Z4775,(R Z7493 u82 82),Z308⟩,⟨(R u32 Z1426 32),Z5564,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6474 u85 85),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3108,(R (R Z7107 u85 85) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z590,Z5067,(R (R Z7594 u58 58) u122 122),Z590⟩,⟨(R u96 Z1606 96),Z5792,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),Z6696,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3323,(R (R Z7207 u74 74) u82 82),Z3323,Z3323⟩⟩,⟨⟨Z941,Z5217,(R (R (R Z7702 u58 58) u89 89) u122 122),Z941⟩,⟨Z1840,Z6028,Z1840,Z1840⟩,⟨Z2647,(R Z6827 u85 85),Z2647,Z2647⟩,⟨Z3510,(R (R Z7298 u75 75) u77 77),Z3510,Z3510⟩⟩,⟨⟨Z1166,Z5393,(R (R Z7840 u58 58) u122 122),Z1166⟩,⟨Z1974,(R Z6274 u75 75),Z1974,Z1974⟩,⟨Z2815,(R Z6981 u85 85),Z2815,Z2815⟩,⟨Z3739,(R Z7393 u75 75),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3760,(R (R Z7398 u77 77) u82 82),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1181,Z5410,(R (R Z7846 u58 58) u122 122),Z1181⟩,⟨Z1990,(R Z6288 u75 75),Z1990,Z1990⟩,⟨Z2823,(R Z6988 u89 89),Z2823,Z2823⟩⟩,⟨⟨(R Z322 u5 5),Z4802,(R Z7500 u82 82),(R Z322 u5 5)⟩,⟨(R u96 Z1445 96),Z5582,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2209,(R (R (R Z6482 u58 58) u85 85) u122 122),Z2209,Z2209⟩,⟨(R u57 Z3117 57),(R Z7114 u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z616 u75 75),Z5072,Z7610,(R Z616 u75 75)⟩,⟨(R u32 Z1629 32),Z5813,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),(R (R Z6706 u58 58) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3331,(R (R Z7213 u74 74) u82 82),Z3331,Z3331⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5232,(R (R (R Z7709 u58 58) u89 89) u122 122),(R (R Z960 u17 17) u51 51)⟩,⟨Z1847,(R Z6046 u82 82),Z1847,Z1847⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6835 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3521,(R (R Z7306 u75 75) u77 77),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R (R Z7425 u77 77) u85 85),(R u1 Z100 1)⟩,⟨(R u32 Z1221 32),Z5435,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2020,(R (R Z6354 u82 82) u85 85),Z2020,Z2020⟩,⟨Z2861,(R (R Z7034 u58 58) u122 122),Z2861,Z2861⟩⟩,⟨⟨Z365,Z4900,(R (R Z7520 u82 82) u89 89),Z365⟩,⟨Z1485,Z5633,Z1485,Z1485⟩,⟨(R u48 Z2249 48),(R Z6532 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R (R Z7142 u58 58) u122 122),Z3158,Z3158⟩⟩,⟨⟨Z692,Z5110,(R (R Z7637 u85 85) u89 89),Z692⟩,⟨(R u96 Z1652 96),Z5863,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R Z6754 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,(R (R Z7239 u74 74) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1014,Z5266,(R (R (R Z7731 u58 58) u89 89) u122 122),Z1014⟩,⟨Z1870,(R (R Z6090 u58 58) u122 122),Z1870,Z1870⟩,⟨(R u113 Z2713 113),Z6876,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3591,(R Z7326 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z184,Z3863,(R Z7445 u77 77),Z184⟩,⟨Z1315,Z5468,Z1315,Z1315⟩,⟨(R u48 Z2044 48),(R Z6396 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,(R (R Z7056 u75 75) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z405,Z4953,(R (R (R Z7554 u58 58) u82 82) u122 122),Z405⟩,⟨(R u32 Z1533 32),Z5723,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),(R (R Z6590 u58 58) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3211,(R (R Z7171 u58 58) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z741,Z5144,(R Z7663 u85 85),Z741⟩,⟨Z1755,Z5951,Z1755,Z1755⟩,⟨(R u48 Z2466 48),(R Z6774 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3445,(R Z7259 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5309,(R (R Z7767 u58 58) u122 122),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1925,Z6136,Z1925,Z1925⟩,⟨Z2768,(R (R (R Z6914 u58 58) u74 74) u122 122),Z2768,Z2768⟩,⟨Z3644,(R (R Z7347 u75 75) u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z287,Z3885,(R Z7478 u77 77),Z287⟩,⟨Z1395,Z5537,Z1395,Z1395⟩,⟨(R u105 (R u73 Z2113 73) 105),Z6446,(R u105 (R u73 Z2113 73) 105),(R u105 (R u73 Z2113 73) 105)⟩,⟨Z3052,(R Z7093 u82 82),Z3052,Z3052⟩⟩,⟨⟨(R Z533 u9 9),Z5056,(R Z7576 u85 85),(R Z533 u9 9)⟩,⟨(R u32 Z1578 32),Z5757,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,Z6668,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7188 u74 74) u77 77) u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5186,(R Z7689 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6000,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2485 112),(R Z6804 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3489,(R Z7286 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5360,(R (R Z7812 u58 58) u122 122),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1957,(R Z6200 u74 74),Z1957,Z1957⟩,⟨Z2785,(R Z6951 u82 82),Z2785,Z2785⟩,⟨Z3677,(R Z7373 u75 75),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3764,(R (R Z7402 u77 77) u82 82),(R u1 Z39 1)⟩,⟨(R Z1196 u85 85),Z5414,(R (R Z7852 u58 58) u122 122),(R Z1196 u85 85)⟩,⟨Z1997,(R (R Z6308 u77 77) u89 89),Z1997,Z1997⟩,⟨Z2833,(R (R Z6998 u58 58) u122 122),Z2833,Z2833⟩⟩,⟨⟨Z335,Z4808,(R (R Z7507 u82 82) u85 85),Z335⟩,⟨(R u96 Z1452 96),Z5597,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2217 105),(R Z6500 u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3133,(R Z7118 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z628,Z5084,Z7622,Z628⟩,⟨(R u32 Z1638 32),Z5828,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),Z6729,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3339,(R Z7217 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5242,(R Z7719 u89 89),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1852,(R Z6056 u85 85),Z1852,Z1852⟩,⟨Z2670,(R (R Z6845 u58 58) u122 122),Z2670,Z2670⟩,⟨Z3528,(R (R Z7310 u75 75) u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R (R Z7430 u77 77) u85 85),(R u1 Z104 1)⟩,⟨(R u96 Z1236 96),Z5439,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2024,(R Z6364 u82 82),Z2024,Z2024⟩,⟨Z2867,(R Z7040 u74 74),Z2867,Z2867⟩⟩,⟨⟨Z375,Z4909,(R Z7527 u82 82),Z375⟩,⟨(R (R Z1514 u85 85) u89 89),Z5645,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z6552,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3181 u58 58),(R (R Z7149 u58 58) u122 122),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z717,Z5122,(R (R Z7641 u85 85) u89 89),Z717⟩,⟨(R u96 Z1656 96),Z5867,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),(R Z6759 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3412,(R (R Z7244 u74 74) u89 89),Z3412,Z3412⟩⟩,⟨⟨Z1023,Z5280,(R (R Z7745 u58 58) u122 122),Z1023⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6104 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2731 u85 85),(R (R Z6881 u58 58) u122 122),(R Z2731 u85 85),(R Z2731 u85 85)⟩,⟨Z3615,(R Z7331 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3873,(R (R (R Z7450 u58 58) u77 77) u122 122),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z5476,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2050 48),(R Z6400 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,(R Z7062 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z475,Z4980,(R Z7560 u82 82),Z475⟩,⟨(R u96 Z1548 96),Z5730,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2310,Z6600,Z2310,Z2310⟩,⟨Z3233,(R (R Z7175 u74 74) u75 75),Z3233,Z3233⟩⟩,⟨⟨Z749,Z5152,(R (R (R Z7675 u58 58) u85 85) u122 122),Z749⟩,⟨(R (R Z1762 u66 66) u97 97),Z5960,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2473 112),(R (R Z6782 u77 77) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3452,(R Z7266 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z1101,Z5331,(R (R Z7784 u58 58) u122 122),Z1101⟩,⟨Z1931,Z6147,Z1931,Z1931⟩,⟨Z2773,(R (R Z6920 u75 75) u85 85),Z2773,Z2773⟩,⟨Z3654,(R (R Z7352 u75 75) u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4751,(R Z7482 u77 77),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5548,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2136,(R (R Z6452 u85 85) u89 89),Z2136,Z2136⟩,⟨Z3086,Z7099,Z3086,Z3086⟩⟩,⟨⟨Z565,Z5060,(R Z7583 u89 89),Z565⟩,⟨(R u96 Z1599 96),Z5765,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R (R Z6678 u58 58) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7197 u74 74) u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z895,Z5197,(R (R (R Z7694 u58 58) u89 89) u122 122),Z895⟩,⟨Z1821,Z6014,Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z6813,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3496,(R (R (R Z7290 u58 58) u74 74) u122 122),Z3496,Z3496⟩⟩,⟨⟨Z1152,Z5373,(R (R Z7816 u58 58) u122 122),Z1152⟩,⟨Z1966,(R (R (R Z6222 u58 58) u74 74) u122 122),Z1966,Z1966⟩,⟨Z2796,Z6961,Z2796,Z2796⟩,⟨Z3708,(R Z7384 u75 75),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3810,(R (R (R (R Z7408 u58 58) u77 77) u82 82) u122 122),(R u1 Z43 1)⟩,⟨(R Z1200 u85 85),Z5422,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2007,(R Z6330 u77 77),Z2007,Z2007⟩,⟨(R Z2838 u115 115),Z7015,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4818,(R (R Z7511 u82 82) u85 85),(R (R Z348 u67 67) u69 69)⟩,⟨Z1466,Z5618,Z1466,Z1466⟩,⟨(R u105 Z2227 105),(R Z6515 u89 89),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3146,(R Z7123 u89 89),Z3146,Z3146⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5095,Z7626,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),Z5833,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z6735,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,(R Z7225 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z990,Z5258,(R Z7723 u89 89),Z990⟩,⟨Z1857,Z6066,Z1857,Z1857⟩,⟨Z2674,(R (R Z6853 u58 58) u122 122),Z2674,Z2674⟩,⟨Z3536,(R (R Z7316 u75 75) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3835,(R (R Z7435 u77 77) u89 89),Z158⟩,⟨(R u96 Z1245 96),Z5454,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2028,(R Z6372 u82 82),Z2028,Z2028⟩,⟨Z2888,(R Z7044 u74 74),Z2888,Z2888⟩⟩,⟨⟨Z380,Z4916,(R (R (R Z7536 u58 58) u82 82) u122 122),Z380⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5658,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z6564,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3193,(R (R Z7160 u58 58) u122 122),Z3193,Z3193⟩⟩,⟨⟨(R Z723 u74 74),Z5132,(R (R (R Z7649 u58 58) u85 85) u122 122),(R Z723 u74 74)⟩,⟨Z1723,Z5871,Z1723,Z1723⟩,⟨(R u112 Z2436 112),(R Z6763 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,(R Z7249 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R Z1037 u82 82),Z5288,Z7757,(R Z1037 u82 82)⟩,⟨Z1905,(R Z6116 u82 82),Z1905,Z1905⟩,⟨Z2750,(R (R Z6901 u74 74) u75 75),Z2750,Z2750⟩,⟨Z3619,(R (R Z7338 u75 75) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3877,(R Z7457 u77 77),(R Z192 u67 67)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),Z5484,(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨(R u112 Z2065 112),(R Z6408 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3031,(R (R (R Z7079 u58 58) u77 77) u122 122),Z3031,Z3031⟩⟩,⟨⟨(R Z484 u9 9),Z4986,(R (R (R Z7564 u58 58) u82 82) u122 122),(R Z484 u9 9)⟩,⟨(R u96 Z1559 96),Z5744,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2318 u41 41),Z6616,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3248,(R (R Z7179 u74 74) u75 75),Z3248,Z3248⟩⟩,⟨⟨(R Z774 u77 77),Z5164,(R Z7681 u85 85),(R Z774 u77 77)⟩,⟨Z1772,(R Z5966 u75 75),Z1772,Z1772⟩,⟨(R u112 Z2477 112),(R Z6792 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3458,(R Z7270 u74 74),Z3458,Z3458⟩⟩,⟨⟨Z1119,Z5337,(R (R Z7791 u58 58) u122 122),Z1119⟩,⟨Z1946,Z6156,Z1946,Z1946⟩,⟨Z2777,(R (R (R Z6929 u58 58) u75 75) u122 122),Z2777,Z2777⟩,⟨Z3661,(R Z7361 u75 75),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4763,(R Z7488 u77 77),(R Z299 u66 66)⟩,⟨(R u32 Z1420 32),Z5561,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2159 u41 41) u58 58),(R Z6460 u85 85),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R Z3104 u122 122),(R (R Z7104 u58 58) u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z574,Z5064,Z7589,Z574⟩,⟨(R u96 Z1603 96),Z5785,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),Z6688,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3319,(R (R (R Z7203 u74 74) u82 82) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5211,(R Z7699 u89 89),(R (R Z907 u17 17) u50 50)⟩,⟨Z1832,Z6022,Z1832,Z1832⟩,⟨Z2628,(R Z6819 u85 85),Z2628,Z2628⟩,⟨Z3503,(R (R Z7294 u75 75) u77 77),Z3503,Z3503⟩⟩,⟨⟨Z1162,Z5380,Z7836,Z1162⟩,⟨Z1971,(R (R Z6248 u75 75) u85 85),Z1971,Z1971⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6974 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3724,(R (R (R Z7389 u58 58) u75 75) u122 122),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3820,(R Z7415 u77 77),(R u1 Z90 1)⟩,⟨(R u32 Z1210 32),Z5431,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2015,(R (R (R Z6340 u58 58) u77 77) u122 122),Z2015,Z2015⟩,⟨Z2843,(R (R Z7028 u58 58) u122 122),Z2843,Z2843⟩⟩,⟨⟨Z353,Z4863,(R (R Z7516 u82 82) u89 89),Z353⟩,⟨Z1480,Z5624,Z1480,Z1480⟩,⟨Z2242,(R (R (R Z6522 u58 58) u89 89) u122 122),Z2242,Z2242⟩,⟨(R Z3153 u121 121),(R Z7127 u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z677,Z5103,(R (R Z7631 u58 58) u122 122),Z677⟩,⟨(R u96 Z1648 96),Z5849,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),(R (R Z6745 u58 58) u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3385,(R (R (R (R Z7235 u58 58) u74 74) u85 85) u122 122),Z3385,Z3385⟩⟩,⟨⟨Z999,Z5262,(R (R (R Z7727 u58 58) u89 89) u122 122),Z999⟩,⟨Z1863,Z6080,Z1863,Z1863⟩,⟨(R Z2678 u115 115),Z6870,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3557,(R (R Z7320 u75 75) u85 85),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z162,Z3859,(R (R Z7440 u77 77) u89 89),Z162⟩,⟨(R (R Z1275 u9 9) u17 17),Z5462,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2035 48),(R (R (R Z6389 u58 58) u82 82) u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7049 u74 74),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z391,Z4929,(R (R (R Z7543 u58 58) u82 82) u122 122),Z391⟩,⟨(R u32 Z1523 32),Z5707,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z6578,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3206 u122 122),Z7166,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z737,Z5140,(R (R (R Z7657 u58 58) u85 85) u122 122),Z737⟩,⟨(R (R Z1737 u33 33) u50 50),Z5883,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R Z6768 u75 75) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3434,(R (R (R Z7254 u58 58) u74 74) u122 122),Z3434,Z3434⟩⟩,⟨⟨(R Z1041 u82 82),Z5303,(R (R Z7763 u58 58) u122 122),(R Z1041 u82 82)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6126 u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6907 u74 74),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3635,(R (R Z7342 u75 75) u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z263,Z3881,(R Z7466 u77 77),Z263⟩,⟨Z1376,Z5501,Z1376,Z1376⟩,⟨(R u112 Z2073 112),Z6432,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7084 u82 82) u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z520,Z5007,(R Z7568 u85 85),Z520⟩,⟨(R u32 Z1573 32),Z5749,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2332 105),Z6656,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3261,(R (R Z7184 u74 74) u75 75),Z3261,Z3261⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5178,(R (R (R Z7685 u58 58) u85 85) u122 122),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z5984 u85 85),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6798 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3464,(R Z7281 u74 74),Z3464,Z3464⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5345,(R (R Z7805 u58 58) u122 122),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1953,Z6168,Z1953,Z1953⟩,⟨Z2781,(R (R (R Z6943 u58 58) u77 77) u122 122),Z2781,Z2781⟩,⟨Z3668,(R (R (R Z7367 u58 58) u75 75) u122 122),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z309,Z4779,(R Z7496 u82 82),Z309⟩,⟨(R u32 Z1430 32),Z5565,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,(R Z6476 u85 85),Z2189,Z2189⟩,⟨Z3109,(R Z7109 u85 85),Z3109,Z3109⟩⟩,⟨⟨Z591,Z5068,Z7595,Z591⟩,⟨(R u96 Z1607 96),Z5795,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),Z6698,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3325,(R (R Z7209 u74 74) u82 82),Z3325,Z3325⟩⟩,⟨⟨Z942,Z5223,(R Z7704 u89 89),Z942⟩,⟨Z1843,Z6030,Z1843,Z1843⟩,⟨Z2648,(R Z6829 u89 89),Z2648,Z2648⟩,⟨Z3514,(R (R Z7299 u75 75) u77 77),Z3514,Z3514⟩⟩,⟨⟨Z1167,Z5394,(R (R Z7841 u58 58) u122 122),Z1167⟩,⟨Z1975,(R (R (R Z6281 u58 58) u75 75) u122 122),Z1975,Z1975⟩,⟨Z2816,(R Z6982 u89 89),Z2816,Z2816⟩,⟨Z3741,(R Z7394 u75 75),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3761,(R (R (R Z7399 u77 77) u82 82) u85 85),(R u1 Z36 1)⟩,⟨Z1191,Z5411,(R (R Z7847 u58 58) u122 122),Z1191⟩,⟨Z1992,(R Z6290 u75 75),Z1992,Z1992⟩,⟨Z2827,(R (R (R Z6989 u58 58) u89 89) u122 122),Z2827,Z2827⟩⟩,⟨⟨(R Z323 u5 5),Z4803,(R (R (R Z7501 u82 82) u85 85) u89 89),(R Z323 u5 5)⟩,⟨(R u96 Z1446 96),Z5585,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2210 u41 41),(R (R (R Z6484 u58 58) u85 85) u122 122),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R u57 Z3118 57),(R (R (R Z7115 u58 58) u85 85) u122 122),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z617 u74 74),Z5075,Z7611,(R Z617 u74 74)⟩,⟨(R u32 Z1632 32),Z5814,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2387 112),(R (R Z6708 u58 58) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3333,(R (R Z7214 u74 74) u82 82),Z3333,Z3333⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5235,(R Z7710 u89 89),(R (R Z962 u17 17) u51 51)⟩,⟨Z1848,(R Z6048 u82 82),Z1848,Z1848⟩,⟨Z2665,(R (R (R Z6836 u58 58) u89 89) u122 122),Z2665,Z2665⟩,⟨Z3522,(R (R Z7307 u75 75) u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R (R Z7426 u77 77) u85 85),(R u1 Z101 1)⟩,⟨(R u96 Z1229 96),Z5436,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,(R (R Z6356 u82 82) u85 85),Z2021,Z2021⟩,⟨Z2864,(R (R Z7035 u58 58) u122 122),Z2864,Z2864⟩⟩,⟨⟨Z366,Z4903,(R (R Z7521 u82 82) u89 89),Z366⟩,⟨Z1486,Z5634,Z1486,Z1486⟩,⟨(R u48 Z2253 48),Z6536,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3166,Z7146,Z3166,Z3166⟩⟩,⟨⟨Z694,Z5116,(R (R Z7638 u85 85) u89 89),Z694⟩,⟨(R u96 Z1653 96),Z5864,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),(R Z6755 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3395,(R (R Z7240 u74 74) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z1015,Z5267,(R (R Z7738 u58 58) u122 122),Z1015⟩,⟨Z1871,(R (R Z6092 u58 58) u122 122),Z1871,Z1871⟩,⟨(R u113 Z2718 113),Z6877,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3596,(R Z7327 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z185,Z3864,(R Z7447 u77 77),Z185⟩,⟨Z1321,Z5469,Z1321,Z1321⟩,⟨(R u48 Z2045 48),(R Z6397 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z3000 57),(R (R Z7057 u75 75) u89 89),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z470,Z4957,(R Z7555 u82 82),Z470⟩,⟨(R u32 Z1534 32),Z5724,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,(R (R Z6592 u58 58) u122 122),Z2295,Z2295⟩,⟨Z3222,Z7172,Z3222,Z3222⟩⟩,⟨⟨Z742,Z5145,(R (R (R Z7664 u58 58) u85 85) u122 122),Z742⟩,⟨(R Z1759 u97 97),Z5954,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2468 48),(R (R (R Z6776 u58 58) u75 75) u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3446,(R Z7261 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z1095,Z5312,Z7768,Z1095⟩,⟨Z1927,Z6140,Z1927,Z1927⟩,⟨Z2769,(R Z6915 u74 74),Z2769,Z2769⟩,⟨Z3645,(R (R Z7348 u75 75) u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z288,Z3886,(R Z7479 u77 77),Z288⟩,⟨Z1404,Z5538,Z1404,Z1404⟩,⟨(R u105 (R u73 Z2116 73) 105),Z6448,(R u105 (R u73 Z2116 73) 105),(R u105 (R u73 Z2116 73) 105)⟩,⟨(R Z3075 u58 58),(R Z7094 u82 82),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z534 u9 9),Z5057,(R Z7578 u89 89),(R Z534 u9 9)⟩,⟨(R u32 Z1580 32),Z5759,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),Z6670,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7189 u74 74) u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5189,(R Z7691 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6006,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2487 112),(R Z6805 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3491,(R (R (R Z7287 u58 58) u74 74) u122 122),Z3491,Z3491⟩⟩,⟨⟨(R Z1147 u82 82),Z5368,Z7813,(R Z1147 u82 82)⟩,⟨Z1959,(R Z6210 u74 74),Z1959,Z1959⟩,⟨Z2786,(R (R (R Z6956 u58 58) u82 82) u122 122),Z2786,Z2786⟩,⟨Z3679,(R (R (R Z7374 u58 58) u75 75) u122 122),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3794,(R (R Z7403 u77 77) u82 82),(R u1 Z40 1)⟩,⟨(R Z1197 u85 85),Z5416,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1999,(R Z6315 u77 77),Z1999,Z1999⟩,⟨(R Z2834 u115 115),Z6999,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z336,Z4809,(R (R Z7508 u82 82) u85 85),Z336⟩,⟨(R u96 Z1456 96),Z5602,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2218 105),(R Z6509 u89 89),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3134,(R Z7119 u89 89),Z3134,Z3134⟩⟩,⟨⟨Z634,Z5089,Z7623,Z634⟩,⟨(R u32 Z1640 32),Z5830,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2401,(R Z6731 u74 74),Z2401,Z2401⟩,⟨Z3351,(R Z7221 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5247,(R (R (R Z7720 u58 58) u89 89) u122 122),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1853,(R Z6058 u89 89),Z1853,Z1853⟩,⟨Z2671,Z6846,Z2671,Z2671⟩,⟨Z3531,(R (R Z7311 u75 75) u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R (R (R (R Z7431 u58 58) u77 77) u85 85) u122 122),Z141⟩,⟨(R u96 Z1241 96),Z5440,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,(R Z6366 u82 82),Z2025,Z2025⟩,⟨Z2876,(R (R Z7041 u74 74) u85 85),Z2876,Z2876⟩⟩,⟨⟨Z377,Z4910,(R (R (R Z7528 u58 58) u82 82) u122 122),Z377⟩,⟨(R (R Z1515 u77 77) u89 89),Z5648,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2260 48),Z6556,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3182,Z7151,Z3182,Z3182⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5123,(R (R Z7642 u85 85) u89 89),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1657 96),Z5868,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),(R Z6760 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3417,(R (R (R (R Z7245 u58 58) u74 74) u89 89) u122 122),Z3417,Z3417⟩⟩,⟨⟨Z1024,Z5281,Z7746,Z1024⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6105 u75 75),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2734,(R (R Z6882 u58 58) u122 122),Z2734,Z2734⟩,⟨Z3616,(R (R (R Z7332 u75 75) u85 85) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3874,(R Z7452 u77 77),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5477,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2058 112),(R Z6402 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,(R Z7063 u75 75),Z3009,Z3009⟩⟩,⟨⟨Z478,Z4982,(R (R (R Z7561 u58 58) u82 82) u122 122),Z478⟩,⟨(R u96 Z1549 96),Z5731,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,Z6606,Z2311,Z2311⟩,⟨Z3234,(R (R (R Z7176 u74 74) u75 75) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5160,(R Z7676 u85 85),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z5962 u74 74),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2474 112),(R Z6783 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3454,(R Z7267 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z1102,Z5332,Z7787,Z1102⟩,⟨Z1932,Z6148,Z1932,Z1932⟩,⟨Z2774,(R (R Z6921 u75 75) u89 89),Z2774,Z2774⟩,⟨Z3656,(R Z7354 u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4754,(R (R (R Z7483 u58 58) u77 77) u122 122),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1411 u75 75),Z5550,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2151,(R Z6455 u85 85),Z2151,Z2151⟩,⟨Z3087,Z7101,Z3087,Z3087⟩⟩,⟨⟨Z567,Z5061,(R (R (R Z7585 u58 58) u89 89) u122 122),Z567⟩,⟨(R u96 Z1600 96),Z5767,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R (R Z6680 u58 58) u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R (R Z7199 u58 58) u74 74) u77 77) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z897,Z5203,(R Z7695 u89 89),Z897⟩,⟨Z1822,Z6016,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z6814,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,(R (R (R Z7291 u58 58) u74 74) u122 122),Z3498,Z3498⟩⟩,⟨⟨Z1159,Z5374,Z7817,Z1159⟩,⟨Z1968,(R (R (R Z6223 u58 58) u74 74) u122 122),Z1968,Z1968⟩,⟨Z2797,(R (R Z6968 u58 58) u122 122),Z2797,Z2797⟩,⟨Z3710,(R (R (R Z7385 u58 58) u75 75) u122 122),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3813,(R (R Z7409 u77 77) u82 82),(R u1 Z44 1)⟩,⟨(R u32 Z1203 32),Z5423,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2009,(R Z6336 u77 77),Z2009,Z2009⟩,⟨(R Z2839 u115 115),(R (R Z7024 u58 58) u122 122),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4829,(R (R Z7512 u82 82) u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨Z1472,Z5620,Z1472,Z1472⟩,⟨(R u105 Z2229 105),(R Z6516 u89 89),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3147,(R Z7124 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5097,(R (R Z7627 u58 58) u122 122),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),Z5835,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R Z6736 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3378,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3378,Z3378⟩⟩,⟨⟨Z991,Z5259,(R (R (R Z7724 u58 58) u89 89) u122 122),Z991⟩,⟨Z1858,Z6068,Z1858,Z1858⟩,⟨(R Z2675 u115 115),Z6857,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3540,(R (R (R (R Z7317 u58 58) u75 75) u82 82) u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z159,Z3841,(R (R Z7436 u77 77) u89 89),Z159⟩,⟨(R u96 Z1247 96),Z5455,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2029,(R Z6380 u82 82),Z2029,Z2029⟩,⟨Z2890,(R Z7045 u74 74),Z2890,Z2890⟩⟩,⟨⟨Z382,Z4923,(R Z7537 u82 82),Z382⟩,⟨Z1519,Z5668,Z1519,Z1519⟩,⟨(R u112 Z2274 112),Z6566,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3194,Z7162,Z3194,Z3194⟩⟩,⟨⟨Z724,Z5133,(R Z7650 u85 85),Z724⟩,⟨(R (R Z1733 u33 33) u50 50),Z5872,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R (R Z6765 u75 75) u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3427,(R Z7251 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R Z1038 u82 82),Z5291,(R (R Z7760 u58 58) u122 122),(R Z1038 u82 82)⟩,⟨Z1911,Z6120,Z1911,Z1911⟩,⟨Z2754,(R (R Z6902 u74 74) u77 77),Z2754,Z2754⟩,⟨Z3620,(R (R Z7339 u75 75) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3878,(R (R (R Z7458 u58 58) u77 77) u122 122),Z247⟩,⟨Z1360,Z5486,Z1360,Z1360⟩,⟨(R u112 Z2067 112),Z6412,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3032,(R Z7080 u77 77),Z3032,Z3032⟩⟩,⟨⟨Z517,Z4987,(R (R (R Z7565 u58 58) u82 82) u122 122),Z517⟩,⟨(R u96 Z1560 96),Z5745,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,(R (R Z6618 u58 58) u122 122),Z2319,Z2319⟩,⟨Z3249,(R (R Z7180 u74 74) u75 75),Z3249,Z3249⟩⟩,⟨⟨(R Z775 u75 75),Z5167,(R (R (R Z7682 u58 58) u85 85) u122 122),(R Z775 u75 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5976 u82 82),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6793 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3460,(R Z7271 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z1121,Z5338,(R (R Z7794 u58 58) u122 122),Z1121⟩,⟨Z1948,(R (R Z6158 u58 58) u122 122),Z1948,Z1948⟩,⟨Z2778,(R Z6931 u75 75),Z2778,Z2778⟩,⟨Z3663,(R Z7362 u75 75),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z300,Z4769,(R (R Z7490 u82 82) u89 89),Z300⟩,⟨(R u32 Z1424 32),Z5562,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2164 105),(R Z6462 u85 85),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3105,Z7105,Z3105,Z3105⟩⟩,⟨⟨Z586,Z5065,Z7592,Z586⟩,⟨(R u96 Z1604 96),Z5787,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R (R Z6690 u58 58) u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3321,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3321,Z3321⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5213,(R Z7700 u89 89),(R (R Z908 u17 17) u50 50)⟩,⟨Z1834,Z6024,Z1834,Z1834⟩,⟨Z2645,(R Z6825 u85 85),Z2645,Z2645⟩,⟨Z3505,(R (R (R Z7296 u75 75) u77 77) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z1163,Z5381,(R (R Z7837 u58 58) u122 122),Z1163⟩,⟨Z1972,(R Z6270 u75 75),Z1972,Z1972⟩,⟨(R Z2812 u51 51),(R (R (R Z6979 u58 58) u85 85) u122 122),(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3733,(R Z7390 u75 75),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3821,(R (R (R Z7420 u58 58) u77 77) u122 122),(R u1 Z91 1)⟩,⟨(R u32 Z1215 32),Z5432,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,(R Z6348 u77 77),Z2016,Z2016⟩,⟨Z2844,Z7029,Z2844,Z2844⟩⟩,⟨⟨Z354,Z4868,(R (R Z7517 u82 82) u89 89),Z354⟩,⟨Z1482,Z5625,Z1482,Z1482⟩,⟨(R u48 Z2243 48),(R (R (R Z6523 u58 58) u89 89) u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3154 u121 121),Z7129,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z678,Z5104,(R (R Z7633 u85 85) u89 89),Z678⟩,⟨(R u96 Z1649 96),Z5852,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),(R (R Z6748 u74 74) u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3388,(R (R Z7236 u74 74) u85 85),Z3388,Z3388⟩⟩,⟨⟨Z1002,Z5263,(R Z7728 u89 89),Z1002⟩,⟨Z1865,Z6084,Z1865,Z1865⟩,⟨(R Z2679 u115 115),(R (R Z6871 u58 58) u122 122),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3559,(R (R Z7321 u75 75) u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z163,Z3860,(R (R (R (R Z7441 u58 58) u77 77) u89 89) u122 122),Z163⟩,⟨Z1309,Z5463,Z1309,Z1309⟩,⟨(R u48 Z2038 48),(R (R (R Z6390 u58 58) u82 82) u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R (R (R Z7050 u58 58) u74 74) u122 122),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z392,Z4932,(R Z7544 u82 82),Z392⟩,⟨(R u32 Z1530 32),Z5712,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z6580,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3207 u122 122),(R (R Z7167 u58 58) u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z738,Z5141,(R Z7659 u85 85),Z738⟩,⟨Z1749,Z5930,Z1749,Z1749⟩,⟨(R u48 Z2459 48),(R Z6769 u75 75),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3436,(R Z7255 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z1044,Z5304,Z7764,Z1044⟩,⟨(R (R Z1922 u69 69) u97 97),Z6130,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2762,(R Z6908 u74 74),Z2762,Z2762⟩,⟨Z3639,(R (R Z7343 u75 75) u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z267,Z3882,(R Z7474 u77 77),Z267⟩,⟨Z1377,Z5505,Z1377,Z1377⟩,⟨(R u112 Z2074 112),Z6436,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7087 u82 82),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z522,Z5035,(R Z7570 u85 85),Z522⟩,⟨(R u32 Z1574 32),Z5750,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u105 Z2333 105),Z6660,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3262,(R (R (R (R Z7185 u58 58) u74 74) u75 75) u122 122),Z3262,Z3262⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5183,(R (R (R Z7686 u58 58) u85 85) u122 122),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5992,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R Z6801 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3465,(R Z7282 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5350,Z7808,(R (R Z1143 u82 82) u85 85)⟩,⟨Z1954,(R (R Z6175 u74 74) u77 77),Z1954,Z1954⟩,⟨Z2782,(R Z6945 u77 77),Z2782,Z2782⟩,⟨Z3670,(R Z7369 u75 75),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z310,Z4789,(R Z7497 u82 82),Z310⟩,⟨(R u32 Z1431 32),Z5577,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2198,(R Z6479 u85 85),Z2198,Z2198⟩,⟨(R u57 Z3111 57),(R Z7110 u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5069,(R (R Z7602 u58 58) u122 122),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1608 96),Z5807,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),Z6700,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3326,(R (R Z7210 u74 74) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z953,Z5224,(R Z7706 u89 89),Z953⟩,⟨Z1844,(R Z6034 u74 74),Z1844,Z1844⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6830 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3515,(R (R Z7301 u75 75) u77 77),Z3515,Z3515⟩⟩,⟨⟨Z1172,Z5396,(R (R Z7843 u58 58) u122 122),Z1172⟩,⟨Z1976,(R (R (R Z6282 u58 58) u75 75) u122 122),Z1976,Z1976⟩,⟨Z2817,(R Z6983 u89 89),Z2817,Z2817⟩,⟨Z3756,(R (R (R Z7395 u58 58) u75 75) u122 122),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3762,(R (R (R Z7400 u77 77) u82 82) u89 89),(R u1 Z37 1)⟩,⟨Z1193,Z5412,(R (R Z7849 u58 58) u122 122),Z1193⟩,⟨Z1993,(R (R Z6296 u77 77) u82 82),Z1993,Z1993⟩,⟨Z2828,(R Z6991 u89 89),Z2828,Z2828⟩⟩,⟨⟨(R Z326 u5 5),Z4805,(R (R Z7502 u82 82) u85 85),(R Z326 u5 5)⟩,⟨(R u96 Z1450 96),Z5586,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2212 u41 41),(R Z6488 u85 85),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3121,(R Z7116 u85 85),Z3121,Z3121⟩⟩,⟨⟨Z621,Z5077,Z7619,Z621⟩,⟨(R u32 Z1633 32),Z5815,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2388 112),Z6712,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3335,(R (R Z7215 u74 74) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z967,Z5236,(R Z7711 u89 89),Z967⟩,⟨Z1850,Z6050,Z1850,Z1850⟩,⟨Z2667,(R Z6837 u89 89),Z2667,Z2667⟩,⟨Z3524,(R (R (R Z7308 u75 75) u82 82) u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R (R Z7428 u77 77) u85 85),(R u1 Z102 1)⟩,⟨(R u96 Z1232 96),Z5437,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2022,(R (R Z6358 u82 82) u89 89),Z2022,Z2022⟩,⟨Z2865,(R (R Z7037 u74 74) u75 75),Z2865,Z2865⟩⟩,⟨⟨Z372,Z4904,(R Z7523 u82 82),Z372⟩,⟨Z1489,Z5636,Z1489,Z1489⟩,⟨(R u48 Z2254 48),Z6540,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3167,Z7147,Z3167,Z3167⟩⟩,⟨⟨Z695,Z5118,(R (R Z7639 u85 85) u89 89),Z695⟩,⟨(R u96 Z1654 96),Z5865,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),(R Z6756 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3397,(R (R Z7242 u74 74) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z1021,Z5272,Z7743,Z1021⟩,⟨Z1873,Z6098,Z1873,Z1873⟩,⟨(R u113 Z2719 113),(R (R Z6878 u58 58) u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3613,(R (R (R Z7329 u58 58) u75 75) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z186,Z3866,(R Z7448 u77 77),Z186⟩,⟨Z1324,Z5470,Z1324,Z1324⟩,⟨(R u48 Z2047 48),(R Z6398 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z3002 57),(R Z7058 u75 75),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z471,Z4959,(R Z7556 u82 82),Z471⟩,⟨(R u32 Z1535 32),Z5727,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2304,Z6596,Z2304,Z2304⟩,⟨Z3223,(R (R (R Z7173 u74 74) u75 75) u77 77),Z3223,Z3223⟩⟩,⟨⟨Z747,Z5146,(R Z7665 u85 85),Z747⟩,⟨(R (R Z1760 u66 66) u97 97),Z5956,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),(R Z6777 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3447,(R (R (R Z7262 u58 58) u74 74) u122 122),Z3447,Z3447⟩⟩,⟨⟨Z1096,Z5314,Z7772,Z1096⟩,⟨Z1929,Z6145,Z1929,Z1929⟩,⟨Z2770,(R Z6916 u74 74),Z2770,Z2770⟩,⟨Z3649,(R (R Z7349 u75 75) u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z289,Z4736,(R (R (R Z7480 u58 58) u77 77) u122 122),Z289⟩,⟨(R (R Z1407 u75 75) u89 89),Z5543,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u105 (R u73 Z2122 73) 105),(R (R Z6449 u85 85) u89 89),(R u105 (R u73 Z2122 73) 105),(R u105 (R u73 Z2122 73) 105)⟩,⟨Z3077,(R Z7096 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R Z536 u9 9),Z5058,(R Z7580 u89 89),(R Z536 u9 9)⟩,⟨(R u32 Z1581 32),Z5760,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),Z6672,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7193 u74 74) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5192,(R Z7692 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6008,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2507 113),(R Z6806 u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,(R Z7288 u74 74),Z3493,Z3493⟩⟩,⟨⟨Z1148,Z5371,Z7814,Z1148⟩,⟨Z1960,(R Z6220 u74 74),Z1960,Z1960⟩,⟨Z2787,(R Z6957 u82 82),Z2787,Z2787⟩,⟨Z3680,(R Z7375 u75 75),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3799,(R (R Z7406 u77 77) u82 82),(R u1 Z41 1)⟩,⟨(R Z1198 u85 85),Z5417,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2002,(R Z6318 u77 77),Z2002,Z2002⟩,⟨(R Z2835 u115 115),(R (R Z7006 u58 58) u122 122),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z346,Z4810,(R (R (R (R Z7509 u58 58) u82 82) u85 85) u122 122),Z346⟩,⟨(R u96 Z1457 96),Z5603,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2223,(R Z6512 u89 89),Z2223,Z2223⟩,⟨Z3139,(R Z7120 u89 89),Z3139,Z3139⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5091,(R (R Z7624 u58 58) u122 122),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),Z5831,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z6732 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3352,(R Z7223 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5249,(R Z7721 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1854,Z6062,Z1854,Z1854⟩,⟨Z2672,Z6847,Z2672,Z2672⟩,⟨Z3533,(R (R Z7312 u75 75) u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z146,Z3832,(R (R Z7432 u77 77) u85 85),Z146⟩,⟨(R u96 Z1242 96),Z5441,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2026,(R Z6368 u82 82),Z2026,Z2026⟩,⟨Z2878,(R (R Z7042 u74 74) u89 89),Z2878,Z2878⟩⟩,⟨⟨Z378,Z4912,(R Z7529 u82 82),Z378⟩,⟨(R (R Z1516 u77 77) u85 85),Z5649,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2261 48),(R (R Z6558 u58 58) u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3184 u58 58),Z7158,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5125,(R Z7644 u85 85),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1658 96),Z5869,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z6761 u58 58) u74 74) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3418,(R (R Z7246 u74 74) u89 89),Z3418,Z3418⟩⟩,⟨⟨Z1025,Z5283,Z7747,Z1025⟩,⟨Z1899,(R Z6107 u75 75),Z1899,Z1899⟩,⟨Z2748,(R Z6884 u74 74),Z2748,Z2748⟩,⟨Z3617,(R (R Z7333 u75 75) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3875,(R Z7455 u77 77),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),Z5480,(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2061 112),(R Z6404 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3012 57),(R Z7064 u75 75),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z480 u9 9),Z4983,(R Z7562 u82 82),(R Z480 u9 9)⟩,⟨(R u96 Z1556 96),Z5738,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,Z6608,Z2315,Z2315⟩,⟨Z3235,(R (R (R Z7177 u74 74) u75 75) u89 89),Z3235,Z3235⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5161,(R (R (R Z7679 u58 58) u85 85) u122 122),(R (R Z772 u75 75) u77 77)⟩,⟨Z1765,(R Z5963 u74 74),Z1765,Z1765⟩,⟨(R u112 Z2475 112),(R Z6788 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3455,(R Z7268 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z1105,Z5335,(R (R Z7788 u58 58) u122 122),Z1105⟩,⟨Z1934,Z6150,Z1934,Z1934⟩,⟨Z2775,(R Z6922 u75 75),Z2775,Z2775⟩,⟨Z3658,(R Z7357 u75 75),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4757,(R (R (R Z7486 u58 58) u77 77) u122 122),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5555,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2154,(R Z6456 u85 85),Z2154,Z2154⟩,⟨(R Z3101 u122 122),Z7102,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z568,Z5062,(R Z7586 u89 89),Z568⟩,⟨(R u96 Z1601 96),Z5779,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),Z6684,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7201 u74 74) u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z900,Z5208,(R Z7696 u89 89),Z900⟩,⟨Z1824,(R (R Z6018 u58 58) u122 122),Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R (R Z6815 u58 58) u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,(R Z7292 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z1160,Z5377,Z7833,Z1160⟩,⟨Z1969,(R (R (R Z6224 u58 58) u74 74) u122 122),Z1969,Z1969⟩,⟨Z2807,(R (R Z6971 u85 85) u89 89),Z2807,Z2807⟩,⟨Z3716,(R Z7387 u75 75),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3816,(R (R Z7410 u77 77) u82 82),(R u1 Z45 1)⟩,⟨(R u32 Z1206 32),Z5427,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,(R (R (R Z6338 u58 58) u77 77) u122 122),Z2010,Z2010⟩,⟨Z2840,Z7025,Z2840,Z2840⟩⟩,⟨⟨(R Z351 u67 67),Z4834,(R (R Z7513 u82 82) u89 89),(R Z351 u67 67)⟩,⟨Z1474,Z5621,Z1474,Z1474⟩,⟨Z2232,(R Z6520 u89 89),Z2232,Z2232⟩,⟨Z3151,(R (R (R Z7125 u58 58) u89 89) u122 122),Z3151,Z3151⟩⟩,⟨⟨Z671,Z5098,Z7629,Z671⟩,⟨(R u96 Z1646 96),Z5836,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R Z6737 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3380,(R (R Z7228 u74 74) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z992,Z5260,(R Z7725 u89 89),Z992⟩,⟨Z1859,Z6070,Z1859,Z1859⟩,⟨(R Z2676 u115 115),(R (R Z6860 u58 58) u122 122),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3553,(R (R Z7318 u75 75) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z160,Z3854,(R (R Z7438 u77 77) u89 89),Z160⟩,⟨(R u57 Z1258 57),Z5459,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2030,(R Z6384 u82 82),Z2030,Z2030⟩,⟨Z2891,(R Z7047 u74 74),Z2891,Z2891⟩⟩,⟨⟨Z383,Z4926,(R Z7541 u82 82),Z383⟩,⟨(R u32 Z1521 32),Z5669,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),Z6568,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3204,Z7163,Z3204,Z3204⟩⟩,⟨⟨Z735,Z5138,(R Z7651 u85 85),Z735⟩,⟨(R (R Z1735 u33 33) u50 50),Z5875,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z6766 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3428,(R Z7252 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R Z1039 u82 82),Z5293,Z7761,(R Z1039 u82 82)⟩,⟨(R Z1918 u97 97),(R Z6122 u85 85),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6903 u74 74) u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3632,(R (R (R (R Z7340 u58 58) u75 75) u85 85) u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z261,Z3879,(R Z7460 u77 77),Z261⟩,⟨Z1374,Z5487,Z1374,Z1374⟩,⟨(R u112 Z2070 112),Z6416,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3035,(R Z7081 u77 77),Z3035,Z3035⟩⟩,⟨⟨Z518,Z4989,(R Z7566 u82 82),Z518⟩,⟨(R u96 Z1561 96),Z5746,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2326 105),(R (R Z6620 u58 58) u122 122),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3258,(R (R Z7182 u74 74) u75 75),Z3258,Z3258⟩⟩,⟨⟨Z777,Z5171,(R Z7683 u85 85),Z777⟩,⟨(R (R Z1788 u33 33) u51 51),Z5980,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R (R Z6795 u82 82) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3462,(R Z7279 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z1137,Z5339,(R (R Z7795 u58 58) u122 122),Z1137⟩,⟨Z1950,(R (R Z6160 u58 58) u122 122),Z1950,Z1950⟩,⟨Z2779,(R (R Z6934 u77 77) u85 85),Z2779,Z2779⟩,⟨Z3665,(R Z7364 u75 75),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z305,Z4773,(R Z7491 u82 82),Z305⟩,⟨(R u32 Z1425 32),Z5563,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2167 105),(R Z6472 u85 85),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u57 Z3106 57),Z7106,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z588,Z5066,Z7593,Z588⟩,⟨(R u96 Z1605 96),Z5788,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R (R Z6692 u58 58) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3322,(R (R Z7205 u74 74) u82 82),Z3322,Z3322⟩⟩,⟨⟨Z936,Z5214,(R Z7701 u89 89),Z936⟩,⟨Z1837,Z6026,Z1837,Z1837⟩,⟨Z2646,(R (R (R Z6826 u58 58) u85 85) u122 122),Z2646,Z2646⟩,⟨Z3506,(R (R Z7297 u75 75) u77 77),Z3506,Z3506⟩⟩,⟨⟨Z1164,Z5389,Z7838,Z1164⟩,⟨Z1973,(R Z6272 u75 75),Z1973,Z1973⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6980 u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3735,(R Z7391 u75 75),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3823,(R (R (R Z7423 u77 77) u85 85) u89 89),(R u1 Z92 1)⟩,⟨(R u32 Z1218 32),Z5433,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,(R Z6350 u82 82),Z2018,Z2018⟩,⟨Z2847,Z7030,Z2847,Z2847⟩⟩,⟨⟨Z356,Z4875,(R (R Z7518 u82 82) u89 89),Z356⟩,⟨Z1483,Z5628,Z1483,Z1483⟩,⟨(R u48 Z2247 48),(R (R (R Z6524 u58 58) u89 89) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3156 u121 121),(R (R Z7134 u58 58) u122 122),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z679,Z5106,(R (R Z7634 u85 85) u89 89),Z679⟩,⟨(R u96 Z1650 96),Z5859,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),(R (R Z6750 u74 74) u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3392,(R (R Z7237 u74 74) u85 85),Z3392,Z3392⟩⟩,⟨⟨Z1004,Z5264,(R Z7729 u89 89),Z1004⟩,⟨Z1866,Z6086,Z1866,Z1866⟩,⟨(R u113 Z2708 113),Z6872,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3560,(R Z7322 u75 75),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z164,Z3861,(R (R Z7442 u77 77) u89 89),Z164⟩,⟨Z1310,Z5464,Z1310,Z1310⟩,⟨(R u48 Z2039 48),(R (R (R Z6391 u58 58) u82 82) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7054 u75 75) u82 82),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z403,Z4939,(R Z7545 u82 82),Z403⟩,⟨(R u32 Z1531 32),Z5720,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),Z6584,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3208,Z7169,Z3208,Z3208⟩⟩,⟨⟨Z739,Z5142,(R Z7661 u85 85),Z739⟩,⟨Z1750,(R (R Z5942 u58 58) u122 122),Z1750,Z1750⟩,⟨(R u48 Z2462 48),(R Z6770 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3437,(R Z7256 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5305,Z7765,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6132,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2763,(R Z6909 u74 74),Z2763,Z2763⟩,⟨Z3641,(R (R Z7344 u75 75) u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3883,(R Z7475 u77 77),(R Z270 u5 5)⟩,⟨Z1380,Z5508,Z1380,Z1380⟩,⟨(R u112 Z2076 112),(R (R Z6440 u58 58) u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7091 u82 82),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z529,Z5047,(R Z7573 u85 85),Z529⟩,⟨(R u32 Z1575 32),Z5751,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u105 Z2338 105),(R (R Z6662 u58 58) u122 122),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3264,(R (R Z7186 u74 74) u75 75),Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5184,(R Z7687 u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5994,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2483 112),(R Z6802 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3467,(R Z7283 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5353,(R (R Z7809 u58 58) u122 122),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1955,(R (R Z6176 u74 74) u77 77),Z1955,Z1955⟩,⟨Z2783,(R (R Z6948 u82 82) u89 89),Z2783,Z2783⟩,⟨Z3672,(R Z7371 u75 75),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z320,Z4799,(R (R (R Z7498 u58 58) u82 82) u122 122),Z320⟩,⟨(R u32 Z1432 32),Z5580,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2199,(R Z6480 u85 85),Z2199,Z2199⟩,⟨(R u57 Z3112 57),(R Z7112 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5070,Z7608,(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1627 32),Z5809,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),(R (R Z6702 u58 58) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3327,(R (R Z7211 u74 74) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z957 u17 17),Z5227,(R Z7707 u89 89),(R Z957 u17 17)⟩,⟨Z1845,(R Z6036 u74 74),Z1845,Z1845⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6831 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3517,(R (R Z7302 u75 75) u77 77),Z3517,Z3517⟩⟩,⟨⟨Z1173,Z5408,Z7844,Z1173⟩,⟨Z1977,(R (R (R Z6283 u58 58) u75 75) u122 122),Z1977,Z1977⟩,⟨Z2821,(R Z6984 u89 89),Z2821,Z2821⟩,⟨Z3758,(R (R (R Z7396 u58 58) u75 75) u122 122),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33470 ok33470)
