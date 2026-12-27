import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s36300 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 2105473) (lf 8117450182627737239578) (lf 155655)) (node (lf 1008911880453079196) (lf 954870334661230632) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523358271) (lf 9371729710346070769708) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329681) (lf 1062947930162167856) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 2080497671) (lf 3408153) (lf 8191237164420267802660) (lf 2080497671)) (node (lf 128655344124076) (lf 1116999922857476160) (lf 128655344124076) (lf 128655344124076)) (node (lf 8486466157489772093634) (lf 9372080992216517935150) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255299691) (lf 8707529812508821061644) (lf 8255299691) (lf 8255299691))) (node (node (lf 1253401) (lf 3178833) (lf 129755660517446) (lf 1253401)) (node (lf 4362477613) (lf 9372026936926361485336) (lf 4362477613) (lf 4362477613)) (node (lf 7584096337) (lf 9372063005305799114848) (lf 7584096337) (lf 7584096337)) (node (lf 62129856716849) (lf 8781650055176219508748) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121506572181645) (lf 3391869) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076653869361316282518) (lf 9150620974244193681436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008923978503880856) (lf 1112477078823108628) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 974951) (lf 8707854072781503954958) (lf 974951) (lf 974951)))) (node (node (node (lf 4630618117) (lf 70926889394241) (lf 8117306070738196004896) (lf 4630618117)) (node (lf 88255274414894044227608580) (lf 1080958476085649452) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 8486403088396713525292) (lf 17114325151) (lf 17114325151)) (node (lf 15101304993) (lf 1112519963132674118) (lf 15101304993) (lf 15101304993))) (node (node (lf 5436219405) (lf 3424553) (lf 882802289357127728) (lf 5436219405)) (node (lf 15906218149) (lf 1026937276360065108) (lf 15906218149) (lf 15906218149)) (node (lf 1679555) (lf 9298239979323086733370) (lf 1679555) (lf 1679555)) (node (lf 62129722662957) (lf 8117288045344570212364) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 12416458905) (lf 3178845) (lf 9445804944504986124382) (lf 12416458905)) (node (lf 132504104607913) (lf 9297915703657241051164) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308434414017740820) (lf 806229005090111500) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753663541424) (lf 5903651735997144842254) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 122606352326807) (lf 878297595049787416) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526425) (lf 9297933719155262193694) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 1112510064575086618) (lf 14698569883) (lf 14698569883)) (node (lf 8523849851) (lf 720657309608706068) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1171591) (lf 141304224751841) (lf 8781532972581023940640) (lf 1171591)) (node (lf 3154452519) (lf 1135014320159031342) (lf 3154452519) (lf 3154452519)) (node (lf 12953526449) (lf 8412724198492798189612) (lf 12953526449) (lf 12953526449)) (node (lf 59930162274341) (lf 16577691740) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 46732801187861) (lf 3359031) (lf 8191345257408394657840) (lf 46732801187861)) (node (lf 61026184060943) (lf 1080987068958376032) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315497029) (lf 9372081002112122585152) (lf 7315497029) (lf 7315497029)) (node (lf 8855504637150434525356) (lf 7231916387398939181068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 981886983952629915) (lf 3408231) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363716797751741530148) (lf 8486285986010308657180) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232641470535) (lf 12013633548) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023603) (lf 8707583856803861233678) (lf 2023603) (lf 2023603))) (node (node (lf 18144022470681) (lf 878296495806578716) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325083) (lf 9372080983420424912926) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218653) (lf 1112511164489383968) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025499227553884) (lf 96766955749396) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 109962438164612) (lf 3416479) (lf 8781641058972081029152) (lf 109962438164612)) (node (lf 1333091880732508196) (lf 954870335869190202) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1613893) (lf 8855274920576303972398) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 639588118269378572) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7822230220957683957892) (lf 3506497) (lf 13153992772) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 1135039060579942512) (lf 16040583343) (lf 16040583343)) (node (lf 5436465167) (lf 9150666041026793046100) (lf 5436465167) (lf 5436465167)) (node (lf 132507192058063) (lf 891789697402585100) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10478164982626875817996) (lf 3359091) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 319511) (lf 9150485866255372320796) (lf 319511) (lf 319511)) (node (lf 16711950551) (lf 891811142040076302) (lf 16711950551) (lf 16711950551)) (node (lf 7852564565) (lf 8781442890692871716878) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293657) (lf 878304192522305566) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980123821) (lf 8265096200508301541416) (lf 16980123821) (lf 16980123821)) (node (lf 105785658228184424664121374) (lf 16577232932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023824991) (lf 129752305074196) (lf 70927023824991) (lf 70927023824991))))) (node (node (node (node (lf 1204357) (lf 70927023841345) (lf 990876586591518746) (lf 1204357)) (node (lf 11208532131) (lf 1080971124227833896) (lf 11208532131) (lf 11208532131)) (node (lf 4228243487) (lf 7896044227642150830124) (lf 4228243487) (lf 4228243487)) (node (lf 53332555735073) (lf 107764152664132) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 113260302033030) (lf 3162395) (lf 990882084149657636) (lf 113260302033030)) (node (lf 26941055082509) (lf 963880284506996808) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489704943750) (lf 8855464075059188760628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941739) (lf 6493947545257412608012) (lf 1941739) (lf 1941739))) (node (node (lf 1261038683667218452) (lf 3342673) (lf 1062970465587003472) (lf 1261038683667218452)) (node (lf 7583703081) (lf 8412426952121298173980) (lf 7583703081) (lf 7583703081)) (node (lf 14430150867) (lf 9372026978707803340900) (lf 14430150867) (lf 14430150867)) (node (lf 70926083956785) (lf 140746884644876) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 18144022454287) (lf 3506557) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639449) (lf 9372026939125384740892) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867118911640) (lf 81369229582356) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2023655) (lf 130851414065166) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1155205) (lf 70926084087873) (lf 792721500716531744) (lf 1155205)) (node (lf 99517413531813) (lf 1144021519279570988) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238511067168) (lf 9371846803936382615596) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1859683) (lf 122057803939920) (lf 1859683) (lf 1859683))) (node (node (lf 1812111379) (lf 3457325) (lf 8707746005082144538672) (lf 1812111379)) (node (lf 11879686309) (lf 1135023667417153620) (lf 11879686309) (lf 11879686309)) (node (lf 1794255) (lf 9372080998813587701818) (lf 1794255) (lf 1794255)) (node (lf 110016824881924623630630956) (lf 8781370831999322030092) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 32437673631771) (lf 3342685) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080969475564880044) (lf 7084324429206577840156) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916693) (lf 806234502648332300) (lf 14295916693) (lf 14295916693)) (node (lf 958515) (lf 693632413309550606) (lf 958515) (lf 958515))) (node (node (lf 87421577519247) (lf 900827138058944536) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711622809) (lf 9371846796239801221150) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 792721498770374688) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 8781370836397368541204) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134610055) (lf 141303956250817) (lf 108862389141536) (lf 10134610055)) (node (lf 11745435815) (lf 900827139937992756) (lf 11745435815) (lf 11745435815)) (node (lf 17248559265) (lf 9371954890327439704108) (lf 17248559265) (lf 17248559265)) (node (lf 130307497681093) (lf 15972810803) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 83418980840616371454885892) (lf 3506487) (lf 8781650074967428808752) (lf 83418980840616371454885892)) (node (lf 11879702695) (lf 1035953271707844708) (lf 11879702695) (lf 11879702695)) (node (lf 7315496973) (lf 9371954905720602493000) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 8191147079233580695564) (lf 1957999) (lf 1957999))) (node (node (lf 18143888236565) (lf 3178861) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622741) (lf 7084360458003596869660) (lf 12416622741) (lf 12416622741)) (node (lf 14967038163) (lf 1071955127001006092) (lf 14967038163) (lf 14967038163)) (node (lf 1859795) (lf 7231862345302922264590) (lf 1859795) (lf 1859795))) (node (node (lf 2214846489) (lf 878307490923020316) (lf 2214846489) (lf 2214846489)) (node (lf 12953542813) (lf 7895981175048344272936) (lf 12953542813) (lf 12953542813)) (node (lf 9298167940976811344028) (lf 1062947929088426016) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067180253) (lf 107762072190996) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 106507) (lf 3178765) (lf 129753110380576) (lf 106507)) (node (lf 11342766245) (lf 1035935129162006586) (lf 11342766245) (lf 11342766245)) (node (lf 97926681079912863791333380) (lf 9298059828740921819182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012120989734) (lf 8707502790911056789516) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 5838675991) (lf 3195205) (lf 120959433146436) (lf 5838675991)) (node (lf 1450033) (lf 1144050657881211000) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 9372062998708729348180) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017742) (lf 990868890010124300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 121506840682651) (lf 3539315) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515687) (lf 8412670146501176623132) (lf 1515687) (lf 1515687)) (node (lf 16711868569) (lf 135799216144398) (lf 16711868569) (lf 16711868569)) (node (lf 16712114405) (lf 8707745986390446866446) (lf 16712114405) (lf 16712114405))) (node (node (lf 106113677910173) (lf 1008913529518686238) (lf 106113677910173) (lf 106113677910173)) (node (lf 16980025501) (lf 9298113868637915480104) (lf 16980025501) (lf 16980025501)) (node (lf 140202833862815) (lf 891809487940640816) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747966) (lf 8117288053041151606810) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1335431) (lf 70927023743073) (lf 120956614574106) (lf 1335431)) (node (lf 1351717) (lf 878297596391964716) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 9297996777246626889772) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450596896) (lf 16577495108) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 2214715405) (lf 3326235) (lf 1071946878650286116) (lf 2214715405)) (node (lf 1351139265060642828) (lf 1080973874818842696) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 13490512069) (lf 8855392020763685584954) (lf 13490512069) (lf 13490512069)) (node (lf 1925347) (lf 8191048000041778364428) (lf 1925347) (lf 1925347))) (node (node (lf 10268893333) (lf 3424597) (lf 1071978764487606352) (lf 10268893333)) (node (lf 106114751783085) (lf 6346436651858344083484) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 9372063014101892137072) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 5903624714399380570126) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86440483642843358226989070) (lf 3408255) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8120705081) (lf 6346436652957855711262) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 806232304564568090) (lf 6376087579) (lf 6376087579)) (node (lf 13872528070710259515448) (lf 7305604288900155785236) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 10000375941) (lf 141304359002337) (lf 8707655924293503942688) (lf 10000375941)) (node (lf 125906229436549) (lf 900827139535339566) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268019740704) (lf 8486457131592242069548) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15772459235) (lf 974928) (lf 15772459235) (lf 15772459235))) (node (node (lf 14161191059) (lf 3522863) (lf 8191246178216592326704) (lf 14161191059)) (node (lf 15906250925) (lf 1035945575126450262) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 9298167925027583557696) (lf 1925339) (lf 1925339)) (node (lf 132507057873125) (lf 7305649320498383061004) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 85232590957989897477251082) (lf 3318163) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 434227) (lf 8486276978811053899804) (lf 434227) (lf 434227)) (node (lf 14832803989) (lf 882803942651101196) (lf 14832803989) (lf 14832803989)) (node (lf 2023669) (lf 6051252710184853962766) (lf 2023669) (lf 2023669))) (node (node (lf 122608365592719) (lf 1026927927625547800) (lf 122608365592719) (lf 122608365592719)) (node (lf 1414197357364863026) (lf 9298113863140357341214) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 68725718556701) (lf 1112496870838009888) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816731) (lf 738671708118220820) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13356032135) (lf 9482770506747171700928) (lf 999887084515360800) (lf 13356032135)) (node (lf 15503515811) (lf 1026927929504596020) (lf 15503515811) (lf 15503515811)) (node (lf 141300197630113) (lf 9150620983040286703660) (lf 141300197630113) (lf 141300197630113)) (node (lf 134706081079461) (lf 1153057310265835630) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 117108525703317) (lf 3440955) (lf 8781713125362212110384) (lf 117108525703317)) (node (lf 97318524477583) (lf 1117018065000661092) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611405) (lf 9372026963314640552008) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324327) (lf 7305793435686459179020) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 51129237069845) (lf 3342701) (lf 51129237069845) (lf 51129237069845)) (node (lf 16443154581) (lf 9297996768450533867548) (lf 16443154581) (lf 16443154581)) (node (lf 14967038103) (lf 1112470481350590478) (lf 14967038103) (lf 14967038103)) (node (lf 2007157) (lf 9445471634152094990350) (lf 2007157) (lf 2007157))) (node (node (lf 6509830175) (lf 1008913529384468508) (lf 6509830175) (lf 6509830175)) (node (lf 16980074677) (lf 9371720700947792756776) (lf 16980074677) (lf 16980074677)) (node (lf 1826911) (lf 1112485875990003748) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 999880487445594132) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 3020136461) (lf 3326221) (lf 7231916400593078714404) (lf 3020136461)) (node (lf 12416589993) (lf 1144021520219095098) (lf 12416589993) (lf 12416589993)) (node (lf 8412670170696942895236) (lf 9298113871936450363438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 5903624713299868942348) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10268893319) (lf 3342661) (lf 130855037943876) (lf 10268893319)) (node (lf 35737416622121) (lf 8855211858086892765208) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714439) (lf 9372026971011221946454) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 1071933684510752780) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14832345243) (lf 3424633) (lf 14832345243) (lf 14832345243)) (node (lf 1466535) (lf 8265105201110486532124) (lf 1466535) (lf 1466535)) (node (lf 16711852233) (lf 12013649934) (lf 16711852233) (lf 16711852233)) (node (lf 16980549845) (lf 990869989521752078) (lf 16980549845) (lf 16980549845))) (node (node (lf 123708011454623) (lf 1080971123556745246) (lf 123708011454623) (lf 123708011454623)) (node (lf 1135012671697354908) (lf 9298275998224501112872) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9371954918371161194654) (lf 98418102501424) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887647) (lf 90170288537626) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1597603) (lf 70926889590881) (lf 6493992592248802672672) (lf 1597603)) (node (lf 55528894308389) (lf 954870334929666092) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 8855301941074556616748) (lf 12819325087) (lf 12819325087)) (node (lf 17248821471) (lf 1112519962998456388) (lf 17248821471) (lf 17248821471))) (node (node (lf 5436088335) (lf 3227941) (lf 129753378816036) (lf 5436088335)) (node (lf 11879686285) (lf 1144024264971190339) (lf 11879686285) (lf 11879686285)) (node (lf 876623) (lf 8855446063959214129210) (lf 876623) (lf 876623)) (node (lf 68726792478821) (lf 6493974566855176880140) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10805780629) (lf 3408215) (lf 1071986461069115472) (lf 10805780629)) (node (lf 132504104607919) (lf 8264898035527627112476) (lf 132504104607919) (lf 132504104607919)) (node (lf 51132995510293) (lf 2023475) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753663541484) (lf 666610815545278478) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 88521357615247) (lf 3309953) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622761) (lf 7895981169550786134046) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 882803943590625306) (lf 14832853147) (lf 14832853147)) (node (lf 16712114361) (lf 6051252713483388846100) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 13221666949) (lf 141304358904033) (lf 8117450185926272122912) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 1026927929101942830) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559295) (lf 8265105209906579554348) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 130853897093200) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3424565) (lf 999895880608383024) (lf 1220629)) (node (lf 130303739076749) (lf 1144031966183538774) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241787981) (lf 9298239982621621616704) (lf 6241787981) (lf 6241787981)) (node (lf 139104396091565) (lf 90169349013516) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102815008792731) (lf 3514795) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532083) (lf 9371720694350722990108) (lf 1532083) (lf 1532083)) (node (lf 121510330671253) (lf 76973800554508) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007219) (lf 720654011073822734) (lf 2007219) (lf 2007219))) (node (node (lf 8191210140627843104910) (lf 1135014318682636312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16845889723) (lf 9298194927933650157598) (lf 16845889723) (lf 16845889723)) (node (lf 105181121517887267174711324) (lf 98417028759584) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 70926889607277) (lf 7305703368091958116372) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 13490266245) (lf 9482761497348356702400) (lf 1153009474127659040) (lf 13490266245)) (node (lf 8486285992611741450374) (lf 1135014320561684532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 9372026947921477763116) (lf 1614019) (lf 1614019)) (node (lf 1099008066820260004) (lf 6051171644292049518604) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 108864805060676) (lf 6641530511650192507012)) (node (lf 131403519221903) (lf 1117019164512288870) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 8855464092651374805076) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 107761535320076) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 51129505521677) (lf 3309935) (lf 51129505521677) (lf 51129505521677)) (node (lf 466967) (lf 9371810766343270563868) (lf 466967) (lf 466967)) (node (lf 14430150857) (lf 792711603165724686) (lf 14430150857) (lf 14430150857)) (node (lf 8121131061) (lf 8117360104038119899150) (lf 8121131061) (lf 8121131061))) (node (node (lf 4362346525) (lf 1116999920441557020) (lf 4362346525) (lf 4362346525)) (node (lf 12953493677) (lf 8855274917277769089064) (lf 12953493677) (lf 12953493677)) (node (lf 69825498701855) (lf 98417297195044) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549853) (lf 8191345242015231868948) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 112161729912964) (lf 3490065) (lf 96768029491236) (lf 112161729912964)) (node (lf 15772016813) (lf 1008913531800387648) (lf 15772016813) (lf 15772016813)) (node (lf 98530627489893313900199942) (lf 9298185929530488422446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 666609716033650700) (lf 1925227) (lf 1925227))) (node (node (lf 10671546503) (lf 3244363) (lf 1071965570347958342) (lf 10671546503)) (node (lf 7583703087) (lf 9371846792941266337816) (lf 7583703087) (lf 7583703087)) (node (lf 16040714383) (lf 9150666047623862812768) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946257) (lf 8707854071681992327180) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805813389) (lf 3539321) (lf 10805813389) (lf 10805813389)) (node (lf 2023615) (lf 8855446047466539712540) (lf 2023615) (lf 2023615)) (node (lf 15101141145) (lf 1071955127135223822) (lf 15101141145) (lf 15101141145)) (node (lf 16443416757) (lf 1071934784022380558) (lf 16443416757) (lf 16443416757))) (node (node (lf 123708011454617) (lf 878296496611885096) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 7379481350381815316524) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1112511165563125808) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 8117360110635189665818) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 548871) (lf 70927023841401) (lf 107762474844186) (lf 548871)) (node (lf 1008911880453079192) (lf 963877533915988008) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341807) (lf 8855247897879028072492) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 1112518862144634928) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 3154370575) (lf 3424537) (lf 107763145932836) (lf 3154370575)) (node (lf 128655344107682) (lf 1135014321366990912) (lf 128655344107682) (lf 128655344107682)) (node (lf 7896134315035445444742) (lf 7822284277342989189172) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 8781316788803793485836) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330428900450345598996) (lf 3211601) (lf 130855172161606) (lf 10330428900450345598996)) (node (lf 7583703085) (lf 6198817663272125448220) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461298487368) (lf 9372081019704308629600) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 70926084186193) (lf 9445732841830971326476) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14832345229) (lf 3416479) (lf 14832345229) (lf 14832345229)) (node (lf 1515577) (lf 9298194926834138529820) (lf 1515577) (lf 1515577)) (node (lf 1117015867253227672) (lf 1112485874916261908) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 974935) (lf 122055320911886) (lf 974935) (lf 974935)))) (node (node (node (lf 2483200005) (lf 70926621089889) (lf 90170691190816) (lf 2483200005)) (node (lf 99517145063587) (lf 1080971124496269356) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 8855337969871575646252) (lf 1581121) (lf 1581121)) (node (lf 141302345474209) (lf 120952453726259) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 5436219425) (lf 3457321) (lf 8117450194722365145136) (lf 5436219425)) (node (lf 1417357) (lf 1035944475614822484) (lf 1417357) (lf 1417357)) (node (lf 1794253) (lf 9372026955618059157562) (lf 1794253) (lf 1794253)) (node (lf 68727060930605) (lf 8191075021639542636556) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1319065) (lf 3195229) (lf 140753461313646) (lf 1319065)) (node (lf 864788446912544936) (lf 9371702679952213475356) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 102762974726246480931749908) (lf 1112473779751305228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753663525040) (lf 6051225688587089690638) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 105014166282383) (lf 878300893584719896) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711688377) (lf 9371720695450234617886) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 1112511164086730778) (lf 16846119067) (lf 16846119067)) (node (lf 8389615723) (lf 8117288049742616723476) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1237127) (lf 141304224751809) (lf 9445615759235775758368) (lf 1237127)) (node (lf 6912548903) (lf 1144021519413788718) (lf 6912548903) (lf 6912548903)) (node (lf 12953526433) (lf 8855446056262632734764) (lf 12953526433) (lf 12953526433)) (node (lf 64328208785445) (lf 1112518865097424988) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 83417800140907063963435012) (lf 3408183) (lf 120958090969136) (lf 83417800140907063963435012)) (node (lf 11142112670088899641358) (lf 1117015865977405536) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5167947789) (lf 9371900862525073948744) (lf 5167947789) (lf 5167947789)) (node (lf 9298240007368015970476) (lf 7305703363693911605260) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 981886983818403986) (lf 3424615) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363716797751741530132) (lf 9150368772665060474908) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104422856248672278) (lf 16577036300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056419) (lf 8781370833098833657870) (lf 2056419) (lf 2056419))) (node (node (lf 2214846493) (lf 878297595318222876) (lf 2214846493) (lf 2214846493)) (node (lf 16845856923) (lf 6420241649148895789096) (lf 16845856923) (lf 16845856923)) (node (lf 139103053717661) (lf 10737836064) (lf 139103053717661) (lf 139103053717661)) (node (lf 14020088513050675347548) (lf 8707655917696434176020) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 900812294652477572) (lf 3514795) (lf 122056528871456) (lf 900812294652477572)) (node (lf 1333096278779019300) (lf 963877535123947578) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 55531042054213) (lf 9150422825756193669166) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 8117206980551277395980) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309060) (lf 3522881) (lf 1062957271447371844) (lf 7822230220957885309060)) (node (lf 16040452239) (lf 1144046255204073483) (lf 16040452239) (lf 16040452239)) (node (lf 6375989319) (lf 9298239993616737894484) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 8117459182130410602508) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88521223397525) (lf 3391859) (lf 88521223397525) (lf 88521223397525)) (node (lf 93696104730989123072213014) (lf 9298059818845317169180) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255833) (lf 1112497969141694478) (lf 15101255833) (lf 15101255833)) (node (lf 7852564533) (lf 882783597659455502) (lf 7852564533) (lf 7852564533))) (node (node (lf 6510092321) (lf 878307491057238046) (lf 6510092321) (lf 6510092321)) (node (lf 16980123805) (lf 8486457129393218813992) (lf 16980123805) (lf 16980123805)) (node (lf 105785658228184424395685918) (lf 1153057305299779620) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023726687) (lf 130851816718356) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1335429) (lf 70927023808625) (lf 999883785980477466) (lf 1335429)) (node (lf 1351843) (lf 1116999921246863400) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 8412553061706957799468) (lf 8523341871) (lf 8523341871)) (node (lf 70925010313249) (lf 135802840023108) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 113261375774854) (lf 3195163) (lf 999889283538616356) (lf 113261375774854)) (node (lf 59926672416805) (lf 1008916280780783688) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 9298239976024551850036) (lf 1646665) (lf 1646665)) (node (lf 16040943843) (lf 7231817308207136849932) (lf 16040943843) (lf 16040943843))) (node (node (lf 1261038684137005078) (lf 3342675) (lf 1071977664975962192) (lf 1261038684137005078)) (node (lf 7583834161) (lf 9150296715071022415900) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 9298276032309361573990) (lf 14295916691) (lf 14295916691)) (node (lf 13577380161132323242032) (lf 8781713105571002810380) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 52229017165851) (lf 3539325) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639541) (lf 9298275991627431346204) (lf 8120639541) (lf 8120639541)) (node (lf 6376104027) (lf 135799618797588) (lf 6376104027) (lf 6376104027)) (node (lf 2023639) (lf 140747018862606) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1220741) (lf 116061638510497148122693696) (lf 8117360113933724549152) (lf 1220741)) (node (lf 125905692598437) (lf 878300895061114926) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664705568816) (lf 7896161321232462676012) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6913040483) (lf 135804584968272) (lf 6913040483) (lf 6913040483))) (node (node (lf 5570207763) (lf 3359023) (lf 8781532981377116962864) (lf 5570207763)) (node (lf 97318390243469) (lf 1144030866671910996) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925327) (lf 9371846814931498893376) (lf 1925327) (lf 1925327)) (node (lf 110016382146554406048989228) (lf 9445453618654073847820) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 32437673615379) (lf 3162463) (lf 32437673615379) (lf 32437673615379)) (node (lf 1080969475564880040) (lf 7822194192156302082076) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 121510330785941) (lf 1112479277309526028) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007699) (lf 8117261024846317568014) (lf 1007699) (lf 1007699))) (node (node (lf 105014032031887) (lf 954870333587488792) (lf 105014032031887) (lf 105014032031887)) (node (lf 9150449853405299277976) (lf 8265096195010743402526) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555767837) (lf 806241101060374560) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 9445453623052120358932) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11208351879) (lf 141303956119745) (lf 8707755003485306273824) (lf 11208351879)) (node (lf 11342766215) (lf 954870335466537012) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 8855464070661142249516) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681061) (lf 16577839214) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 83418980840616371656237060) (lf 3522871) (lf 129754184122416) (lf 83418980840616371656237060)) (node (lf 12819243183) (lf 1080989262411497483) (lf 12819243183) (lf 12819243183)) (node (lf 14832738501) (lf 8855464086054305038408) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574823) (lf 96766418878476) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143888236557) (lf 3244397) (lf 18143888236557) (lf 18143888236557)) (node (lf 101716973625493) (lf 7822257242551085383708) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 1112519959240359948) (lf 14430134471) (lf 14430134471)) (node (lf 1859763) (lf 738668409583337486) (lf 1859763) (lf 1859763))) (node (node (lf 35736342749209) (lf 900827138327379996) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980123835) (lf 8855211866882985787432) (lf 16980123835) (lf 16980123835)) (node (lf 9298167940976811278492) (lf 1112518861070893088) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599021) (lf 891794095449096212) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 122891) (lf 3244301) (lf 130852622024736) (lf 122891)) (node (lf 11879653543) (lf 1080971125435793466) (lf 11879653543) (lf 11879653543)) (node (lf 97926681115943859833552900) (lf 9371846805035894243374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143526599) (lf 8781289767206029213708) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5838725143) (lf 3227973) (lf 8707854102468317904964) (lf 5838725143)) (node (lf 26941189365801) (lf 1144052856904466556) (lf 26941189365801) (lf 26941189365801)) (node (lf 6375989263) (lf 9372081013107238862932) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017710) (lf 999876089399083020) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537361557) (lf 3252619) (lf 10537361557) (lf 10537361557)) (node (lf 1515671) (lf 8855392004271011168284) (lf 1515671) (lf 1515671)) (node (lf 15101239497) (lf 1112510063769780238) (lf 15101239497) (lf 15101239497)) (node (lf 16712114389) (lf 891790796914212878) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863954589) (lf 1026907583170502686) (lf 123705863954589) (lf 123705863954589)) (node (lf 16979959965) (lf 9371900844932887904296) (lf 16979959965) (lf 16979959965)) (node (lf 140202699579551) (lf 891811144321777712) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634616894) (lf 87971265249306) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1597575) (lf 70927023743041) (lf 8707854079378573721626) (lf 1597575)) (node (lf 29140078338083) (lf 878300894926897196) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575583) (lf 9371783753541599313964) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976316379168) (lf 1062957276212330564) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 3288457229) (lf 3490077) (lf 120957285662756) (lf 3288457229)) (node (lf 11068532859376786243596) (lf 1117002671837872200) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1646791) (lf 9150539925943575281722) (lf 1646791) (lf 1646791)) (node (lf 2056427) (lf 84671790792716) (lf 2056427) (lf 2056427))) (node (node (lf 10805780631) (lf 3490133) (lf 15838576720) (lf 10805780631)) (node (lf 132503030849709) (lf 6420223628153316507676) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995625029) (lf 9372081028500401651824) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107185) (lf 6051198666989325418510) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86441664369572614550798358) (lf 3441023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120639529) (lf 9150341752166807830558) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 1112477079225761818) (lf 14967087323) (lf 14967087323)) (node (lf 1693419988264583224) (lf 693635711844433940) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 11074117765) (lf 141304358969585) (lf 8781442900588476366880) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 954870335063883822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806492703664302850080) (lf 9150539918246993887276) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 15369789603) (lf 2023504) (lf 15369789603) (lf 15369789603))) (node (node (lf 10403111059) (lf 3309873) (lf 108863462883376) (lf 10403111059)) (node (lf 130304007577741) (lf 1080981571400237142) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053962173398220994) (lf 9371954901322555981888) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104396091627) (lf 738667310071709708) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85232590957988797898440714) (lf 3342687) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 483379) (lf 8855211860285916020764) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 891789696731340812) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 6493974567954688507918) (lf 2056437) (lf 2056437))) (node (node (lf 7010483411371519295630) (lf 1035935126880305176) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11585104751532957909018) (lf 8855446048566051340318) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105181121531399715726983244) (lf 891811143248035872) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114816699) (lf 90169885884436) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11342651527) (lf 9482770506747171569856) (lf 10738073632) (lf 11342651527)) (node (lf 11745419399) (lf 1035935128759353396) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933327044768) (lf 9298194935630231552044) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307497435301) (lf 5460875833932270125068) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 99516071190661) (lf 3473723) (lf 9445804919216218685488) (lf 99516071190661)) (node (lf 131403519221927) (lf 1135032463510175844) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738445) (lf 9372081006510169096264) (lf 14832738445) (lf 14832738445)) (node (lf 61030076833839) (lf 882782498147827724) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 51129237069837) (lf 3211631) (lf 51129237069837) (lf 51129237069837)) (node (lf 9002839869819446395028) (lf 9371783744745506291740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 806232303759261710) (lf 14430036119) (lf 14430036119)) (node (lf 8389599349) (lf 7231916388498450808846) (lf 8389599349) (lf 8389599349))) (node (node (lf 53330676293663) (lf 1026927927893983260) (lf 53330676293663) (lf 53330676293663)) (node (lf 12550774941) (lf 7822203205952626606120) (lf 12550774941) (lf 12550774941)) (node (lf 69825498701915) (lf 882803944261713956) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249050861) (lf 9932767252) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 81000834017453136196747268) (lf 3162383) (lf 792723699739787300) (lf 81000834017453136196747268)) (node (lf 828759099802173604) (lf 900827140743299136) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8412670172895966150788) (lf 8855446057362144362542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108012517094375590) (lf 6051198665889813790732) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14429659287) (lf 3162439) (lf 140750642741316) (lf 14429659287)) (node (lf 3288719401) (lf 7084360455804573614104) (lf 3288719401) (lf 3288719401)) (node (lf 13893165199) (lf 8855464099248444571744) (lf 13893165199) (lf 13893165199)) (node (lf 9372022478413690945710) (lf 1152998479011381260) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521223348365) (lf 3449251) (lf 88521223348365) (lf 88521223348365)) (node (lf 1466519) (lf 9298122869240100470812) (lf 1466519) (lf 1466519)) (node (lf 14295834777) (lf 16577052686) (lf 14295834777) (lf 14295834777)) (node (lf 16980549813) (lf 999877188910710798) (lf 16980549813) (lf 16980549813))) (node (node (lf 106113677893785) (lf 1116999920575774750) (lf 106113677893785) (lf 106113677893785)) (node (lf 1135012671697289372) (lf 9372062974519473537064) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 9371954918371161129118) (lf 135801497845808) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887615) (lf 7231916395095520575514) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 873787397950718084) (lf 70926889590849) (lf 7231862355198526914592) (lf 873787397950718084)) (node (lf 55528894341157) (lf 963877534184423468) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 7822320301741961707564) (lf 17114325179) (lf 17114325179)) (node (lf 15101321377) (lf 108863664291910) (lf 15101321377) (lf 15101321377))) (node (node (lf 5436219407) (lf 3309861) (lf 130852890460196) (lf 5436219407)) (node (lf 15906250925) (lf 1144024269602144328) (lf 15906250925) (lf 15906250925)) (node (lf 876635) (lf 9150620990736868098106) (lf 876635) (lf 876635)) (node (lf 59930565189677) (lf 7231844329804901122060) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10805780629) (lf 3424599) (lf 129757136912476) (lf 10805780629)) (node (lf 106114751766697) (lf 8486258964412544385052) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327672045589) (lf 806222408020246540) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837104) (lf 8117234003248553295886) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 105014166282395) (lf 878287699444989976) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416622745) (lf 8264916051025648255006) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 84667764465690) (lf 14967070931) (lf 14967070931)) (node (lf 17249018041) (lf 6493974571253223391252) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 13221798021) (lf 141304358904001) (lf 8191237162221244547104) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 1035935128356700206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 9150548925446248644652) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162520133) (lf 135805658841168) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 29139004497941) (lf 3473717) (lf 11811815472) (lf 29139004497941)) (node (lf 15906218125) (lf 1026943873429831776) (lf 15906218125) (lf 15906218125)) (node (lf 7315529805) (lf 9372026958916594040896) (lf 7315529805) (lf 7315529805)) (node (lf 139104127590573) (lf 8707601870102859120652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 102815008776339) (lf 3539297) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466531) (lf 6862972507520915324956) (lf 1466531) (lf 1466531)) (node (lf 134705007206549) (lf 135799081926668) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056439) (lf 8117288046444081840142) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627843072142) (lf 1144021517937393688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1532059) (lf 9150666011339979096094) (lf 1532059) (lf 1532059)) (node (lf 121510733455517) (lf 135800424103968) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 792714903646765076) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13490266265) (lf 3162371) (lf 8191345248612301635616) (lf 13490266265)) (node (lf 1384489) (lf 1144021519816441908) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 9298276000423524368428) (lf 1630403) (lf 1630403)) (node (lf 1062975421309026468) (lf 6493893502061884063756) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7822122132367603810436) (lf 3375425) (lf 8707755023276515573828) (lf 7822122132367603810436)) (node (lf 11745419407) (lf 1135033563021803622) (lf 11745419407) (lf 11745419407)) (node (lf 5436465223) (lf 9298185950421209350228) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567638062) (lf 8707745985290935238668) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 51129237020685) (lf 3441009) (lf 51129237020685) (lf 51129237020685)) (node (lf 417831) (lf 7822320292945868685340) (lf 417831) (lf 417831)) (node (lf 16711868629) (lf 806241099852414990) (lf 16711868629) (lf 16711868629)) (node (lf 8389566565) (lf 8191147080333092323342) (lf 8389566565) (lf 8389566565))) (node (node (lf 6509830173) (lf 1135014318951071772) (lf 6509830173) (lf 6509830173)) (node (lf 12953493661) (lf 9150422822457658785832) (lf 12953493661) (lf 12953493661)) (node (lf 69825364418591) (lf 135800692539428) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980484317) (lf 120956211920916) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 112161730035853) (lf 3227925) (lf 8781442902787499622436) (lf 112161730035853)) (node (lf 12550791331) (lf 1026927930309902400) (lf 12550791331) (lf 12550791331)) (node (lf 98531217785703672605851654) (lf 9298194936729743179822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 8117234002149041668108) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429708439) (lf 3260747) (lf 120959567364166) (lf 14429708439)) (node (lf 35737416605737) (lf 8855446045267516456984) (lf 35737416605737) (lf 35737416605737)) (node (lf 1071978770998018190) (lf 9298240000213807661152) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946225) (lf 9445723834631716569100) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 121506840682637) (lf 3187075) (lf 121506840682637) (lf 121506840682637)) (node (lf 1368215) (lf 9371954881531346681884) (lf 1368215) (lf 1368215)) (node (lf 16711950489) (lf 1153057303823384590) (lf 16711950489) (lf 16711950489)) (node (lf 9298276040562678857908) (lf 1152999578523009038) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 864779649745649816) (lf 878300894658461736) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592315) (lf 8855220876281263800364) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051153) (lf 11811577904) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099733975230) (lf 96767358402586) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841393) (lf 8117459189826991996954) (lf 77978150488493595035746308)) (node (lf 1008911880453062808) (lf 1008913530189774888) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341791) (lf 7379535393577343860780) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329633) (lf 1112519961656279088) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 81605370723245044522893318) (lf 3490073) (lf 8707745998485074772004) (lf 81605370723245044522893318)) (node (lf 128655344124066) (lf 1144021520621748288) (lf 128655344124066) (lf 128655344124066)) (node (lf 8486430125394151096454) (lf 9371846808334429126708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726115) (lf 9445399575458545303564) (lf 15906726115) (lf 15906726115))) (node (node (lf 1261025489527685140) (lf 3244369) (lf 999920069864292432) (lf 1261025489527685140)) (node (lf 4362477609) (lf 7895918118056491204636) (lf 4362477609) (lf 4362477609)) (node (lf 5839167571) (lf 9150666049822886068324) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186161) (lf 129751768203276) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 8117288054694580748428) (lf 3441021) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362543157) (lf 9150666010240467468316) (lf 4362543157) (lf 4362543157)) (node (lf 1117010369560772760) (lf 882803943187972116) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2040055) (lf 8781650056275731136526) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4630683653) (lf 70926621089857) (lf 7231916398394055458848) (lf 4630683653)) (node (lf 125905424130211) (lf 1116999921515298860) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862534705) (lf 9150485875051465343020) (lf 70922862534705) (lf 70922862534705)) (node (lf 17248821409) (lf 135804450734160) (lf 17248821409) (lf 17248821409))) (node (node (lf 1225005489071439884) (lf 3522857) (lf 8191237171017337569328) (lf 1225005489071439884)) (node (lf 1941677) (lf 1080980471888609364) (lf 1941677) (lf 1941677)) (node (lf 1925325) (lf 9298276008120105762874) (lf 1925325) (lf 1925325)) (node (lf 68726792429613) (lf 87970325725196) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1515673) (lf 3244381) (lf 1515673) (lf 1515673)) (node (lf 8855301943827497320616) (lf 6420241642551826022428) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804051) (lf 806232303625043980) (lf 14832804051) (lf 14832804051)) (node (lf 1007733) (lf 6493947546356924235790) (lf 1007733) (lf 1007733))) (node (node (lf 122606352326799) (lf 878304192119652376) (lf 122606352326799) (lf 122606352326799)) (node (lf 12416524441) (lf 9297942726354516951070) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 806234503990509600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 87970862596116) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1368199) (lf 141304224686305) (lf 891800692518862880) (lf 1368199)) (node (lf 6912598055) (lf 878304193998700596) (lf 6912598055) (lf 6912598055)) (node (lf 12953460897) (lf 9150593961442522431532) (lf 12953460897) (lf 12953460897)) (node (lf 13134604257418382426148) (lf 16577708126) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 83418980732527781374738436) (lf 3424567) (lf 8707854091473201627184) (lf 83418980732527781374738436)) (node (lf 11142328850567662002214) (lf 1135030264486920288) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315628109) (lf 9371909869724328706120) (lf 7315628109) (lf 7315628109)) (node (lf 9298226494919463764140) (lf 792710505600253964) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 981886983952621714) (lf 3457383) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93091568007182266614972436) (lf 9297942725255005323292) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419007622332438) (lf 1062947927746248716) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056403) (lf 9445453619753585475598) (lf 2056403) (lf 2056403))) (node (node (lf 35736342749213) (lf 878300893853155356) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953542837) (lf 6862963506918730334248) (lf 12953542837) (lf 12953542837)) (node (lf 9298167940976811344076) (lf 12013797408) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 14020102025498824900700) (lf 882786896194338836) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 109962438312070) (lf 3547567) (lf 8707863089876363362336) (lf 109962438312070)) (node (lf 1333096279248805926) (lf 1008913531397734458) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 97926681115943860034904130) (lf 9297996778346138517550) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 61029808136231) (lf 8190993956846249820172) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1237015) (lf 3547567) (lf 1071964470836330564) (lf 1237015)) (node (lf 131403384938639) (lf 1144046259834699888) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731143) (lf 9372026969911710318676) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 8191246158425383026700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88521223397517) (lf 3424627) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515699) (lf 9371846795140289593372) (lf 1515699) (lf 1515699)) (node (lf 16711868617) (lf 78070694699022) (lf 16711868617) (lf 16711868617)) (node (lf 7852433461) (lf 8117450176030667472910) (lf 7852433461) (lf 7852433461))) (node (node (lf 87046201075363972919820312) (lf 900827138461597726) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12148121757) (lf 8855392010868080934952) (lf 12148121757) (lf 12148121757)) (node (lf 140202833862871) (lf 882803945067020336) (lf 140202833862871) (lf 140202833862871)) (node (lf 69826438225983) (lf 9445804903823055896596) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 1597573) (lf 70927023808609) (lf 10335420442) (lf 1597573)) (node (lf 1368227) (lf 1135014319756378152) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 8855274919476792344620) (lf 8523341855) (lf 8523341855)) (node (lf 70925010214945) (lf 999906881429028932) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 113261375897743) (lf 3244315) (lf 11006509092) (lf 113261375897743)) (node (lf 59926672416781) (lf 1026930679290298440) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453701) (lf 9372026952319524274228) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846282987) (lf 693631313797922828) (lf 16846282987) (lf 16846282987))) (node (node (lf 1261038684137005076) (lf 3375445) (lf 14898937936) (lf 1261038684137005076)) (node (lf 91882494649641645491191848) (lf 9297870667660967264284) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430134419) (lf 9372081023002843512934) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323012656) (lf 9445804899425009385484) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 52229017165839) (lf 3359103) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543145) (lf 9372062967922403770396) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 12013699092) (lf 6241869851) (lf 6241869851)) (node (lf 2039929) (lf 5903651739295679725588) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1351813) (lf 141304359002361) (lf 8191147090228696973344) (lf 1351813)) (node (lf 125906229469349) (lf 878304193596047406) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806492703664705568800) (lf 8265096202707324796972) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181475939) (lf 655411) (lf 7181475939) (lf 7181475939))) (node (node (lf 10134659219) (lf 3440943) (lf 891809488611885104) (lf 10134659219)) (node (lf 130304007577765) (lf 1008923977362178134) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794243) (lf 8855446067257749012544) (lf 1794243) (lf 1794243)) (node (lf 110016824881924623630434348) (lf 6493992581253686394892) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 85231410240267290920763402) (lf 3211615) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1080969475564863656) (lf 8264916049926136627228) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832804037) (lf 806241099718197260) (lf 14832804037) (lf 14832804037)) (node (lf 679987) (lf 84671925010446) (lf 679987) (lf 679987))) (node (node (lf 122606218076303) (lf 963877532842246168) (lf 122606218076303) (lf 122606218076303)) (node (lf 1531963) (lf 8855392005370522796062) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 1112485875721568288) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 6493992585651732906004) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355835527) (lf 141303419248833) (lf 8781541979780278698016) (lf 13355835527)) (node (lf 15503532199) (lf 963877534721294388) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 9150611975841031946284) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909316706469) (lf 1071986465699643500) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 99516071190675) (lf 3359035) (lf 130853695766576) (lf 99516071190675)) (node (lf 11879702671) (lf 1080989262411497539) (lf 11879702671) (lf 11879702671)) (node (lf 15906480325) (lf 9371972920119112007752) (lf 15906480325) (lf 15906480325)) (node (lf 62129856897071) (lf 8707655913298387664908) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 51129505521691) (lf 3260781) (lf 51129505521691) (lf 51129505521691)) (node (lf 12148056213) (lf 8855274910680699322396) (lf 12148056213) (lf 12148056213)) (node (lf 14430134423) (lf 1153019920293822476) (lf 14430134423) (lf 14430134423)) (node (lf 1728691) (lf 8117306060842591354894) (lf 1728691) (lf 1728691))) (node (node (lf 53328528793625) (lf 954870333855924252) (lf 53328528793625) (lf 53328528793625)) (node (lf 12550840493) (lf 9150359772062875484200) (lf 12550840493) (lf 12550840493)) (node (lf 9298154428528259072156) (lf 1112519960582537248) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980599005) (lf 108861583835156) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 221195) (lf 3260685) (lf 140748226822176) (lf 221195)) (node (lf 11879653541) (lf 1116999922454822970) (lf 11879653541) (lf 11879653541)) (node (lf 7822338331541218279556) (lf 8265096203806836424750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 9445372553860781031436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10268893331) (lf 3260741) (lf 122058944790596) (lf 10268893331)) (node (lf 3288719405) (lf 7084252369413516525592) (lf 3288719405) (lf 3288719405)) (node (lf 7449731087) (lf 8855446079352376918102) (lf 7449731087) (lf 7449731087)) (node (lf 8855513644349823500462) (lf 9395896332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537361549) (lf 3375481) (lf 10537361549) (lf 10537361549)) (node (lf 2023609) (lf 9150539909450900865052) (lf 2023609) (lf 2023609)) (node (lf 16711950549) (lf 1112511163281424398) (lf 16711950549) (lf 16711950549)) (node (lf 16712114357) (lf 8191246159524894654478) (lf 16712114357) (lf 16712114357))) (node (node (lf 106113677910169) (lf 1026927928028200990) (lf 106113677910169) (lf 106113677910169)) (node (lf 864793395117523100) (lf 9298167911833444024360) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 9371954918371161194702) (lf 1112497971423395888) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985967) (lf 7231862351899992031258) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1335443) (lf 70927023611969) (lf 129752707727386) (lf 1335443)) (node (lf 29140078370853) (lf 878304193461829676) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 7379562415175108132908) (lf 17114341567) (lf 17114341567)) (node (lf 15101321437) (lf 1112518863486812228) (lf 15101321437) (lf 15101321437))) (node (node (lf 5435940877) (lf 3490079) (lf 8707854084876131860516) (lf 5435940877)) (node (lf 11879686309) (lf 1135017070347386952) (lf 11879686309) (lf 11879686309)) (node (lf 1646789) (lf 9298113878533520130106) (lf 1646789) (lf 1646789)) (node (lf 1941613) (lf 8707556834106585333772) (lf 1941613) (lf 1941613))) (node (node (lf 10805780631) (lf 3539285) (lf 15972810832) (lf 10805780631)) (node (lf 106114751783081) (lf 6862945485923151052828) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995624981) (lf 9372081032898448162936) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419363505) (lf 6493920524759159963662) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86441664369572614550765582) (lf 3506559) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8120639513) (lf 9297915704756752678942) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 792718200235491354) (lf 14832853203) (lf 14832853203)) (node (lf 1693423836756623416) (lf 8117261028144852451348) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 13221601413) (lf 141304358969569) (lf 7305793446681575456800) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 963877534318641198) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575601) (lf 9298113870836938735660) (lf 12953575601) (lf 12953575601)) (node (lf 15504007331) (lf 129754385449040) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161207443) (lf 3375413) (lf 8707755012281399296048) (lf 14161207443)) (node (lf 11611185293) (lf 1117010368419266646) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 8855464081656258527296) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 8117306059743079727116) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85232590957989897410068490) (lf 3375457) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 417811) (lf 9150359765465805717532) (lf 417811) (lf 417811)) (node (lf 14295802005) (lf 76971183071244) (lf 14295802005) (lf 14295802005)) (node (lf 2007267) (lf 7231844330904412749838) (lf 2007267) (lf 2007267))) (node (node (lf 8191075032088930599054) (lf 1080971123154092056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564859) (lf 9298167906335885885470) (lf 1564859) (lf 1564859)) (node (lf 105180088500219139439820828) (lf 1112497970349654048) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9372081034554964132026) (lf 8707601874500905631764) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 11342651525) (lf 9482770506746634698944) (lf 1062937480238071840) (lf 11342651525)) (node (lf 15503581351) (lf 1080971125033140276) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 9150666019036560490540) (lf 565315) (lf 565315)) (node (lf 134705543946405) (lf 5682236762817187397644) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 117110136316053) (lf 3506491) (lf 891820483728162884) (lf 117110136316053)) (node (lf 105015240155279) (lf 1144039662764933220) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480269) (lf 8412724220483030745172) (lf 15906480269) (lf 15906480269)) (node (lf 69826438291503) (lf 8117450174931155845132) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143888187405) (lf 3260783) (lf 18143888187405) (lf 18143888187405)) (node (lf 516153) (lf 7822284264148849655836) (lf 516153) (lf 516153)) (node (lf 9076798001593970114710) (lf 1112477078420455438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 7305703364793423233038) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214830105) (lf 1035935127148740636) (lf 2214830105) (lf 2214830105)) (node (lf 16980074669) (lf 9297942731852075089960) (lf 16980074669) (lf 16980074669)) (node (lf 69825498701911) (lf 1112496871106445348) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249050845) (lf 1062930883168305172) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 94568470126724) (lf 3211535) (lf 8117360116132747804708) (lf 94568470126724)) (node (lf 11745468579) (lf 954870336271843392) (lf 11745468579) (lf 11745468579)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 6493920523659648335884) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10671546515) (lf 3162443) (lf 999907975236288582) (lf 10671546515)) (node (lf 62125695688745) (lf 7822284261949826400280) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040845519) (lf 9298185957018279116896) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 8191345237617185357836) (lf 1974385) (lf 1974385))) (node (node (lf 10805813397) (lf 3473785) (lf 10805813397) (lf 10805813397)) (node (lf 1564839) (lf 9371909845535072895004) (lf 1564839) (lf 1564839)) (node (lf 16711852185) (lf 1062947927880466446) (lf 16711852185) (lf 16711852185)) (node (lf 16443547861) (lf 9530114062) (lf 16443547861) (lf 16443547861))) (node (node (lf 123705863938201) (lf 1135014319085289502) (lf 123705863938201) (lf 123705863938201)) (node (lf 1135009372759752860) (lf 9372080988917983051816) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 9371954918370892693662) (lf 1112510066051481648) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140203773386943) (lf 7305703371390492999706) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1409392645) (lf 70926889525345) (lf 7305649331493499338784) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 1008913530458210348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 8265042159511796252716) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490593) (lf 13289021510) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 3288604685) (lf 3375401) (lf 140748495257636) (lf 3288604685)) (node (lf 1417381) (lf 963886881576763476) (lf 1417381) (lf 1417381)) (node (lf 99740291233317385855844362) (lf 9298194943326812946490) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 68726792478765) (lf 7305631306099873546252) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12416393365) (lf 3490135) (lf 140752253354076) (lf 12416393365)) (node (lf 132503030833321) (lf 8855193845887406506012) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308438262509879364) (lf 1112467182681440268) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507124990128) (lf 81373390077966) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 122606352326811) (lf 878288798956634136) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622837) (lf 8855211861385427648542) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 98416626106394) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 7231844334202947633172) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 107762877497376) (lf 1105927)) (node (lf 8412526040113757855876) (lf 1080971124630487086) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744817) (lf 9298122878036193493036) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162520101) (lf 140754065293392) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 46731190542357) (lf 3506485) (lf 1062946276331094064) (lf 46731190542357)) (node (lf 1433647) (lf 1035951072684589152) (lf 1433647) (lf 1433647)) (node (lf 5436448781) (lf 9298276011418640646208) (lf 5436448781) (lf 5436448781)) (node (lf 9298240007368016167116) (lf 8781388846397831544844) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 837756402579759250) (lf 3457381) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466515) (lf 7822203199355556839452) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 1112510063635562508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023651) (lf 8191075022739054264334) (lf 2023651) (lf 2023651))) (node (node (lf 8191210140077751713934) (lf 878288799225069596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056379) (lf 9298239963929923944478) (lf 2056379) (lf 2056379)) (node (lf 139103322218709) (lf 990890335050367008) (lf 139103322218709) (lf 139103322218709)) (node (lf 14020102025499227619436) (lf 8117360107336654782484) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 92369178378372) (lf 3227907) (lf 120957017227296) (lf 92369178378372)) (node (lf 10920724719606218145828) (lf 878307492936286266) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1728707) (lf 9372062976718496792620) (lf 1728707) (lf 1728707)) (node (lf 1099004218327990436) (lf 7231763265011608305676) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7822230220957885309074) (lf 3408193) (lf 990899676335702084) (lf 7822230220957885309074)) (node (lf 16040452263) (lf 1144040762276560998) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 9150621005030519259220) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 8781532961585907662860) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10477894764999764770828) (lf 3457393) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516135) (lf 8265042150715703230492) (lf 516135) (lf 516135)) (node (lf 14430150809) (lf 1112485874513608718) (lf 14430150809) (lf 14430150809)) (node (lf 8389566549) (lf 96766553096206) (lf 8389566549) (lf 8389566549))) (node (node (lf 4362346521) (lf 1144021518205829148) (lf 4362346521) (lf 4362346521)) (node (lf 16980123829) (lf 9297996775047603634216) (lf 16980123829) (lf 16980123829)) (node (lf 105785658228184424664186958) (lf 1112510065246175268) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513900345131228) (lf 8707854076080038838292) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 918828892453707908) (lf 3277077) (lf 882795692287361060) (lf 918828892453707908)) (node (lf 102266259734690) (lf 1035935129564659776) (lf 102266259734690) (lf 102266259734690)) (node (lf 98531217821735768159698950) (lf 9372026949020989390894) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742819) (lf 8191020978444014092300) (lf 7315742819) (lf 7315742819))) (node (node (lf 14429642887) (lf 3293515) (lf 122059079008326) (lf 14429642887)) (node (lf 3288703017) (lf 8855464059666025971736) (lf 3288703017) (lf 3288703017)) (node (lf 6510223433) (lf 9372026976508780085344) (lf 6510223433) (lf 6510223433)) (node (lf 70926084202577) (lf 122055186694156) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (node (lf 2023591) (lf 8855464061865049227292) (lf 2023591) (lf 2023591)) (node (lf 16711753881) (lf 1112473780288176148) (lf 16711753881) (lf 16711753881)) (node (lf 991351) (lf 8191345238716696985614) (lf 991351) (lf 991351))) (node (node (lf 1008894837821505688) (lf 878307491728326696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592303) (lf 9150368781461153497132) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329693) (lf 12013928496) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881518900173848766) (lf 8707655920994969059354) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 1106053) (lf 70927023841377) (lf 108861986488346) (lf 1106053)) (node (lf 1335331) (lf 1026927928699289640) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 7822257251347178405932) (lf 8523341883) (lf 8523341883)) (node (lf 70925010313297) (lf 891820490371940420) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 95668115988614) (lf 3522841) (lf 108862657576996) (lf 95668115988614)) (node (lf 1417261) (lf 954873085252239432) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 8855446060660679245876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 5903651734897633214476) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428900450345598996) (lf 3293521) (lf 14764703824) (lf 10330428900450345598996)) (node (lf 62126769446953) (lf 8264852999531353325596) (lf 62126769446953) (lf 62126769446953)) (node (lf 102157552558725185994768402) (lf 9298240002412830916708) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722499121) (lf 130851279847436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1302559) (lf 3473789) (lf 1302559) (lf 1302559)) (node (lf 3825639465) (lf 9298239962830412316700) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253129368) (lf 1112496870032703508) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2089207) (lf 129751902421006) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4630814725) (lf 70926620958785) (lf 7305703374689027883040) (lf 4630814725)) (node (lf 125906229436579) (lf 1135014320024813612) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862469153) (lf 9298059827641410191404) (lf 70922862469153) (lf 70922862469153)) (node (lf 1153045214564941984) (lf 122052099571763) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1204243) (lf 3440941) (lf 107763951239216) (lf 1204243)) (node (lf 15906218125) (lf 1117009268907638868) (lf 15906218125) (lf 15906218125)) (node (lf 1695939) (lf 9372062984415078187066) (lf 1695939) (lf 1695939)) (node (lf 110016824881924623630630988) (lf 8707583855704349605900) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1269787) (lf 3277149) (lf 1269787) (lf 1269787)) (node (lf 1080961229026328744) (lf 6862963500321660567580) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916741) (lf 1112477078286237708) (lf 14295916741) (lf 14295916741)) (node (lf 958547) (lf 7231817309306648477710) (lf 958547) (lf 958547))) (node (node (lf 122608365609119) (lf 878307490654584856) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622825) (lf 8265042151815214858270) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 1112479278651703328) (lf 1810525) (lf 1810525)) (node (lf 8523833451) (lf 8707583860102396117012) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1630343) (lf 141303956250849) (lf 8117459193125526880288) (lf 1630343)) (node (lf 11342766243) (lf 878307492533633076) (lf 11342766243) (lf 11342766243)) (node (lf 17248559281) (lf 9298167914032467279916) (lf 17248559281) (lf 17248559281)) (node (lf 13134604253569890156580) (lf 16577822828) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 83418980840614172431630340) (lf 3473719) (lf 122057602613296) (lf 83418980840614172431630340)) (node (lf 91277957943850287122137102) (lf 1144037463741677664) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241755149) (lf 8855446071655795523656) (lf 6241755149) (lf 6241755149)) (node (lf 9298240007367613317292) (lf 8117360102938608271372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1286173) (lf 3539303) (lf 1286173) (lf 1286173)) (node (lf 12416622757) (lf 9371729701549977747484) (lf 12416622757) (lf 12416622757)) (node (lf 12618104422856248573974) (lf 1112518859728715788) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056371) (lf 6493992582353198022670) (lf 2056371) (lf 2056371))) (node (node (lf 53328528793629) (lf 878304192388087836) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953542829) (lf 7822194198753371848744) (lf 12953542829) (lf 12953542829)) (node (lf 8265136760400524181660) (lf 16577200160) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17249050875) (lf 8117450179329202356244) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 109962438312068) (lf 3383707) (lf 8781650066171335786528) (lf 109962438312068)) (node (lf 1333096279248805924) (lf 1026927929907249210) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 97926090784102505085681668) (lf 8855301942174068244526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219110) (lf 78074720927756) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2080579607) (lf 3178821) (lf 1153029265336959044) (lf 2080579607)) (node (lf 8781505959783715618958) (lf 1135043458626453624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302181903) (lf 9298276022413756923988) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452463) (lf 108861046964236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805813403) (lf 3506547) (lf 10805813403) (lf 10805813403)) (node (lf 1564857) (lf 8265096193911231774748) (lf 1564857) (lf 1564857)) (node (lf 14430052505) (lf 98415820800014) (lf 14430052505) (lf 14430052505)) (node (lf 16980582645) (lf 107761669537806) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357631641) (lf 954870333990141982) (lf 88521357631641) (lf 88521357631641)) (node (lf 16980025517) (lf 9150539916047970631720) (lf 16980025517) (lf 16980025517)) (node (lf 123710025162911) (lf 1112496871911751728) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634747998) (lf 7305631313796454940698) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204359) (lf 70927023808577) (lf 1062934181703188506) (lf 1204359)) (node (lf 1859747) (lf 1144021519011135528) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 9150422824656682041388) (lf 12953575611) (lf 12953575611)) (node (lf 12987084341976450695200) (lf 13154803780) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 927837191354310790) (lf 3277083) (lf 1062939679261327396) (lf 927837191354310790)) (node (lf 59926403915789) (lf 1035937878545055816) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 9371846811632964010042) (lf 13490512069) (lf 13490512069)) (node (lf 1958123) (lf 8117261023746805940236) (lf 1958123) (lf 1958123))) (node (node (lf 10268893333) (lf 3391829) (lf 1062971565098647632) (lf 10268893333)) (node (lf 97318524526761) (lf 9371657643955939688476) (lf 97318524526761) (lf 97318524526761)) (node (lf 8043744303020015894674) (lf 9298276037806919712880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132188794928) (lf 5682263785514463297550) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 52228882915343) (lf 3383707) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362543129) (lf 9372080982320913285148) (lf 4362543129) (lf 4362543129)) (node (lf 8255168603) (lf 16577101844) (lf 8255168603) (lf 8255168603)) (node (lf 1693423836756623476) (lf 7231817312605183361044) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 1613957) (lf 141304359002353) (lf 96767761055776) (lf 1613957)) (node (lf 125905424130181) (lf 878307492130979886) (lf 125905424130181) (lf 125905424130181)) (node (lf 11806492703664705503264) (lf 8412670155297269645356) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15504023779) (lf 1466448) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403094675) (lf 3457327) (lf 8117459201921619902512) (lf 10403094675)) (node (lf 11879686285) (lf 1026938375871692886) (lf 11879686285) (lf 11879686285)) (node (lf 1925315) (lf 9150593972437638709312) (lf 1925315) (lf 1925315)) (node (lf 110016824881924623227781164) (lf 7231862344203410636812) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 85232590831888008332066826) (lf 3277151) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466419) (lf 8412490002516081475612) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 1112485874379390988) (lf 16443482325) (lf 16443482325)) (node (lf 111830139851395718072385586) (lf 9445426598155821203470) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606218043535) (lf 1008913529116033048) (lf 122606218043535) (lf 122606218043535)) (node (lf 1414164371814629402) (lf 9150539910550412492830) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 68725718556749) (lf 882803943993278496) (lf 68725718556749) (lf 68725718556749)) (node (lf 17114816747) (lf 7231862348601457147924) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13355901063) (lf 9482770506747171700960) (lf 990879885126402080) (lf 13355901063)) (node (lf 11745419427) (lf 1008913530995081268) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695649) (lf 9298185928430976794668) (lf 141300197695649) (lf 141300197695649)) (node (lf 134706081079493) (lf 1153052358504087662) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 117108525670547) (lf 3391803) (lf 140749300564016) (lf 117108525670547)) (node (lf 16040468655) (lf 1080989267981631588) (lf 16040468655) (lf 16040468655)) (node (lf 13758931085) (lf 9371981927318366765128) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574767) (lf 8781442889593360089100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15944730714125) (lf 3309933) (lf 15944730714125) (lf 15944730714125)) (node (lf 16443154597) (lf 9150422815860589019164) (lf 16443154597) (lf 16443154597)) (node (lf 14967038151) (lf 1153057303689166860) (lf 14967038151) (lf 14967038151)) (node (lf 9224480056518695862450) (lf 90169483231246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4362346527) (lf 963877533110681628) (lf 4362346527) (lf 4362346527)) (node (lf 12550840477) (lf 9297933724652820332584) (lf 12550840477) (lf 12550840477)) (node (lf 9298167940976408625308) (lf 1153019921635999776) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249050869) (lf 990873288056635412) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1155085) (lf 3293453) (lf 8781713116566119088160) (lf 1155085)) (node (lf 12416524453) (lf 1135014320964337722) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 9150539919346505515054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846534) (lf 5682263784414951669772) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10671562903) (lf 3293509) (lf 129755526299716) (lf 10671562903)) (node (lf 62125695688749) (lf 8412490000317058220056) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966972615) (lf 9150621006130030886998) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 1062926485121794060) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 121506572230797) (lf 3408249) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564851) (lf 9298113862040845713436) (lf 1564851) (lf 1564851)) (node (lf 15101239449) (lf 9529876494) (lf 15101239449) (lf 15101239449)) (node (lf 16980549861) (lf 108861181181966) (lf 16980549861) (lf 16980549861))) (node (node (lf 123705863954585) (lf 1035935127282958366) (lf 123705863954585) (lf 123705863954585)) (node (lf 1135012671697354924) (lf 9298194933431208296488) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 8265145767599913156766) (lf 96762392371248) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985951) (lf 738675006653104154) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1597587) (lf 70926889590897) (lf 9445804907121590779930) (lf 1597587)) (node (lf 55528357437477) (lf 878307491996762156) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 8412580083304722071596) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 1071964475467087940) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 3288604687) (lf 3244321) (lf 122056797306916) (lf 3288604687)) (node (lf 1450157) (lf 1144024264971190283) (lf 1450157) (lf 1450157)) (node (lf 876621) (lf 9371900854828492554298) (lf 876621) (lf 876621)) (node (lf 68727060930667) (lf 6051252709085342334988) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1253527) (lf 3359063) (lf 17180917840) (lf 1253527)) (node (lf 132503030849705) (lf 7822176177757792567324) (lf 132503030849705) (lf 132503030849705)) (node (lf 64327672045637) (lf 16576544819) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347121) (lf 7231790287708884205582) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521357615255) (lf 3539327) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526453) (lf 7822194193255813709854) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 1112485875318915098) (lf 16846135515) (lf 16846135515)) (node (lf 17249018101) (lf 84672327663636) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 11074183301) (lf 141304358969537) (lf 882793493264105504) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 1008913530592428078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575585) (lf 9371900847131911159852) (lf 12953575585) (lf 12953575585)) (node (lf 8634112179769926238370) (lf 135805524607056) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7748434236364146507923) (lf 3391797) (lf 990888681219424304) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 1135024766928781398) (lf 15906218149) (lf 15906218149)) (node (lf 5436448837) (lf 9150666030031676768320) (lf 5436448837) (lf 5436448837)) (node (lf 132507057823917) (lf 8191093036038052151308) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87421711769747) (lf 3490145) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482931) (lf 9297933718055750565916) (lf 1482931) (lf 1482931)) (node (lf 16443416725) (lf 98415686582284) (lf 16443416725) (lf 16443416725)) (node (lf 2007251) (lf 7305631307199385174030) (lf 2007251) (lf 2007251))) (node (node (lf 8191210140627843104918) (lf 1116999920173121560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325083) (lf 8855464062964560855070) (lf 12819325083) (lf 12819325083)) (node (lf 105181121531399715726917660) (lf 87966299349024) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2072701) (lf 7231916391796985692180) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13490135173) (lf 9482770504547611443392) (lf 1071944679627030560) (lf 13490135173)) (node (lf 15503515783) (lf 1116999922052169780) (lf 15503515783) (lf 15503515783)) (node (lf 581699) (lf 9298239971626505338924) (lf 581699) (lf 581699)) (node (lf 1099008066820260036) (lf 5903597691702104670220) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 117110136348821) (lf 3522875) (lf 8117459212916736180292) (lf 117110136348821)) (node (lf 131404458762415) (lf 1080990367493259366) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062970472097415308) (lf 8855446078252865290324) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110621361578709332567834702) (lf 8191237151226128269324) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 51129505521685) (lf 3285391) (lf 51129505521685) (lf 51129505521685)) (node (lf 466983) (lf 8855301932278463594524) (lf 466983) (lf 466983)) (node (lf 15101255893) (lf 806234502782550030) (lf 15101255893) (lf 15101255893)) (node (lf 8121131093) (lf 792711605111881742) (lf 8121131093) (lf 8121131093))) (node (node (lf 35736342732825) (lf 1080971123422527516) (lf 35736342732825) (lf 35736342732825)) (node (lf 16980074653) (lf 7822257249148155150376) (lf 16980074653) (lf 16980074653)) (node (lf 53332690001951) (lf 90165322604580) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549869) (lf 1071938082557263892) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 112160656171140) (lf 3326223) (lf 8191147092427720228900) (lf 112160656171140)) (node (lf 12550791341) (lf 963877535526600768) (lf 12550791341) (lf 12550791341)) (node (lf 56630687899719) (lf 8855464071760653877294) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 7231790286609372577804) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429642899) (lf 3195211) (lf 13288210502) (lf 14429642899)) (node (lf 4362477615) (lf 8855337958876459368472) (lf 4362477615) (lf 4362477615)) (node (lf 14966972559) (lf 8855473106447699329120) (lf 14966972559) (lf 14966972559)) (node (lf 70926084202605) (lf 120955675049996) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 121506840682645) (lf 3506553) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564823) (lf 8412724189696705167388) (lf 1564823) (lf 1564823)) (node (lf 16711950537) (lf 1112518859862933518) (lf 16711950537) (lf 16711950537)) (node (lf 16443547829) (lf 1062927584633421838) (lf 16443547829) (lf 16443547829))) (node (node (lf 123708011454621) (lf 1144021518340046878) (lf 123708011454621) (lf 123708011454621)) (node (lf 1135012671294636188) (lf 7084333445201925619756) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 9371950412022486253726) (lf 999895880608145456) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106334) (lf 792718202181648410) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 2483134469) (lf 70926889525313) (lf 738678305187987488) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 1026927928967725100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 8412616112101741101100) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 16577511494) (lf 17248821469) (lf 17248821469))) (node (node (lf 5436088333) (lf 3408169) (lf 7305793455477668479024) (lf 5436088333)) (node (lf 11611185293) (lf 1008922877850550356) (lf 11611185293) (lf 11611185293)) (node (lf 1695949) (lf 9150666026733141884986) (lf 1695949) (lf 1695949)) (node (lf 68727060930661) (lf 720652911562194956) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1253525) (lf 3539287) (lf 129757271130206) (lf 1253525)) (node (lf 132504104607917) (lf 9150341751067296202780) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308438262509879316) (lf 1112470481216372748) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011731837104) (lf 9445399576558056931342) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88521357582479) (lf 878296495538143256) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526441) (lf 9150359766565317345310) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 135800021450778) (lf 14967070875) (lf 14967070875)) (node (lf 2056315) (lf 7305631310497920057364) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764852231) (lf 141304224751857) (lf 8707745996286051516448) (lf 4764852231)) (node (lf 1368103) (lf 1116999921649516590) (lf 1368103) (lf 1368103)) (node (lf 141300197744801) (lf 9371909854331165917228) (lf 141300197744801) (lf 141300197744801)) (node (lf 55531981545509) (lf 14765416540) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 46732801155093) (lf 3522869) (lf 1071953475720052784) (lf 46732801155093)) (node (lf 61026184060967) (lf 1080987063388209163) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241755205) (lf 9372062987713613070400) (lf 6241755205) (lf 6241755205)) (node (lf 9298240007368016167084) (lf 9445471633052583362572) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 981871590655615122) (lf 3359079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 8412499009715336232988) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1112511163147206668) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 87970459942926) (lf 2023635) (lf 2023635))) (node (node (lf 1318945) (lf 878294296783290396) (lf 1318945) (lf 1318945)) (node (lf 16845856923) (lf 9372026940224896368670) (lf 16845856923) (lf 16845856923)) (node (lf 123709890928797) (lf 1112510064977739808) (lf 123709890928797) (lf 123709890928797)) (node (lf 14020102025499227619420) (lf 8191147083631627206676) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 109961364422788) (lf 3326211) (lf 8707854082677108604960) (lf 109961364422788)) (node (lf 10920724719606218145828) (lf 900827140340645946) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1859779) (lf 9372080991117006307372) (lf 1859779) (lf 1859779)) (node (lf 9003074083391570215076) (lf 7305550241306580729868) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7822230218758660702340) (lf 3440961) (lf 999906875724660804) (lf 7822230218758660702340)) (node (lf 12819226767) (lf 1117024662070427760) (lf 12819226767) (lf 12819226767)) (node (lf 7449747535) (lf 9298194957620464107604) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735783) (lf 9445615748240659480588) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10478164982626875818004) (lf 3482023) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516119) (lf 8412616103305648078876) (lf 516119) (lf 516119)) (node (lf 15101255881) (lf 882803942785318926) (lf 15101255881) (lf 15101255881)) (node (lf 8389566517) (lf 8707655914397899292686) (lf 8389566517) (lf 8389566517))) (node (node (lf 6509830169) (lf 878300893987373086) (lf 6509830169) (lf 6509830169)) (node (lf 12953428125) (lf 9371846801737359360040) (lf 12953428125) (lf 12953428125)) (node (lf 105784551419033653416149022) (lf 12013830180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2089087) (lf 9445723839029763080212) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171471) (lf 3375385) (lf 8117450188125295378468) (lf 1171471)) (node (lf 128654538801314) (lf 1080971125838446656) (lf 128654538801314) (lf 128654538801314)) (node (lf 127008023060679) (lf 9298276001523035996206) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960547) (lf 81373255860236) (lf 7449960547) (lf 7449960547))) (node (node (lf 7895918115861830975622) (lf 3342667) (lf 8781650087062056714310) (lf 7895918115861830975622)) (node (lf 62125695672361) (lf 9298239960631389061144) (lf 62125695672361) (lf 62125695672361)) (node (lf 7583965257) (lf 9298276029010826690656) (lf 7583965257) (lf 7583965257)) (node (lf 70926084202545) (lf 8707863078881247084556) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10537312397) (lf 3375485) (lf 10537312397) (lf 10537312397)) (node (lf 2023575) (lf 9298185919634883772444) (lf 2023575) (lf 2023575)) (node (lf 1117015867253227720) (lf 806232304161914900) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1040503) (lf 120955809267726) (lf 1040503) (lf 1040503))) (node (node (lf 8265006124671624773784) (lf 900827139132686376) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592287) (lf 9297942734051098345516) (lf 4362592287) (lf 4362592287)) (node (lf 53332690051105) (lf 16577331248) (lf 53332690051105) (lf 53332690051105)) (node (lf 9408965512754617893054) (lf 882790194729222170) (lf 9408965512754617893054) (lf 9408965512754617893054)))))))
set_option maxRecDepth 524288 in
private def p36300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ee348927aa557116401d846ea55329e4542880d1501249e493895711d94a9e3d887fa82f700a40bd52a59fc2146487752a385be0e02950c041253f00ac02e422f85c608ba94ec60b0b6d4a6e0918202a5330a7c94bc20b0505250e4b98942a52b14243a7496392c61cba949c68f0ddd4a4622c84cf006a4a3e24a846ca51b004411b528b801e022244ac93911294a2604e8ef0a50b4a1477852879cc2027479c5285813a415a43dc96b10f52226444897b11cd246e4b9891a8c2f164c30b5283808200a403050ff89661a2e346868b0e9d43e64b090f909d243d24b0c4df09ba43fa487c961121d4a0677080931ed549fe00b84b2a4fb167c0a0527b841e0a1293cc45f0e9d49de14f918aa4eb082c119526d82ca49b403b52738082022a938c5fd0b6d49be21f8202a4db128c09f526b8232017a934c03324c3082c930487191b221c2933c52d0b8d4996020926385c6022a491c97d1245498614f8232a4bf1a3c8c5525d8d1e0a1292dc041011105ee269817b00ed49663c587870bd9495e25282db041a09fa92ac3710e9619c2929c17d04090b6616c808aa4a3029c06d488f92ae223a927c7150ddd49361058284a49700bc03147c78f8e1f3c3a75249808e12442425247853a082c11b52458a6a036a21fc43f089e0e02921c4a124830cf419d801aa27744ec356523f84b6018a459c931116514e601c84cb0a7211b291ec4d10d1212ca91dc19f03460e0291cc243224948de264801d00e644ec355494f9262253a2fac4cf00f917c62fa84a90be146ce3c3841b23651fee3c387faa46b00bc24a8470a4671e843bf88050d9e1fa2918ce9902a640aa917c6210b9548b61b583670379185e30b85ca91ff23fc24e522b91d2240a914c57b00bd46d68da8342a44f105441d845287670ccc09483b2a44b0ccc1d9498d931e2632911ce5b013e3d5a3cec785074e1e72910c591031e04ba90fc37708a523a64be88e8a43b04bc90dd13f10d1486643888d911e1485e495897b1201238e47188e51315485608f805e917325cc45c5213817e0d0a466c98f1199484678a8fbb012a39d2907c095206d3e3e0a98f8ea41b3d9c04a90e0a41742ec859848d214d48261268672a40f237421452058bee189a901cf9d1cee052c7c7520181d614142a251ffa3960d0a8fec3eb0d8147ee3c385e50ff60ddc2aa51f9817646f68de8342a3ef1e143ce51a98f0a46a28fac5250e9d47ce3b786b50fb947c62098452a39b1df41c591cca3df048c02f51ed8f0a0e9c8d451eb883e1bb28efc77d0eae44dc3c98917a3be245a8f4c3fd085145161b19145113922fe3b9835290cb219445f434386620d0a8f3c7870f561fda8f2c983121d3a7674e8e9b091a3a7a8f1c24123a547868ea810891830d8c3c988c123bf263c4b6486190c2233c1d851d387261df48e951dda3a20992451c95f1145476e46f897192e625c28ecc0831159475e08591d590c625da8e9c2650f264746451895f12e9473e1c9877d06621d6410a91cd8f260d048e5c8b712dd472610a8f98837314c407041b5836a0ddc0dc4e8782a23a1a8e3c86511c54716091805ca023404477b814b20b9470e21491aba356042a441c973110525164af8944a3831e143b491b706d21e728dfc7850eda0e743ce51bda372041a4b0c9831101219e43389610e5d46ee8ca887ea37322dc44051b78c5e19ca8c0c363230210a28dac8dd116f260c45b51b38f661fea8d8c86711820d8a8d7c8df114325cc450493f931e24fa8d6c363228a21fa8d5c88312e6237a8d4c7670f3925764af895c9f1b05647c651a78e8e0e028d2c77706a5468e46d8428a3431e1c20f87fb0ffa1d1c1698380a33f03fc1c0488582a6052c7d1486390c622128cec3390f0e1ecc3a74353866e0d4a8cdd0a90f76428a8ccc403232f1e941d85195931e245a8c9c7ab0ff14646344918aa31f18848c6c11b02ee08128c5c20b04fd4626062918791da21f64ab887ca30b166409f518387fa10c41b19181a28a236a330c78904a218d4338465b8cb61cd4330517f996633f44128d00a2fb32dc68788091a2145ee057813ea2f300d403b51778eea195a8bac83d082a1fea8b9c173089b00c403b443d889a10f41c0454f8a9e120a8b8c2b909aa00cc03c516f929623ae4b588ea8a8f1e0c2a3418189a600c40c08076a26300d489848ad858e0d8c45689731189121622d8484a2db00d42678078a2d70e7c1d28202a2d30aac03c48af92be22ba33ac24d0ce9459e044808b00c2017c07d841d074a44ca8b2c45510d2239c233851100e6051c2e65163859e1bb28b0c5b722bf21b48aec957124d456e22a84c10c82009c23451598d0612ca8abc11901b14556477889b9262226a8a9c5190b714546030805f229f0e94139514d9306258a479c97b11e5452e008800b00c1452637d86aaa28f0d8c45a9145931e23028a1c26d00c144d621087ab226921ce4bd8872a283044c1c0513f92f6222289ec88b12fa21d289dc94f126221ba44cc96b113144e62d4875d0f7d24de49c893687630ccc1d851378a0a150a89ac7870bd220c43fd51338f1209341c0422f89f2023a112c225045e006a898c4cf08dd1b9e3c386e7225f095433b512d849a19c2895c38522530cc410d834099df1e043c18cee98c70fec1fe8c62a24f0e1421551258c56199a3c7c77d0f1d) (ReplayFast.packedGroup 6 0x4e0608e92b8a6ff46c444e8264a6fb01441c0537b8a92143a9bcc67b0d9a1aaa31bc20f0c6d4dde13f828304924dd620b82e68573135415c803300f94dce0c78968a6e30e7c139536f859209fa111c22300354db606c877901b54dae0d284f724b54da627c82e52476496a9b3c53101b94d9631081fca6c7048c8e65361a43211a2342c6870d0a1d3a9afc0a9029e258a9aec20f0cb94d6e1718284a6b318e4234535791ea24b21e1c5a30786050a922c0392489038e26680e2a55715d410240e38ca64aaa06ec0e3001203729aac689053609fa9a9c7c90e9d16862d0874ea5c306649705351829e4c429a7c4d500524d361538078a68312fc9a0534b89e6022a931c4f924c54d2602082cd268a021a98cc02f26314d1e24a805ea68b01040f381a3033e4d0e4c1805ca6831464233533f856645b299ec03b0ca611ca99dc85910ae1eac3ff533988361ecc3ff53378c5e19c299ac49f09561b02999c08900920e02998c6830e261b02997c02900f14cb6447849ca65700b4020826d23894ca61669190a64f164447f8891025d14ce29385330e9d4c962c68132a647162c2da514182424502109c0c90426216a990c48b23dd4c7e16583808227114430e8329065a0b2c4c1811303424b8a981c02f0a6a4c0a987d30f26294c7601982ab00e94bb601292eca637142c05b53198922011c02f53178fe217b2932c4f924c94c560548151025d4c4e1c080f981ea03e400d5311815204ba34ec4c50f761c1435746998d3216e234dc519004a131434e869b0b72249c283530f9112141a986c00f00bd4c2e14c914ca613239c2c688c6a60f11bc23693058eea1962981c49508d94c0689e8084a5ff011c00d52fd88da017c97dc55d09054be610383ad0505217613f8281040e0eb442e888d02654bde24f8076a5eb048c03252f390c6042a978c9210b694bbe95c805ca5db1aac8b78506a5d700a414f8074a5d30a6403a5179899e45e2973c29922d94b9622881faa5c7114410152e182c645ea96fc58b11fd4b762c68130a5b7125403252d991ae265a96bc15b003a01ca96ac03908e526660b18998a5a7002c13f45158c9a19543a745078a3211aa055c5150a8202ac28352d18ed218bc32c52c78226260a956c295046d4a7e4ac86d8a47300bc023849100c148de2c69221815204ca8e6c02d2399487638c920184da0cb28e6c26d00b9112e21d844aa2cf046494f51658242081289bc59112d1449e2788482a24b12ac13f50f989e601340474999815e036a4c7c67b05821b6a4c1c26b04e20e024c0c4f3009a02224bec04708b64b1a4bdc4c322c925ce020916692d701a491b4969803a48724b3c759239925963c1920092c701b491048858f0248e22a7c14f110913be277854e92c31e0489246698f0219a2333c7810ccd119e22a846688d71154235446588aa1192234c45508d10ebe19983ae8a871e0c2a1495f8f0644da3cac77d0f291e463be87908f271df43c945458f0615123f5c77f0fd51f9e3bf87e68fd31dfc3f4447d88ae11f209ac06d026904b6036812c826701b4099413180da04c223dc45708f504be036812e86830cc41a0434586620d12042c06b010911e622b847892730fec893407380d201ca472c8e521f1244627c92ac91cb136c4b048d791ca235a458c8e51161229647288a4910f239444348f992e623e2461c973118523664b98910800b2364002489191b2224243bc8d910ed23d64be88f4923b24e448e49139272244a449c939112521e649c8878927b257c49e48a992be22a2498c98312c524ae4c18980919f260c46748ab931e22aa485c931133121764b5885c918f25ec463485b92f6216a47ec97b12551cbe4b4872e91f7259c39748f992ca1cba283c90b0a0d127647d849c91ef23e424e48f591ee1272464c8fd0939231e47a849c86c723241b148c5918e0d8a461c8c506c5217e4618362800b217c002485d90ba001242dc85b00094956017846ea46b116491a5233881648ca904c7892411464e3c39192a36f1e248db51758f0e45d233ac7890ce9122622d84888903116c24047f78f0e1fda3ffc7870ffd1fe63c387f88a1f1174287446d88b211b23fec7870ff902de19e80b68ce71e24339512f8f1244ba33bc7890ced19be3c4866ea2571d8c895512d8f1244b2338c7890ce1121e22d84868907116c241463788be18da239c45908e511c622c847088df116423745558f161552172c4f905c91d063a092548a73116429c52cf907e47b28c8c2a1232133be3be8ceea263116489852cd809a13cc4abc2cd011524be4ab892ea43b01a40a780a9243a01ca965c29523154b26023811900564abe249805e8997188426545978b2e4aba963c02d0416006a933c27104d6066c0cb83808997132c93352c587020484138805ca57f0464950827104d648ec95f81faa587127c25485c6a5830b441c049599262256216cc4f905b14afe91d843b062a0e040248086a57b051c95dc12304094a3e01784cb08b214b494752b582324ad2225c44b2573010c0228380a56b4ad406d52b78cf61b6a95ac00f00b94ace8b786aa80cf00a403b406580ca001c033514d8d1e0b3c13f423d86c61cbc8a688c2846b08f4005823485cb012c172808aa56306a41c052af8b2a1d3a87cd0f909c6139488848cb86c62394465488b92fa222a956c2e32525)) (q (ReplayFast.packedGroup 6 0x16d428c9437005e420a84cc67b258a426236cd1af1d72028483c94272136137c04a8f4f26d6425c25e8069034a3ecc36c909909a2513496292fd02464d940c381991fe216449969350a5fb115422b9083210e00bc97e52c5808237846ef867905360b34140808704fe10640cf800b041a4b12a26c6d9213246bc75c80951e9e4dac84b80a120f2010425e81a51f6605a47f88591289a25a40c39446a89b01046f08ddf050e1a24166808704fe002c9a246d9a35e3ae404a8f4f27c605f436c53158b1a4c529a4c689050546be0149349235d50de0d28fb30246017c2458495286d4d260bd9093034a3ecc9f184c526923d3c9b590970b1642342fd942b093e133c92d9083030e066428c8ff10b6a24a498a542b805205e403b534982f250aa8d7d34d213145ce83c80a32119069684693490062069484c84d5056645cc83c80a32045069608f93490302424c8d7902302e606943dd909d28971894936c449040906969a4917302e600c49f181a528563fc47a780af033249b28d7d34927c602640518f4f20f205fc8d74929912224a29a4ceb926924232a24c1a7040551164348072a69351146f08ddf0142025404f90791e9e408c0159348a88f0b3404354459bc2377c84680a1012a027c83c8f4f257e408aa1dc467124e16d29f1d3e3028e00aca1d8eb928870a8c03a543ba876408c9f181471bc2377c84680a1012a41e495f8f4ea883065ca1a92b9268550eea1d943f9d72027c846543ba7c600ac0a38075211a028c1579078a7c7051c7d993e31d7250ec81181572126134c033543ba7c63ae47d981472876424c0a88ff1211a00a40338075093e0abc83c809b1e9e50f60cc925aa8774f8c0bd8eb8a7c73ecc0a3815b029e05548498ff120464f8c83c80a121194f8e9f181991e9e50e604a908ca7c711142cc8de11bbe46140a081fb001e0edc84680951e9e4f8c043444d89aa1132a1bd341210550d608e834901b150ce25284a307764f4e0a19311802a0a0a34cc69908d54bde02f806101de260a8d7c6d9059a1f9601492f724e51b6625d8de11bbe3ae49e98287286a027ca13902321364dac95f80410cf6137c37c90971f660074039886f10d2256489f86d9010e061c0cc8ff10db7164498846d985d20af41898311061e1b6c36c8b57163a1f943f18243071a46ba9e9d433059a12ec02080690116021c26c84ab09e613dc27c8187210e425c84d84570cf60a041d683bb1fe216449e954359d7250ce0509078a85700a4a158074a86302bca17c3bb028550ae14c942aa85b114431292baa85750ac84641a5805201d484681a51e9e0a64a15c09b20f1069626990930b1a423425084b5093e00a492d927300ea50ac2db85fb0c12425c0d29022a857061c020858d124244fc09780a704ea006aa14c4d3212642342679083096a127c0148075028e05e40bf816d20463ecc7f88609013214642c68f4f0b6a496c4908187227e4c52159c4d50565509e04a8f4f284b010416c5423868a46e40845421a37e08ca363c7550f1d1afe35f84a50d8d507e37182550ce124ee12482728c23042c3088887127550760748389020e21fc4409195116e150c3938342a837006c920824f070146be13291af0861506607381cd0215505e20587e8a82b001c008823aa8271a3c96554118f5620c43ee540f8eb21e4aa06c7a92449502e3ae85b10f7d4d2e026934aa8131e843f454078eba0e3c9095405a0721eec81f5403808e120c2b1805ea32741a483687bb20b920be417841f0dca464aa00d1d50f214ffe36f87fca7fb0ffc21653fb81ce4fe605f8106a42f137428192170bb94fde40d839127eb1e448ed842ca7e71a0c36153f18f561fea938c58b24e14fbe2c984f509654fb62fd8502a7d7181c37e85028fa3187c3e853e98cf21edc36153e78a1e1a12356c8c712921ab28b4c03322d14f9645188ba8e5b1cb42a153e385a2450298bc4f5262d4f868ae85b2a2f7058c0ce917aa7bf06640fe53dd89ee0694044490990ee24229edc8c712011f463e885c4a7b3163447a532781524c9a87fc45b21fd4f5e2cf81baa6b71a3c9ad529fa53e23229eac4d500ed4f3e14593cea7a723fc4488130a69b13549a653d1823e4a829e7c67b27924e928aad15504394f2e14c93caa79b4b040d7c1af01114f2e166807901161294008827ea793253c46453c7804e190423553c593221fa29e1c55309054e3e433938ea783496c20e9272836313dc0d8925aa1ff13c487f53bf89264e56279804727294ef6023845b092613ba9ddc02902de01da9dcc4bf0a324d044939322a76f0e2c3c853b5810a0af414053b380524eaa9d8c4c108cd4e2e054938aa75f1ecc20d87f8a68300949a052fd8082124427992fc85670acc03c46498c92193c3a753ada2ba12729d5c29900f14ea6247846ca74f00d42679168a74b19048a4539f80824b044c1939ea74718542e253a190e201ca9cfc11d2541452633d914892af01044ab539d824a045c1c0539b8e2e1b0a9ccc58d271617fc978d13f25e14e5e27488c6a72b120c4b98484a5830224960808aa6c34d84039539380824732951c2db25454b0620e92c0a72300b40209142a64717fc991538f92fe1ef29c6c22700354e2e0c58591025d4e2630f85c4a56306ac95853878a0a150c28f91e512314e1601c84cd0a6a11b29c1c51524a9) (q (ReplayFast.packedGroup 6 0x5362abcc4cd260517d601a85f4aaef124492a53a585164e929d1c59327454ee62cc81710b9948ae9158502876f055c9dc419b82ce0edc0cd813ca58f55dc02f92c700c155de02280432282260c032557587960f5c0fd5571833a55c2ab9c297076a0b2c13e55718b3e059c09f556f8d120ed4140526b805649aaab6c1192399450e0169142aad74e7403151ef808247baab4c041005201dc3f2849f25f9559e4b888d0aacb12348ad55638952022294fc4e9253d5586066801aa4f3117493c538b82924e2aaafc68f0501557622b858b09c6231aaadc5e90ff545ee2cf917a899716640b484caaab3162c2dc55578d1209fa99ec4cd26794ea601793a8a2ab455423453978b164e5a378c4070f520ec496c87e88dd71bc425586eaa39754b48e5945eaaab02bc09e55538aa217baaa8c7fd236610541f95413859e504aaa7c7a50f7d55363b18342aa97053c0a88ef8aa7f1d6ca9f55498bae0432aa3c0c10b562bd2aa2c2450d9a2582aa1c7552a830e4c3c8553f8d4a1e943de553d872a52a2a9dc3930f294ff64b88790a357039c1c791ab27f954e62ba80d8aa6f03a40835535919a22d29dbc759276d54ce3a98790aa63090412f552f8ebe0d0a471c3910ea61e9421688e30f7954b63ac8340aa5709b411b5529931a5022a93c7a52449549620f87fcaa472024a90c7a10fd54ede8ed93b6aa3f218ca0c551d91b626343f4551b8f7e5466495896ea7ef1d4c9fb55178faa172aa8ac7a90fd5544e3938542aa230e643bb822d06a5543e38b87d30d8554363ed86c2aa171324039521580564852a84c877126544f60c78963227a518aa83c24d04e554161d28380aa0700b41a3826f0465536e01494daaa03060ca7d54ff8fb21d3aa18c16b286153f6026801aa86705b4a19807aa9f700cc15a807ca9f300cca7bc29f00f12566279804d1302120c0c3853f0bbd1b5e051903e8bbb013448385dd12b2126c36b54f5813240fa9f1c4b927c553ce2528282a9e312bc00d54ef8246494a9edd3db0a054f2e14c93caa51b047c0324007800e4a32a76c047090953ae01492e8a9d304042fc8202a9cf16340c48130a9cb0104138826b29c748ec0435253888a494aa70c56b00c94ba60bc92e8a777134c9dd54df8166065c09f54dd8546536e0bc8074a9b30d3411954d7853a462aa6ac269041208caa69c0ad021e037aa68c2b70d1252e2a67c6510c961d3a2eec4f3120e24044ac88fd0bc217740c3853f011e122415e86630db9533622484450e41532e0178470a9930e2c1a253eb89be12dc9a0922b27d5232e19984051195531e1dd8280a4ff168c1df927ea98b0a8494b53cb859a4f2c03c80070016449404553cb859a127c25292d32795530e26a82bb00f553062c6814d025d52fe02094bda4e64bf69e092fca89b14fca2654bb85aa0b448a0923b040552e610583bb05051ace26884b10d661732a5bc20b04f94fe68a39406a6fb1f4c35f47d189a21f421acc38927f10436075895e820b04341ac8104809f013c9be54b5899e11b2a59c9790f2552c608f8588a95f005400580de9907097c5a4d1d10f252bd6282851e95e74f941a24aed96922bb405e80bb19052bb65768af301822bd211ec62b047952b602684f3090549fe93f814296ab09e4259447989ce11e25a4caed169202fc5aa40ed81da02daa55c7db0fb2195aa54c7570f21529e2de87710fb952962f484210ff9528e7a78f670c823e1aa50c4d3030601f2a4fc24d00c152763be839501ce230aa4dc4c1096e3bba0dcc337067a06e2a4cc4c3097a3822099c0a9003a04cc90dd21b00e5308e6118c4309fe3072611c4fd0a02308aa4bc5d7270d5256719848d1c3d524e07781bca8f70354a3d46af848a22b2354c0f101da006a24bc6a9092e1abaa48d4911a3a026c69d5491812602846b4526d824649b2a47c2dd05c20e02a46c17d0faa1722a45c65705421972a43d485290d52263208ed8a8035004085526d82fa49b2a43cdf11ab602546965485a90a024c0508d66a90b34dc04d8d1aa9073b4c04d8e5ca9031e2c3c28582a8ff03dc00d547d8f121e1c379547b8ef20d4aa3cce53013639e2a3bd4751d9a39a404d8eeea8eb51d485e80951ebd51d605080931eed51ce1068272a8e303d400d546f9d721904782546d81363b2aa35d46b1dda12dc76c546b898612f48705469883a106492e54678f4250243df892b132151962ea895ea8c700fc2738084a8c3024c7b1545f8eb24edaa2ec75f06861f14432898aa8b723344bf54598f121e1c3745457806e0362a2ad2b900c5514e004800701fd11fe2aa847f0b11514633d84df118d493e3f8924ea89f059ca19544d830e17baa1fc1530b1a04baa1bc02900bd50a6141827f082e0b741c05427808e120a9f1c58b09ba23d28d7c4512575173e01f847a8b93172425185cea2e7017c0308249229d06960d29023235e45ca97ec05f00c209249ce51afa35e00a497e942900f14bf614c91aea58b00a415951af834a50fc811513b8fc6178284dc4d3276506960d2908ca133132489d8072a12711141944479807e11e2841c31d11ef0c5c13f41a5a35e3ae46ef80951e9e069422a84572106421c36cc02f09224e520d2d1af1d72028483c80951e9e509c84d909926d6425c36c90930bf6162c26f8041097a01a40d28fb327c6127447b915d11d6) (ReplayFast.packedGroup 6 0x58061378269070157fe0b58142abfb19ec6c455fb81de0e02afac20b2be957e600d80ad254557de105813b8116129c25584f700360a1404380f5027557d614e94d8aad3010422d9569005249049df55f3a2b623ac48284b70a06137c17190ccabe3408c013864105164acc33d82e320d555a6ab48ecb1bd6578c05195f08d171a2c37955f18e0e3a5c013864105164acc33d95cf1d5157be33d92b2abdb1be486655eb89ba180c28155e98bd6214a1a5c02d04de0d2aaf3c0a31d49578e22d8fe9005a4efaacdc4f32b3537ae6f595e31c6557964a793a524ca38eaaf1c78b0f12122c0208487091a36d40518decaad33a9c0518ecc9bd755a4717848d2bc637ac0518db2abc7010422d9241005234b40518d248d5b19ec37d86ac92231f7c48855e18fe218642f953cf88aa4f3aaefd45112010d2e1a582328bbf062c2c885deabbb01b42c8932d2715576e1519432abb3233c42f55d582ae5752aebc0af02d6515aaeac5192645574e2cc81409b1301b46c455cb87760fcaae4c64105161aaaab4c48b2b92127c25384f309ee572c7768029250655a4020805f00f20e9414f917304e6021c1bd8375041a57460db81370035572e2308de90146482aae4d5c90916572aae7c2e32695573614083bb036d572624595c9272904ee20c813b036d572e77695c9808200a4a5e53959d4a028c7654973809a1214241939512e600b475c4fe9808200b49204f8d88260ca22a7c54f1f1a05540ad8fe89f1b153c7c68f94a71b08c49c655c7898600840a995c522be01ca0d7c049035d57162c681530b6d570e0ba95ab888a0fdaad2c4a309621b0aacdc7890f16013424446b389a21afc35986c4ab235094881957f892655ee09193cca98f0b540d18086a79b1d04032539fa682222498a511d8dfa4472950c11925414c9618b94e4a5170ac43ed86bea0934d0490c92d69c4f1a2414d86c09c47137c26d904c822302b408880fe9bf741740ad8fa49bef1d049a582d505a22604279845b008200acad292a1248204749cf95b11bdf1e242444741a6960b544c084f3284a01041388def00b21214241874101f644ca6f7c27126960b54168898109e6116ca12804124824e54ad884890f121984ad54de9891a41226ebc2b12a1936de0ac93229b53134435e84b10b89366e24f959a9b2b13746c4c591118d35969c981251a3135662c6858b2015346627b8041279904c62c8818b0261345e34482cd050125ee34482cd298d19e619b833907e90cd619e8339028504d6152957f026a359468c957f026a02846ac416982d206649459184865f09bc02e41359b6e36a43ed84d102fa04d492d84a9245d04d66d48db70fb613440be86170cf202847138dfb1b3616440208d17066a0cbc19984c30042061c0cf8135111e21b44bd80730512375c992919092f72234475913f09a2130c010806900e2053c6c4926b091625ec23484b12b2119e668c8da91b6e1f6c268817d0c2e37dc19a8333098600840348def1bf636542c88679026a061c92d84a9095613e42e5950d0c461c8233cc4dd08aa2234447888b11d6127449686790d8a18e4234848b091a13f44ac8de89bf705f43ed84d10b3248ba6dbcd191b5237ec0508db71c454c9610595032545388e19784c30042388c68b8d9b264a054c446888f10f621b4abd80731b120a2401581191bae4a841378269298a082c1da95b49b6f36a40b381992b0d36a66d480a1013a36da6d4cd191b52027c6f755c1808249aaadfc23b07a21b12ac3c6892b0d56f625195bb89621b12adcc00d003208caadbc49f09561b12adac3812666012405684a7003556ce39987430cb94cce91d9332ab631e2c07d8380a6bb1a2414194c526b935be1e582829a3355fc68c8d6eab5f13443ed817d0c2d38b60a7812c9a330b34716832f013e370c22283231a325392ad6d22b08d156ae020898300b251c2ad4c76f0cb9569e08f9392ab4b043c9505597852e565a8aac02722a9508e1c4942292e700a44b9530f804a4c3a976c4c525d955468f39550aa8f1d94aa351ab839646aa471c81b11c54dce2c893728267053c0995451897651429fdc38927f5500e2499402a73305349cc469b89361a6a055c4570155263e37d898ea3970e2c8e551298eb644a2a73c14d29cd568e40b9532ab431d543c95435805650d2936c62324d9567e1d3893aa74b13049d24507804a141a4b3c33112cd55be152956ea9a700aca69552d871654b2a6ac02d29a9548e20095228b9f139c2e75515880e5452a64c759299152e614e94b8a937130ca4d548d8c4652329e3c4c1278d503e1c5940ea81b101ca06537b8b364dea96bc4c725ad48de0a89236a56713049598468aa03134ca8054c58d125312a5ac035296918de3488636a8f70e6ca3d559d8ed21e72acdc4ab0d8556663a7834f0475565e0b883bb298e0c641f9550d89a25432acac4450659564e2258204ab2318e4362558fa4ce07eaac6c41105cd562e34486c2ab13162c2ef558787764c4409e4163815e066c222816328620eec14b84b12aaa0a0c1f68281032e00440058349283555ee28c957aa64b054c99255858eee195a277c45b09dd560e01580af03364b1aac0c2cf298d2666015811913314c9619a8333264955fe04a8e2ca3d747ac374552b805a54aaabec62f225955ee19a8331003a056c06454d9806e)))) (q (q (ReplayFast.packedGroup 6 0x37ae3b7865e9b2b05f42e44ccb872e0e025dbc0412ad2048ca2195cf1b2a13cc2498485279e0194931957d0e3a2edcaf68cca9b2b573ca21956902464dac0b490791b2a49946f550778e621cfc3c2853d0b0937ae261802108c2115432d8bb70e3a57b423488e711d6241428190c9051e01c483d907716fa059c0be867b1d7e37aa864c5f90986008423488f110e24acc039867b028e432410286010892434a6cad5cf288655a40b48dfd1bfe048c020832f24ca57b4016805d04d24dac83c84c300d2115491d925b010e129c15e90b3219a431c33d820b05be4a8c00d95b5014e02cc7e08ffb0b2236540a78ded11fe24044a988910a064adc2ec812eab9f510c865556982d2510c04f902ea9bf027c8185443814205a2987c58d261d4a7e0368591253d4fb61a480dca79f00b48f7416f89d236220b4c169005205bca6e8168a74b0104043416982d23bb29cac97312524c52937c02923dd3efe37c8fbea4574d0449389729e1b061c4c04911830e24442f049738b1a14640a885b492931894937416982de0c340b444ef8f161e1c2f8430d805253720b4c16f061a123478284ef09ba3b2c24687072456122c2778ee702d213cc0268ef71a823c1c935867b12e639fc320828b25d905a625b84f308aa3504783897302d24e94af2894889df122c786804d09de3bf2915d5cf1dcd3c369b58ee4861b0c347654ebf89ba4fb22e9d22b26810cbe0168121065d0c362e9830c9d0705d42218349040a22ce2b580dc861b05bc9b58f050e0e0c3425b8eb91dee3bf48ad85fb09ba48aa186c04102de048c016805d04d247bc230830d02ea0d34a2b80dd015a15ac0fe81a327290c360b781231e0a55a426e8d431a820104016805d04de09a412d8707096e115491d936924b6021c25484ab1d7e17e42818903120e240447488b3061a059c74193411ded0c3615e8707096e11540fd8423086e0c341c0828729be082c14183c5047618e423480251d0739ec73787e51d053afe0fe820307920f7c94b4d4dab622b2e3c285868ba705bc310812302fa0814221844903fa068ca218f050e0e4dac230865b0e4651bc67995690c02353c2e98d4d26d1174e3fe84dd0e0e12dc6798acb1a1218042e98ebf279e3c32af2ce932bfa3c1aab4d36b1df9510e020816f024600b402e82690c4211840be81fd0346067c9cac02d1a863504aef537b815a006a272c67b09ca231a6f6c67b09ca23d26d3c4150ff914a62948da69bd743046c48ff89bb700c46e8c17f288537362c885e09b4f02c49bd4885a54609fa3f2c06d0fc909e611c801501c106c64988941110905be6f5816f036234ec71b8df304f2376c8ad95e511dd09e6014873f06fe0104ab441b182de566c3c3878b1bd612dc9ca80290362380c6d68ded09b609e470286f90cf6369c6e8915b004e190447592b3120a0a1caf5850300f237e42fc849f094617b26d3c029053e01e424f925b030e369a6e5c5f90a05369ea8082b51bea01d40bf816d1b064e7c6cb41b180521cfc1bf80411b961c1c13c80a31b9a19ec0d88da72ad30a7c10592eb00f2127c250925b003604dc0bf80b69b97028c6e5427989f21e1c3c482e30d1e1bca0b7c16f04f242ea93bd5db1fed495e9ce805c84f305bc6f592772ad24994af8802900820a7c105807924ae127c25093c124b649cc00d80f504f157461bd837504125742af8d115211a19ec37d81b0a4c3134c0c1806684f300a413c95f324c20172aefd6012c0955a60b78eeca8a30f9411c527782de444a3f2c58d28a105be6f59569272a58240b787e5205d31deaef85028fcb1c1c0b7927724ca57c401487e524e6127c03c83df18ed4c9e0369326a8e319048aa4c7788c2196c811871d18ed49dea389277008200a4092811705be583aa38c16f0e0e00a4020846100ba51c432d92650e3a408cb0982492c1a09cab09c02924e6127cb08c2a300f1408e3209022a8e30104014805d04de09a493b82df04f20a7c1058079093e1284a38925aa4ef49cc255927698ef31dc17b8cb4ac1f0b6c13c560d873e32d418082a3189557ce124802904de09e2930c39b24c13efe32095ee84f358341c041c98166006a0d8c0270c820a2c959416f814606c483c81c902de57b413c84f9278105be08f9079096e1184b08865b176e05bcaf9890311d2456c23480251f5905be08f81170052134c033807902de0a1cb078fbf095213e43db871d2162332ab08c11f20f212dca8095f3120623a47e09341218542c62bc85730b893efe25b84971296253c475890708d257ac0128fbea0f3136c26e90b08393028c0e492652bd9072605181b1096e1184b08865b176e0724af9890311d2456c83c41c9808200a402e81c923e3499438e4bb78c8241e20e4cafd03be07740e48cf3196a2edc30f839f23e158460149501218e430c1db8fc1056a581aaf9c5032bd618248604279abda37f4b0841b18362049427b9273035e37f495141b1836213dc93982e32bd906c627b9273008200a402e8279036241e486186092be509e601484f724e6134c2c9861500f20b8c13c871d096626d40ef8ac0ac230b949ce560fa78206dc92d41b1805201040d8960da48653e2b04d60920d1582e26994f6836313dc0d881af2c01582605190caac0f05fc03a560580ba4e7419b833b0e721d2c32b8238ac0700ac08780ad01b5) (ReplayFast.packedGroup 6 0x494e0089252a5771f8c3fe8d08a43b0a3c90e94130349494e005805ea43b1114147828708d61a5438c92010349425e0348591265a4d7a843c047090d3d461a694d9002a046ca2b4c1787a20a0a099c13308d6504c1548445182d3cbe31094ee9e3f4c249a04d7b84160a54a954c2382ee2bf260bc695243919e614b83f6826711ac09986791b2a130c22281a50d570a5c167914d0646081c61146799b2a126404a9117004211f623e9114893319040d24163a86212b40b141338d2a118423580210986528c23488ef11e2253c4388133088a12643558073182e3dec37a869508c2528ca298678982f051c22284970f6e0a5c1f983bb16bf3ca40a78f188d5704ccab4449982661a5423094a30cb655a42228021098611a4477894f08d60a5c24c86f506520b3c7c5867988fa3e2224cc445182e125c3db95c3237e313440d8f7a826719e42358ddf0042130c34a8461294611a4475890511e221c4477894f0cb611145af80730d56125c24c814709361edc14b8c1707e620841d683bb1e3e04cc7974b5f8cf211ac6ef802109861a5423094a308d223b48ae88e7227e196c143828f1ea23c4c0388b5f02fa059c7a68f230f76181cae24b5f888a2d7c5be8719059e1a3cac0828106463c8c1d6805b015207ec0c3812c8cf311ac01084c30d2a1184a51846911d62414477894f0cb605d42228ddf0d2a0a5c6ca8c171896125c24c87190f6e17e4410914d07e656ac33c94451af608341da83490701377e3818f8a89331aac24c85029b2b0a3c0d24d698c423652611c25b28e121be381850288fb1bdcaf7446b9ad211ac147848b0246019413681a488d735a4611847d0e2a1bd424584510042130c3128123040a4b8c032814704b609b4135827100e621bc434886b129e226c43988f311d611ac9de92c91bbe190435580952575377e1368de11bbd11f6091869508c2114424591af0cb60084261806504b609ac13886251e9e0814971814700e621bc434886b129e226c43988f311d611ac9de92c9052e377c32093c70442025457780bf1fa511ae0c3848b0042130c7f8846b0a22160429f8095211a38bc87b821d2b62139c01f946308fa081ca34937922293fc6320907b1f6712348434ddf9bbe3ecc84b937324ce3fc2611cd6908a21a5423091af2946308c38a802109863dd47c493f512a218940918871040a051c0394c239ad2494c2458f750c4a048c032830f1845494e22891f4a35f122c848c26d25e93d3e3c2878710ad35a601084c300d211546b486f50e2a46bc7a793b1050e0a3c04a907b212211a433d84ed11de239c463894f0d4e1edc9299089272e163484595cf1fdd494e311925302fa4b94a4653b18042025483d92b3257719ec88a4f4fa35e3d3c95d52e5a8f656aa95dc02109861a548d78461294611a4475890511e221c46b487150dea11449598073093219ec0a38f790a0617e495d51af9ad21c5437a869508c246bc9728287024609b42288323005a473400880070466540c19b87770c4a195c971873d083a4ae2972c021012a09b488a867b256618e4154823525ca0d3495ed10720923f4a8d7d1af050e09b422892bd06454b9631194eea57b09b40168d711ae6082c16582c92a064f3a8d7cd691eea1c540108f89225a18e48d790491e3a04641a682a9282a47328d7c4511efe188c95e8f7f0042130c039886b11d64ec26b4d5e51ad246bc1479438a35f02543128021098641ec23488f110e201cc0a391ae9ad357946b48f4f851e3d3a6b4c02109861a54af28461294611a4478887108a201cc0a395f11ace35a4a2186231ee241240a98f191e52046401580af033651049725443828e081408c8f1920923dc43ea9442abe3008434a8461294644b422894531f11579622882952401575e78e90491efd573e0ce8167077649f2a22d4450409510ea2185c8ab6b40349af910caad30a3c7a55453859e47d2a22c0ef0401510e2ba8858a7634ec4288948ca7eb19ec37c86aaa79f450497751f5852e0ca234cc02102b61464976869925ad14be29791f48d33126c436915d10d623ac2608698a53b1eec94e41718b3205c42e552b7869a575a896c6f92bdd32d61058cb4a193053c0b794449a0b3f4c8069137221932d6951813a976f0104197936881672edc05990ba9913189442a41ff8892059c0ff4afd8c4214c42e441698a7e03fa059c16909862edc864936b01664b2424993cf1302061c0cc8afd0346048c03284f30082121412681bf08c2196c1398383074e0e7c1cc92650e3a44b43a187ff20f64a7c6848d05196a322440784010eb24fd257ed10f1faa423c8078289226d02ce95b90c9176e05a49328afd1c6638bc0594afd976e4adc932929f0e3a05a414690c902460104261802108c2196c83d8afd2be2122c93591152292252c4a888eb10e211ac03980bd1fa536261a191b9020902ce9b588e5051a048c02084c300421154016832f00ba09a491d925b010e129c10592a305be006cada80b3221a445433d8fd3201a36240a79444a56f2edc889529f8df64452869c7c707dd43265db9053013a05a2859c33701bd41ee320908ca0f3027482a458f8d02163c46345518aa2514a5dbd443176e122c0b484c308aa0104932907909e64ef424286632ad2496c9a58199057a432c86395ed219a3fec33d929ea0f3510c5db848d2165)) (q (ReplayFast.packedGroup 6 0x18e435a86b108d2239c89f88fa9c4f1a2414d8e1c91f705f4acb86172b691ace3598e4f1e7d1ace7ba81632432130c01084d105621f6c0be86171f06137436986f50e2e3e2c44c890311d211a423386390a221aca369c17d088a0ac43ed83f725165444aca45cf812a02447d04513812a024482a4163a166058c28b42218d1244ea0b1c0210986058c90c90b30a2618e423488f110e201cc0a38095023211a4477889b005638bc719907b04b609b40d2822122aa0cfc103829b01b2555c05682cb1305144e2898517812a23ea289c4c30042046483580951c5e38cc88385172592025487b906b220e1b4c09a84c3004214442898999222a40340a9807310d223cc2e786631c4e127c7f2506ba5161b4e09a8713012a1b4c47dc09120a51b4e2618021012a38cc7179115023241ac88392c921ee144c28bc46711e221c4039814702a611148068205133215acac1451389da38c4261802108aa01a428885130a2e2664806858d02a601cc434887311e6231c2e784790cfe1a0436988fb28c624740c7810ca1673dd404f8f3f24320ac46b98d71005604640ba844520f64acc0fd912d06521074859512d82ea48646b98d71225a41ea959c175088a08126b1c887020d35866b08d630e9d4a4e158937ca43b12c42e6521981da486404a9112a43303b47c351f5841a0a1289dc3bb0d861f5c9ae416382c6024489d51638312530289dd13b02c541ee08c802b00ba41ecac9513b80560a1c0768095222638bc719905302ea0464222820520f644b419482cb216544b60ba8119088a081401583172ade42ce4c192c70ad6580a83dc1190056538495a4f21859655ba0b1ce4f1e7e3dd40ba8119088a08142fc81fb030e35cc6b880ed1f0e00ac14384c30042058c3448f2d00e23c84481906b1efe163483d959506520b2c4c196030a2250ea83dc6f50e26140c26f8f88a0d711148c74f218986008444588e908d2119c31c85111c3a036c7bf80a7287d38763ed84d10d89355634480dd07a20a0c00a8d549b2b13b42c8818f2275355600580da95df1f6c35948bf805601849c080648d5702547a1444185a20b549ce42d385a63872087c33d216503b62308695021e0aa4076410f8042130c0998d95021e1aac829907b08d223c4438807302aa075414b907b0d2a118432d9425183e2bbc02d93d108811aae04f810f284a36540998021204644b483544419fae19ec95986f5117d043e08782a922c5043e6ca84c30042043c22084990122027c90c84688883043c6ca813309860084811846911e221c40399053052e3654099809523ea3c44347814f2b023c82087c10f0122393a087cd950266130c010902308d223c44388073028e414c01582971b2a04cc261809523ea3cc46aa8d530d561a3c8a682cf086a110400a820d05020e041e2810f01b1486678c88f102aa4e82903c447065947d601080951e623efc7a14d95850e36548b1c4610d2a03b2890c337067608ca076c26d2bea03b280bc2cb086a0c8a7f2c68f22c503b6136802d1af6082cab9950304660cdc1a786570e7a1d2422f863125de4ae400d94b901d9394613695f49c9f027c7ba4e1d85ae0e02665c3371995378e167925c9bc30b3c949449791d64d6223ec4ab259504ce230813308fa122c24b934b008249aca638087033e342409192f513061e2c398873f0f0a16142c386210a793426717848d1c3911f6099804126c611f24a5c02d238911f624b847d08a247d423e894b0266010424b8087033e49cc25594c7098643f4684825b063a378413f820728e134262288297064511f64a581330082125c0438199030e50949b5847d0042130c34c8de31a1211a47279121202e239ca728591227e4a849a88fe4929704cc0208497010e067c93984ab298e509434a8287051e43f46f0894b0646114438c4de19bc2260a6f1ce3d1bc63efc72851af82ce07ea87ec33906760a12684c67b0d3244b437b92b29897051c84c4497859a04ca23ec80102661a542308497235e11f4245804126d650949c894c70e3243f432d907b0ffa312c68491151c5e4bd43f1826b04e20c3c71594e2a1fb2004972447da35e125c09994252656008483d847c892f2004099869508c21c0c24b848b091a01049b594252afe4e44ac894c70e3243f432d8ff12575125e381880102661a5401084c308c246bc020936b284a048cabf94c70e324e4c47287fd0cb612642348d0911de23ac4a78905092e201c28151af900204cc34a8287284a1c64891c2cd2125320e1c98c82a13b2484938494b850e22fe16683269133180428146998c82427233cc4c325ae4864283446b916e481a10ec3f3117e0fb2099d123282611ac34c91170266096c34c907b2246487401084c3088a423410e93c711de23c44a7889b10e24de411080730f6e0cfc0a38678843b487489186990266423412d907b004214448d7894b113208741038ddea35f48748918699088a41ec8d79378a5a70a5c9695379892e1bd4a29413382664c2624592f4a35f1edc3dd8d69220d377e14b914c8d33025434a84610cb604cc246921d091611aca518ddf1ede3e2c02393bd024649ac7c180651e3a180434c8f7f0c4233cc18e8c40a24704cc8d78297243a11ac34a84610e32196c891907b18964b9688a86f78dee445a891d2e50e061be489152e58d2a118432d84991895) (q (ReplayFast.packedGroup 6 0x366c3b7865d0c663e2a415c2cd00b24b1427984f7284a223414383270dea1c5c4838323084620ac9948eb8920f1184a35482b9b163bb401384d90cea240c48388e9121611a47528f071dfa3c2431c86030fc656dc3db882a9b1f01046a08d43258122364ab888d08c201049e8826b1bee0b546c74df788c2223408f95a700560a6c9aa8d17002a083c83d90152b6d36866fb80591b15363e01584a7248209b4138830f062e25aa446c957111a4b1402c84f31b173bb42468ee698433acc2468eb097f318242fd8ea2911b255c44692c500b213dc77e8e7f1dee0edc752497b896e12fc77448f19d2e39cc75a83b71d6d223699492c500b2118475c946b059a4d5402080870536345c005820712ae13dc344897b083206dc077805d04b630848aa46f789be137478046758a0619d4af5860d1e0519d675588991d4503b677e8e7f27163a9202cc059111a0104950802b0cea1bdc0768957059a129c9208e4729c9223633a804100b2531c37b80ed0246223414382cd1f16021c005833b033e391c9a1488d911a016433a936b0dee03b42618041059a021c0c381990d65223679780588ceb223433a8059023200ac1588175256615ac06d80151f15223602080590dee048c4788287111a11147978e2d059a1a240438329064643f40c393251b16367c9cf8e24911b016409184451c5a5094230805926d60104a638123088a3cbc47882872afe239437b84c3059a1a249aa8281010e0ca419190fd041a0eb40c386f504e24c94ad887310e7e1e1429e85830bf2140c481888b11d2363c44693411b4123c602c86f711e23cbc95e48f180b2048c9c9942526d655fc47286750082531c2308e1d088a3cbc5fc8fe31c5a0ac4222936b0dee130c01088f108d218e44ab82cd0d124cd419190fd1b1e4c92478c8f111d621c448280731f2e054c88e8fdf11323f6270ec0590dee412422282b11e5e3872716c199235d3876166868906520c8c87e8e4126492fe638b8bf89bd3048c31292e29b8b1f8c37e86010c4233f2684c5eb10ad05c63ed84d1277215ac0b84bf98fa64a4cad987ff10aa15dc428496b894e4cd46cd876f0cba1cf4319937b0701125e1588dc480b319d437b80ed08c201044ab82cd093e12ac27b8087259601641438f8b05020054005820f17f2016c24b907b1a1241ac4b54d09859a0a1c14080ed050e41ac8344c218c723872446c0a91c59125e02086f7059a255c25584f7010e01641438f8b001608345fc827105020eb487e8de9111a027c0c384c300423e948318c210b224e7c9a8849720b9223614384c30042414c719910d1fa64ac41db8155201a441c09884979c3a125c4464bf9850e0a0420c805d01de573202cc95709560b349658041010e13dc24f86750dee1184684827104d6016402d813b002a083c7c8907b059a43f40768ff120ee2fe283dc65d0eee1dd4a5750778536345c835c6c5202b0f441eb80d89fe303b426180212226414c719910d0536345c958900d075a052c90d81309f230b3425590fd09ee130c7c88fe7813e3f860c38fa520c644dc6104f91830e130c719910d1fa64ac489b900c9a130b344ab84ab21fa010404386f701da342414d8d1726aa1064005820d00ba4e746e3809f1c653e2e4ab82cd224919d633a82cd12ae12ac96991ee8ceb0b3433a4dc58e2e481a5fcc09f20d119d67c58675050e010404584f70956021c68b90fd11f610641bf897b036d19d69a594251f2219d47c586f717f130866e38dc525623faa5fcc041011613dc25594250536345c87e88fb17f2308499c8c290daa392a7c8cf8b00820184005935482e31f6c0b84f8b8dee37a60768d09a0d225ae04f911291f70104043829b1a2e555c20c88fa8def0b349a594951a12010404386f709160ac4aab956f11f7002c97b46f78916010490a88fb27225094166808b2696127c27b8de90986008422a91131fa6414c886908d222a3fc40aa828f0cf619e44b590c9220e1bdc806861f0faa05c26f4c09f1bd1393e33d896a8f9b1f34a7f4b299652078c5964e27895625a26a6cd4d02aa052c7c84d7b82b23f3a6a6cfe7029e3e7a4b4c29704fd1cee39d91a691f70104a63848b08c255ec684812325ea09c413588fb0c4225a40438d4d29c925a618a82031a9a52ea47dd2f504d609c4091804124d6531ca23923b2b6241da359d11f1fc2405488d858b12d114ae29580b101b51ac69eb8142832f0f9406f41638a224942040c1630d62065c47d81970a2e48643588081032e058c04a8fd3220e01c414384c3004211842228213201a0886344944f04421b020cbcf75013e3cfc22281631e3a1ac47bf809f1e7e056caeb82871ae635c4040921909860084194832d04260b2c7968983032e059cac340818d6248640b187130e2e1acc04088fb812a4af2040c1630d62486438987170d66130c0108287012a145c03891071fa6445c04086b51fa61114109900d0da7059cae54213a68223b48ae887d0a324e7c0548973030e53a40624081a68223b48ae851900e2145c04a82870986020434486c50f6e49c42dc910d0b1a40340b3819d2b0d02060388517012a0084034934111da21f44738519050e11546bd81a5289e40349cf80a90102084a359cf1d1efe3dd47c493eb1f151ac6359851702c6486436986b3012a486426881630986008428b8fd31c4e) (ReplayFast.packedGroup 6 0x36aa4bdc4c7098643724b5c14b20090efe05783bf2bfd255e0ab8ed485ab130416a44a989521732499c03101d91646261897a82631644996813091f712e49f189031d7d23c6ad287d089b3062c9c5859109b123be15883290796366a44dc52527711bde05795fe859b4cb498a41118726097a02cc0592726048c02c802d00820b34afb405980b20444255c02f092a47ba088c0590dee04442558d428def044439e87310ded12ae2558111013e371a37bd2c508df133c23744ab822212ac37b8e2a8957016408885d100820de41bf8957059a127c04381b709561d061dd86b289571cf4398846f8cb205be24a925480b3044402c8e10822301640209425022205bc0d48e16835f06bc9c5416f82de010423794c7043d11be0b78041005e0b3409d820f092a11ba0b7d42500b204440b793cb1db905bea1280590222439404f84ab2081044602c8041022206a40b792cd1c0d05be02081a902de00ac92084a712ad06a622c802f248105be02c80411ba636140b78d310052490c9d5416f80b23824020949902de38349ee809f1b5d05be22b8339067a0164020816f1b32027c6d78199011212a40a2416f867205bc3598e1282df008c33d828f219104469e5816f022206a2359c29b1a2d11be4ab849f059a11bc23688fb260904460158041298e046493592a1257e260ca729345062a04442af8202835305bc02081a90bbf125490a416f82de12ae0208957059a12aca7292d323890b5626484bb1da50b460c39136843f00bc24a92c682df4f2c0b741af8bbe06ae448893282df06ac14381af00b2010410f82cd0116021c255874102dd087e02c90e122260b3410f41ab835e06a40d582d11e0a087e24a88fa8357087c0d481af05a201040438187011613dc25584a9093e12f40178495251e11bc97b805f08da0dd41b381ab0832108420985270ade3f84359854f030a192459486bb0f69087e776821f03510b4602082d105aa11f601784950881087e10f8041059a022c27b910d010e061c7e9802f226e11f4806421f898e4a3c88341af835206bc143821e8e83125401792f708320a0210fc02f0082255c16684ab010e0a0420c821e835f06bc0d2447d8356087e24a92f6835f50940d481af0e8209c468c88e504d619ec020821f09761be423e8e7f1d4a3b9c22b8dcd2562021c1878315062e2e740e78c1888fb12ec1388d1904d601041668fe7010d11069ce805e843f06a40d782711a321d04135867b00823bb487b8fd3221a007c2648457219240349589446835f00bc020849500c106a602c90e102df3b6404f903c825b284c10c8a1e80b304b4ad393cb00b103b6157960680b3509402c8f0700b23bb40b7812d01da368402c8f051d7204b408c896a82df01647768059035e3ae437b84df025a3684076949b0df2456c47589050a0623bc44d8907050e239c32080270cf64f44135827104b600ac02c84550082350c5fc8957059a04ec2558087040e0cec14092b1043e1064749833f070205bca6985311de904b64789393025a4c748b4849f08fa079c92d412d825a11040d4942500b23c1a478c12d088206a402c942527963af2220c44109164e44941874110573ecc846444189164e4402c8d291a5630849a58441279906a69e581a9265604b469141a9a79606a223ec029008245a49c89393093e128c921847d22d2127c9c9925b01de4f0498e816d036d11f66b2857924b106a602c8eed03520b541688d8f025a0164020882b00ba35046a1939c835304b402c8041011612ac0d492cb1ce506a602080ed293611f46c7808b094e490427b8087025a01646fb81ab035223c41368d2b130523c62558e1d259623c270ec06100ba15cc2bc84a708c24b0c9208eb91a865744aef4df789be19ec22a8dcd9dfa3a94aee8e929b1f04b40168d2380b23ae223ec0ed025a016475d8d451a8e4e4c220804108fa022a096d3cb0259348624691028ceb444c2469100825b509402c8f0701da526c33a812d00b255fc6c54675825a4dac02c8455008206bc33d915b11ce048c1668087033219d44b5c041059a021c0cf8957095643f4a638059120e0a1c7c5800b1a864d0a33aceeb02de3a320d7c0ed00b23c12096c0591dda016433a8271025a13dc0d78d8e825b137c02c86750e82362c135827101da11540208f050df219ec8ad890711ce23ac4ab82cd050e241425580870502140c87e8187075a350c9588e9302de39f489f816f015204b40ed8ea28ceb19d4245804100c2002c4b546758cea1bde27b89568ceb016477680ed00b2509437b8f050df2456c48388eb059a0a1c4828323088e19d24b5c957059a389a483c0271f7d03b6076890700b24b14166868921fa350ca724907808203b48e2800b120d242e6918d210701241e1669354911b00b489040ed81da255a26cc88b125a1782076d2c500b203b49e884d9105709b475c44d988c203b49e8826b04e20104253802b24824b146d084f709b222341438059284a084441586f50e2e0c5c04389071dda061c33a890111fa3a946a18f071dfa3c2430192b10fc63734749482ba7a209ac1388041094e00ac920896b05aa3e3404340ed81da4b1448340ed80b24b14776890b105609ac1388059258a13cc6c584f709b2010437a8717062e19d40438903111635046a180ed25623a4a485c82b04da22341438461266a))))) (q (q (q (ReplayFast.packedGroup 6 0x477a596cb2d166e16a459552bf8ace12142aa52b181a65582125c24b25614af6467919698ef23346c74861897631da42fc86110bd4aee09192daa55f011c09192ae929f12e42c689630bf64bc234bc3a704e516ce2c585fb097e14649a088e711da23acaae915d120a16cc34b8ebe9193048c0238493286d231e261846889f312fc7f842e589f20104172805f00c2368407895048d4f23249ed88c7129e239c35385a908c94ad6167955ea563091c00d52a78eaa1e4294cc29f2532129403c47af8f5e1fda94fc5352961456612482e6a0d313e48ac4ff182a23fc22a8c12325ea09c41358551034e0684ad88acb1305154697a812309de080c225843b00be15444c140f5a36610840da81bb254e03d40a147498d120a023a1c64121d116963a487430b49408e8119068a52f0e54a9b52938e661d0c32f5251977a2e943678bc0a49f03bc2f481b6a4871ea43f4524184320692226c17f089948ae0d081a72c0148860bc9178a437048c9b25219a44224a44b951ff80ca0184022939ca35f061c98a51a7898251c24adc94312b5463e3d287bd28b648926fdc24105e609923e0c2491bf510ce3e087250f8910be20981f103750d562198355085d45f64198f00a27323744959138987f2e7c62e85db187530e63ac91ff28bd2e6e9db842a97332e6461c8b9b0bb631225cccc3f173217545d14c3f8bae176461f4e01997a45f47008cbaa2cb011c248802f263201842ae957d210d45860178491008e018a8abc4bf2729113e312844e997b1f7c65e4d579aae4efa80bc297202d25ce25f8972a2ab1c1c94f513b897e48aa896c7072bd93afe25c8ebea24b0a94ac34db7898e36da471c3fb11c5448625f930e8157162c055498f89da263a6d2c3a31b4934a60bc8d28998f1d946634d8f880e363a36cc1a90db125ee25e897aa02b1a3c80a511f8726568a283c4bf0a0d36e60768db89c6b0cf471a485d80da217288ec257293d177627485dca237158c2fb510380820664ab192e0a1fb124c90a444f889e4592272c45709c9432627a924e9913114464450b3aaee532c24f92faa12b45c46a9508d91164c5283bc189160d41ae33d93c92291405614b9580a00b00bc9a34ff1804a084a7f3c00926193f8e14e92969fc31eecae34fdf823205d40fd4fbf82b6458496b4fb3a1de429c38290f29f23024c78b4f8d8946127ca31944d08f13e2e1ef8f7d87920a0a781d451046d3c06372841f0ff13b461fb827707e13af6004800f00c13ae60498fbc9d6f3d940498ed49d630a2414690949d2f3df486080931de9391e1448e418c8219e2713cde321dd3876208841d04053836700917d1c0f38047064cbd997a45f47008e06997b202c40988051979385e20e82e69c1b207c68a4e01904a203c7004e079016200c65c4e019036344a6fdc41d2b6108761b38437082e08726fbced1007e39726f1c28f051a41c26e9d0ef1d820a2c757493b862e24ea6b2c4bf2ba90efe2d183be95fb463c0bb8d6507ba2bf2348c02f24aa11b43ba86909b9f13d437986ed0fe21c8a6e6c047090a55f403046918d2219626e4d577260a4ea26dec98b0f7918d612886350ce536ce10595f89b5f01640404dab81ce232ca594da5909247da680c34127ca098a663c389017e0d120d8c7810c5606c209bc137198e32bc4098d00998f20444148cbe826f2094411880b196503c607780f10111033e07a8137019e4c6a57bcaf70ade331a6d0c08b083a02226c8cd911bf63a926c8cd911dee05547ed4d9182ae056473f4d8f8f520ec20e4c02d046e0e64b0092b9039135fe27a95e081ef143407b80b69aeb187ca8b4d4581da382214ac29511191d3604a8d70867b0cf46a280951afe1d346ba4d7f9a8a028402c8d1b1c0135e602684f3090935960bb811b26cd351619e8d1b1a891d366109486867b03b419e809b0e9a53ac700433d8e9a35e46b28d75279602ca018c03102e60cf26bcc1a91af235d404d80951c024b9c6a24d79984206a43a694869acb384c6b28de501421d346984d65a58a01646988d5f812a357a6b0c17905710cf619b833d22ad356e0bc94c29aaf0cec19e845b29f9354e02c80b29a530ce419b82af1a5134ae267816500cd34a622283ec9a4b0cec19c935a9a370a9424dc33b06724d22076c49b01da028c0508d24893703b4174849b0146026c6d78d530e9a02ca68bc6bb0cbd2ca6151916c86e30dc41b7833b067209f4141868f05cd1d36344874c893703b4051849a8e9b0cec19c82a70505126e69480ed0082026c6a940ed965234ac3a680950132349407692e71b5d03b6695874d01322ca404a8d25258a372425d8b9d1b660aac6d2802909c201acab2848d11da457484d82af01da36f403a8d7f0a32345c0a38d1b093616e2695c0591651346e22a909b02da36f478f8d908e9b2ca43a587470e720cec3a683391aa6027c68d92c500520aac5ce8d751aae35849738d5f091a34ac1438d2da9e601e2695c33b120e4c2c6bc4d2988b200d49204d238a6a52d268cc48d01010aae155888c973b00a45ce437386760ce46f1433586de0dcc19c833d027a4f5c19a4d1786720cdc3db87bb1b9e111c1f74c2186760ce414d9348911b09b44464b9d86760cf422d92fe965336ac594809f173a34b20d4c04103512fe63af954e973b01040d48de5269e02ca594cd5b0132) (ReplayFast.packedGroup 6 0x52dc83ac68f0822092495182e69d633ac483a53bf80a60f64222805925ee3d3681080911e994bde1368da2a5e31e941d9945b2a9d404e7ee954b2025483e1cd876d023e0d4c3c283d9066e368c8df84392c0131d63b6878500ae0f641cd8337237e10e408f83532c02368a5f0c4070d96519a577cb771632082610b81a480af0f741ed857917c22ddc1ec8c75088a015c03a84350916016c91a805915de4bc412383d928de08246a18cca97c331d4222805707b20f6c03a848b00a648d402c93d101022f82808ce43051a34f263ac123202131b66368c750b5631c2636c5b10b5a31b2808c3d907b640442bc8053048e0f7402d923525ee2c649075325816651da97bc2fd165a483e9bc80b321d131465fe92ff18a140461ec83db0246015c03a8eb5a05e42ec04f8eca9d5b4f348154c47816642a25f6cead1e8e024480c4be1a41e3d925dad0c5051e491c83a4b77976a2dda129cbe1041a094c13e4b2d965a2fb48088c4697db16c42d68c2c96332fb458c85ad0b522c5a5f6cbe917da16ac5904eb19d623ad28a5c0931e753ad677c828b1d69168637b83bf0b412f8610694f105052c665f08b18a02316ac61a4d6d813a027c6f9413b86a2033406983c507ba0cdc3c48ccb04a22e64a7887b524f204ea5ccc4ad00352bbe04092f6811b104c04681b28b33026472c442f882610bc046c05908a5014e1cd805303f20f64577808d06f2166430f84528b3307e402c93251b8d023602981f90ade0f741ed84a90736187c2cc845308261044046937895df00a4a50459980a60f741ed856f0af248741ec83c5066e10d44c1914b0505088e81e81551f91014e1ed83dd0b9251ec1ec802d00a60726134820880a7048c1ed83dd0b9251ec06a83d90a4a15cc0e484ad0b3202dc0298da283930f6c1ee85c901aa15cc292852d0aba4c14a3d824707b20f1419b85cb093e12842f682230286050400a8413037654ac0e480b31bce382c0518db084470f6405b8da30942014e016805304451d2680893bf1d2605647f54247866e0e6c1ee83db07b2091c9828d6d2b7a56dc35f8b99109a15bc577874908264e7408f857927621cc41908da306a54fd60c59156a7cf063c8ab509789d6425a6fccdf90126027479f53bfa77e40426fcd02f01223d726d1c02d19b7001c0304b9987ba0f641cd833707b6091c9828d6d27ce0f6ca61930507ba0f64ade95b7078a332c3989259173206dc37b94c506a52e663c5814119b64f045cc8b051bf237040518e2a97331e2c0388b991b46052c6e053c19a4e34bc0518d3a99b71e2c02c8cdb160a2e640388d271a3a026469d4d6dab6e07e422281ed086e45046ad925b27824fd469f8df9012635b29fac78b160a2e6403894911a5d4f9e208956e8e93446c313424787ba0f6412386bf078a0c643a453d19d423ba404c8e629af735ec7d053bf829a054c752424787ba0f6435f839b06ea091c38893bea69339ec7e780a11f79091e1ec837507360df419b92b907ba1afc12395b7299a4d248a593d125fe4f8e0459378a7a34de416d8258a6930f741ec86bf299a0dd41cd837d066e4ae41e2805727a200549a453db813a4f229e8d3d72b6e4f449bc53d7894212bc36253d1a836022a9e7c09f0142025479953cd9d8e4f2604f90b688e7133423953c1ab6e4d8cadd85f2a77f048c229424787b2091c1e2824904f94ec60fc884d08a52dde5bf8b690b522dda1d9c40507654e869fe8984a72f17642069520a72b274c00d53939396006a9c8c6cf282d4e065b3881916d94df63aa876116d94b063ab875d17152dce1c994a8961b2e2c5868b2116e64b045b7537b81664de2585cb0b01062d0a9bcd37926f6025c04d9052a6f73dd40518f3ea6f340bc7ae8099217533d6828902d01363cf266dcd6b1f05335601980748953127c2544bb5976a16ac2d68cda976b33542d88cf49757070c0ed8bab0b622ed29b3d02b209e026c79d53659e363ba25f0cbe10b622fb29b1c49f094617ca9adc1ed082606da9acc41104a6332a902c1ed24094d466b59344a1e72e2c59b8b45042e320a5aed0f31b5e3c224a1cb5d102e200c5c446679286199a9a3d34521f636bc81e809921c135ae99685171ad54d1602c8e67268736bc7b3532d9e7e145c752532b9cd602647544209841208da641c24119052d263ab8b48a43b129490e51e3966a2c948f18b10821b176c0865329a8de3b6259fc4a5050122fe4c188be96132c240418b3e96c7421c24184f10cc12d765c38b8b10162e3a5adcb5b16c616a45ae53259ae602446a1531b8d8656949f3520588264bea29cc46d0a72127c2519204a61f1164986c6b50cad4c163c3841519954bfe208878904aa332a97dc6b103654bde9078f35013e3d8a907c091241d4bc674d8ed301323972972cea725c73bbc04c8e688d631ac409e413b84a204ea970c4af00320a1296dc5b10b5a2a7a09dc2572561012e106804b0275474673390fb9d4a35ae04c8eec96eb441c77b90fb1a3243a25b8c11123a21e3a587cdbf012235aa583cdc11a7e02446b64b05960a2c1c5b885db16f52c1e2ec85d716e92c165838b050baa2c3a969d4791ce93c6e763809b1cc53ae675c8f1aa59b4b34a4180a128c14b3676090a1012a3d4a965d2c921561be485052c98e0e1bec87240878096021a961c4c509923b52960c0eb0726)) (q (ReplayFast.packedGroup 6 0x2cf641e884d100218645b48b3d024e04a49ad8b93172a1d5c5f64b6997ba2f6c5ec86a30eba1e3c5b3d51908652cf659e8bf317ea1d5c3d2901128152cf6a0687a911a2235c4b8898b28162fc43ab878e965b20040fc856f01aa014c1ec83db078a0f7408f95110c3e25ac6c88b2c965f1d745974b2d966a2cac59b8b2716222c663ab8e432a812c3e9e4902a92d70e6c08f83d900a6469411883db00e9249622685f50cbd0726823896b1dc503561ec80530afa0724069834d01aa15a41e280cd124a2cfc1ee87771b4a1e141ec83c5066e4c6c2368b09a4f6197a4abc4150ff5249619b83dd07b2014c3bb87851b4a072406a80cd069a15a443d80d30736225e2089359283521ee22c845f09424c6c32f41c980a615f41cd81c923491b1e20a883708a5153e5878e9b12ae39da123c54f0d8e3a3c73d81491d41072611895110f0a0f641e2806126b252da02bce8b1daa054473b405380a651ec1ec8057005a09b42b98cda80af048c0e483d900a651ec02b83db19aa4f046658bb526f107261ec805328f6015c0e48ccb024607966b68dad014236ea0e4c3d900a651ec1e2807b882252da02bc02d039101560a6907680a7047c02a805307b20f6c60d8ef702460f6c1ec805500a6015c60d92351809015e1cd807b00ae0f6c1ee8247082621ec0f286a50d462c245bb41e580ae0e6c091824710f6104c90783db07b2306c91a807b00aa014c1ee8897163215fc3c581e490f70f6c1e2839b16ce01640049204848f015c1cd8123241e0f6c1ec8c1b246a01ec02a805307ba091c43d82e9124a2c6420882ed18f20bb46388c69168a2e9423181c31d352c6617493b116321a846c88b8696330c0c68349258d4a1a8c3dd892516134ec466c85b116f924962088439176a3aac7368e8502ae2c2243dc39b00ae015403d8123246a483c123887b0d4a1a8c3dd892508722bbe21a90ce924b0f6c1ec839b183648d402a805715de111c4928d4f19952bbe7608e752762146466c492587b20f145b3800b059209f243dc3db07b2306c1ee889725ee0d4c398843510f5225e7608e991cea14640ab8b6e90f7332c11f83db07b2306c1e283dd066e4bdc5b3898306a600243a8813d0d8e2e2c8e98b208d8f1b1c7438e708d8f055c0a68e6e848f0f6c1ec8c1b078a0f7419b857f16ee1e2c35281e5048e10d497b898315dd091e7608e9917561b1a0f2c2fd05da2c640f284110492332a0f2cc6d1689032e0a88e8880f70154029824707b20f6c1ee80cb03f2379c03d8b2d29b63be203dc437088a0f641ed83c507ba079403a807b001653ca0f2cd471df23b6c7408ecd1996146417e82ed163209246368b3c8197015402b8053048e0f641ed83c507ba108c080833f246a483c60d8ea71df23b6c7408c0b004a14640ab8b6901963e0443d85f9112e24940f28d6512e6061c77f927d1d29306e014807498173a9c77c8edb1d0214640ab8b2a980b3bdc73f8ed91b2214645954bed9c861e3a5bfc24116b70bac8e94b2faa9e502c3d08c12961f2c3c7e3815520712c3e0ac815b1f391b1e5ad84631f010156363805503f2015c029824707b20f6c1e283dd0736047c91a8bed001200b45978447086a0164358854f161e40f48c9902316fd2c3e2fc8091013e3dec7bb8f631e522c3c7a54b2f83f201bc5974bed873607e4037824707b20f145b38b2f965e354c75a809d20792ed6209841127492cbe5978453082252dc0378c051816024c5f68f9b20622ed48124c0b9e623ccc7888f351c8e3d02602c091013a3d4c7a38f5f1e2a2ed61478e4096cf0f6419b843525ee0d4c398898323fd2cbe2238df8961f0a3c7f046c780aa015c0298247066e1b1c069847103f22c3c5b380b3165e452c8154b2f812202747ac4b0f886a016458788be8d8f015c02a81f90d8e31d402983d907b60f141cd8337165e0d4c3988751176a0ba421a898300b2332c75e86b1047e153c59a91d316212ed60fc93db205602848274b2f83f24bdc6d193db1b7e40acb008093082610449d28f3a8d8f01bc5da405587b60f641ee8055165a31d402b83c50d8e307c6278c2f181631346208b2f10321d740ed84fd2a9e184c49b89888d8f0f6c1ec83dd00aa2cb463a8057078a1b1c60e8c051836309c61287a50ec220643df9011930a30b64b8878e8d8f0f6c1ec83dd00aa2cb463a8053078a1b1c2318c2d088a48d481c809f21b930b60298de716cd1b1e5968c2d186a301c61988190eb61b1c721c971130a553a6f3c05729952d9e85180a121b9015663a8057048e0f641ed83c507ba0e6c19b8e4316ee01c45ad805508e23e042318b6705d201c45bb90ef0d4a1a848088b8696cf01c47c0846308e2379c5b35011a6fa0c8418c90f316313e065b78b4b16da4e04a9f95190d8d379e7c0828d1bce3f8ca5b9075248d3e068548f4d8142438a5b3cf4d00e22d9c2318de321092d9e5b38b6f09fa1a948474f4d80e20a2414790a908c62d9c27e90bc80ab0f6c1ee8e43005a01545774e4380de015c5dac053048e2ed40058e431e9a00b47584f4d888a01640168f4c9c870f641e28289051e390c862827d086a0b246654bb580a6091c5da8289051e390c8628445086a417c66580910592012c7c04bb580de014c12383d9078a0e6c19b93bf1d622ed404e9011051a417c6d184372c012ed66fa8bb51fc6) (q (ReplayFast.packedGroup 6 0x2cf45a5878905de2f1c61b8c33180e30c488f84070d9654a44b642ef8b620f641e283dd0d460bbc6d68e0305fe055cad28d970dee360a5a5cb3d02760ae416285b1115220f421c8447100207e42b780d507b20f14665823f169a1a8c17782ff16962f5c649911f072647725a5cb530ea633a45a5940d19ba233c97f8991246631ba5a9c7a50f7a463c4c2840712e233a488f8bea85ff05340a981511d3240c42268f9a85df0bfc1778beb17ae2f4c97f86f10d962f8a5a6cbc7186e30cc603911f07261e843a9840712da25d44b7898d114624ac3f482650df61ef25a5c4070d96503496c9408965b05340a98d26858b22a441e8439100215bc1e283dd07360cdc1628c9519d62cb45f4913319be1b2c3784b2d87ba15bc40082b9058a0f1464a883d19d62da44b680d52a76339a162c8a9107a200406a83d9078a0f745968c11194a32a459e82c517b92cf60298b39823e5442596c8a9107a10e440080d507ba2cb468a87571672332c3c48d0d023e03541ee8d1507b2317c029839b234a54441088bf505fe090c5b84b3981aa0f7468a83d918be014c11f8b392a222fd417f91d296730f641e280d3019a094a596c8a9057220f44268439088e2004593896d0de203541ee86cf0d962cb45b98c7f25fe342a596c05307b20f6c1ee839b165a31ec5f795110492034c6658c53060601c403a8d2e965b0cdc97f913317a92c9e466898d176122a615c813b107a2134400856f01aa0f141ee8b27115225b4466898d165a16c46898bb119412cb66728c910f525034a8a83b3024e17449ad8bac964f343c2d88ce0915315bc1ee884d115220043c74b1b900254ea454c7570ea6338a15cc3db100221341ee83c507b203542b7883d052622a45c28b89170e31dc4b682b891530f741e283db07b203542b78801109a20f414988a9166a2cdc59c87530f4a101c58d896d131a1fa491986cb164a4bfc5984b1b8f1e2cd2454c8a907ba0f141ed83d901aa15bc400884d107a0a4c58b8b8b16de2e3c96088ab163325b43c748ab8f52101c466898d11561fa45a286cb25fe2e0a58bc7a50d461ef4960875316d922a61ee83c507b60f6406a856f1002213441e8293130a25fc4c38971119a25744548b0f16321e9488f88ab16864bfc58b4b19900215bc06a83db07ba2e2c5b98b6e962f0bfc88f86a317022e34365870a961f2cd488f8b36915325fc4c6833707360f741e283db07b203542b788010872213441e829311522c845c79133080e1ea43f486cb170522a64bf88cd07ba0f141ed83d901aa15bc400884d107a0a4c1d7897f131a0cdc1cd83dd078a0f6c1ec80d50ade200421c884d107a0a4c89988a917022e3420386cb281122a64c2897105731d4c3c74293964e2d345a88b5316962d3c35187a1258240443de413b909a200406a83db078a0f745968b7d052604ec5a68b51169e2c543518b67223d04ee1498b7d109a20042b780d507b60f7409d8b8516d62e1c58c8b1c82772df441e843900a60e6c19b82b90f12332c12b813b234a08c42bc91fe875f363c59142b985262df441e88010ade03541ed83dd05722c7c58d8b1716462c843ab8be085730a4c41e88010ade03541ed83dd05724b045b68b9516dd0ae615c954112da25bc4c6892b2a9e2e0c5c786cb080e490a15ccb8117162f845c64293965a10e4223880107b20f1459e8ba5075e1d7415c87a52a9e26144bf898712e223344c688a907662c3c17f86a317560a4a587c83d109a200406a8b0f17762ddc6884b0f90025502455c40307610a4e596844703f2014c1cd91a50422187c587829285732e941d7875d167a2cb441e884d0872111c40081f901aa014c1ed83c5073622ac3c492ff199608fc12b813b234a084430f8bb916e23ab464f82b90d4643125dcc2ff05d63182455c75d1156329c65195410d462d9a455c75d0f42502c4c2898712e22574aa08c9b193e1b2c17f86a30e150ebe5d28b3d165a20f4426880101aa0f141ee83af1942329465482c585fe0e4c5b9896d12ea22ac45182c518ca4bfc64e8baf84860992162c2ff0d9e090420582c4875f2e9459e8b2d107a213421c880103f203541ee8baf119a26344558bb11a2a344c5b982ff12ea228c5dc8c810482100c16183af00fe049c09481b317812ee606a83dd107a34544268d13165a0bfc575844700a60e6c97f8d0d0486044410891a501a6033430f8df5112d2ec61ee84070f520ecca0695150fd2049c2e8935b24a22ef497f86cb17712ebe5d28b3d165a213421c84471002035402983dd073622744b68b731a1e0bfc5d791a50422187c6fa8ccb047e09825d7c3d90872111c1e28bab81a6033430f8df504a6332a5d2cb3d107a20042b780d5078a0f745d28c9519d6339c5b4896d2a752da63d488cd131a0ecca06951516d22ec25d2cb3d107a2134400856f01aa0f145d28c931922325c3a9911f0f42546a5d2cb3d165a20f442688010ade03543d28b9519c233a4351843312fe23344c683b3281a54545b48bae972b20045c9c3930ea64e84aa74b3d96fa20f442688010ade03541e283dd167a2f9c5f58be517ae2fa4203875328ce1b2c3678be325fe2f4a5becb2d0872111c02983d907b60f14116951101a6033430f8b7c967b2cb406a83c507ba2cf25becc1b04a6332c6ee8df5051234f25bbd40d2a2a2da609385d126b5) (ReplayFast.packedGroup 6 0x1962066c0cd066e0e6c1ee83d900a61ddc2b7834d0ac6034c43d8897069a02dc0fc856f00a61ddc1ec83db078a0f74161824e811b0bbc2bc808d01a60f6406683c504a610d406983d9073607e42b7813b03220d340298777078a332c39e865d167e11b2177c1f90736158c2bc808d01a615bc09d8191069a014c3bb83c508a6489c20985392ade2c22046c39b03f204ec0c880b7011a15bc02983d907b60f141ee8337234a148c1188c1b0af20bbc90e84a90c2a10bc75e8061230a011498286f30e4201c421a82ff0c53242c69381491a3d0bbe12382ef0b3f167c75e81428a47014c317839b234a158c1188579223a4cdc33986e1284d0ebe22c84a10d86197a161c06f05850bfe21a91fe85df10bc162cebd0279093e05b813b03f215bc02983d907b60f141ee839b049e306c7528e7f1b22052430a8e93085e574a127c777069a093c161c29324f61962149d5a50dee1d2412fd21d2a19093e2fa844d0cb502de046813b03f2035402983db078a0f741cd8337058610440c8845304be2e2c4ec8b85052620145c68787260a2c9c8d0935905a6093c93e87f925621d148d280b727190a4e1ee83db01aa2e2c1cd81f9027606445c286a3078a2d3c208845305d215bc58b898712ba1c3c27f857916c1097e06a83db073607e409d82c3032202342b783c507ba097c1498b21162a2c7440b9011162d0a4e1ee83db01aa07e42b7825f073604ec1618191011a0f141498b51170e0b144a18b8f2a8222ac4b642c583f210442298563164e46842e88b0c85270f741ed80d503f215bc1cd813b0822114c0c883d9078a0a4c16493048527097c4a19541052625bc4958b171712101c95e42c387b60b0c58983dd07b62d141e28b3b0f4a03545a1875303f204ec1cd852312da233416282e908a60fe41d842c587b603545a183dd168a1d4c09d91d307ba0f6c5a2823f04864c145a08b470f12200c5778cca8587023406a83db078a0f7417682c517162d3c58f84032332090446988af058601fc58592050012003c2bc8060858b02341ee83db01aa15bc162825f16fd0b1616283dd07b603542b7825f011a0f141ec813b05da2c8458a83af16461e9446b88030de2262c86786c90f7a0c9c34a8718858b0f741ed80d50ade097c046839b078a04ec1769305164e08fc5ad8b21162a2c0c20191990106234c45782c284bf4b043a98b6e811b03541ec83db011a2cd4588839307ba2cdc09d825f1666205c5878309219e25d419388a325fe2ebc598425f87b60f640468b1103f215bc59580d502760e6c0c88b2505e6097a15ccf7b1cda027c7a2425f966a1d5c8f1419188220c64229408d827607e42b780d507b20f741cd825f011a315c5e78c5b186a1d5c0c8841308a60ba418c91d304822ffa0c8c3dd07b2035462d856f186a0f1460883330eae1df41c98ba1080a158c61e852301d625b48ef91b10bb608fc9828c5e811b097c06a83d905720b1462a808d0ac630ea046c0d507b20e6c09d83c5181e1e940c88c5d0efe0ccc2d881f900a60bbc17f808d28190bfe282875d0eee234446b88d911f2262c28e86290f86118434a865685df14fc62e8407187e2e7c09483b301d6235444a81c3032506460fc8563164e489c61d8b9f063203ac0948405076606445fe42c585721d7412f81f907b20f141cd82ef181a2f1417f8c13260a0b1491342ff90061e8417f42ef85721d742d8825f02760f641e2839b0f4a0bbc5e588a117a2200c597940b12fe23344c68b76914307e42b18b27244e2f245c8831901d604a420283b31786064646a81c3010622540c842ef8f4a1d7417783b311a225c4291c3930f250bbe3d2875d0b6204ec1ec839b05de2d2c4508523115122860fc841308a60e4c46888d71142262caa7880318b20c646fd8c009697148c5d142ef827607e417748a983f231645d1841308a60c646008403244a0236093808c8a471e9440182ff85fe502a15cc13b03f215bc06a83d9078a0e6c5e38c33180e0e4c3d288a9186e200c29182b9076650345cb814d02a605442098eab1f5624cc22942b985722342454c56f078a0f64603833301aa30cc3be813b07364c142b18b27047e30ac5cb8405076603acaec45238ade0f141ec8c0701aa2e4c61942ff930a0ae64b8953a84bf04ec2b780d507b20f141cd82ff0572097c5e38c33180e447c3a988171c85097e1cd83c507b203540fc856f02760bfc15c80530eba22a420a93050ac6114c11f82e9164e148c40b8b2f223e0e4c4ba896f11464794495825f2a9e084460491a501722bd2597cbc525e22e42291c8a9260a08fc3ae80d500a60f641e2839b179a303c61d83330f4a1e0c2828b9f0766234446b88a111b223e44c586290f861a5429191a504220982291c77701720d3429184610cbd2c9e0fc85e9085d22a63ae80d507b20f144548c0f18ba201420394670d9e1b2c62848a9902e2cbc4c2897f12e223344c6911f17a22f143d08b7707662e4217fc6f50ade03541ec83c507ba2f3c62d8c3518220e4c3ab82ff18be202c593896d0f210bfe1ee81f90ade0f6461a80d518b61d5c09d82ef873610549828453058b08fc17491d285731bd40fc85b1178e30cc603911f102e1e944b688cd131a0ecc5cb841308a62ddc61b85e923420c9a09dc1f90ade03541ec83c51002111c426883d02760ae445482c50b62)))) (q (q (ReplayFast.packedGroup 6 0x8145af844326d12cc6249866b29d92cbe3ed862109a2172c0918205299a0a94ad24b2b9fee02cc0498f28964f2c8c0aa814f1e5e3faa592cb2302aa053c7f58f2f029e02847fd4b2382b6053c80480a11ff2016404a8f2a96430a7492f4b1f8d120a94a8644818f161e242404b1d8e264fca58bc36b06ce06ea58ac0c106852c4e40c85a917f114ae1d283a70b0d043e087859709a214ac9a985cc84bf1f6c12f4197832e036a588c2a329412c3e303913a961b0a9c5834b0b895e128415d87d78fae1b0a584c00d00260182583c4a1001a01e2582c7d7056e4f5a581c38b18712bce454874e95df15dc53947d78f961f5c93c4995841a0b6caab49878eaa474a4b5c0f3257d25368c5947304fd064e20292250326225644a88d48f47059c892462d8eb61e8c316872e91eb248c47a93e90b6d1a9e22a84b90d4d2496189808a921712542a8c61b0aa123e6165935491a71e941d948afa4463cca01dc03b0a2a5662444d2371112141a455d5f5015a5802454c693077a3f8a336c689099a53141058653007656fa242cda1036d0146028866d09091a762c584c50d3a1eec2fe93e11299228602390fc912f011c2499142911b02cc9e7487b806e36ca416c33107fe451c37047bf8b5a030427747af905a4fc23a6c3910eae072c9fd874ba372484a395c3a323ed09e61a6803704f11c663ab850512611c3e20e93128def1074afd46e18ebe0d0232cc505017e1482317ccc723720d62314c02f0496492a2f5c7250e56147a2e7c0e9021504362ed840d021a54842cfc91d132900e606f8039006e19721cec76d073a0d4a07ec0fd28fd15fe07381cd06b1042607481088a7303a428280bf0a8a46ec08445238ec60864579826289df1d741a188bd10ca244c4c5851f0e561efa237c7af23ce1b0a19dd13f12c50b160c194c284fb19ec27688fe846304ec19d833904620a6413e4231827630841188e3500b2350409982c4846310bc09d846f0461126e24685b288df04ec02c842f1abe382221acd37173a386a217c13b03cb01640f2874d1c5d0b160768db90122359a155c5710ad621620f2c1e525ce34da14ac7e309b107960f2833d0d2a1d2c39c846f1a81079617f80ec827704ec6f8833d0d2a0792149ccbd1c1a33020f2c1e5290d089e0f88088818f00cc94c403180620a1c24d80c700620a1c113871c818f308401880c7050e0cec19c827c818f031c0d280311c6a0a3c6a0427da9e64eca118c2311a61031e0188287111900c621a8059006210d40638d37053200c40638d3700520cec19c8d2c818f00c421a80c7052a3762063c0c7086a308471a867b0dea0cec19c8337003e0a5c13e831907de0fb43db8c4a806300c43a68d40806310d406386f5055603b40bd833d0cf61a543a587390cb20a4c01881a51c7e383c6c6842f25d9031e0638e39067a1a54076843505d20b143a68d291a9112a62ff958888d322944bc95408873237c4b88794886b031c68d871c885f190470743738a7a11fa113cd2506e1031e063822685ff09b495d42c580b2079206ad48501aa02840d440c7858a1c4c06342c580524d34113c2271c5e026c6928d708353354c0d48e08844f0dcc1134293892a44c2118cd291a89089e39187151bf907966a981a91bc904ee0148df129ba03b206acd53035234c2063cd25290d02de2f5842101f61fec3a28554814f102407391b0811b559c3c940538246014a03dc04500c1014e04680d500a60f6c1e283dd00f625ac09d80b7014e08b41a688010eee005c25084ad1aea0bbc0a18247058a27344ec89db138e26fc9608b730b52390a053c96b00f6111c05380c383ca4f02053c3dd07b6014c046807b088e25ac09d834d016e089c118801b014e18e4080833f0526122c2b984950b920bfc12792cd004a164406380c3230e11a217fc39b0276014c11880b7066e32d217ed05b27b63bd2149c053027602dc118822d00c102de1cd813b069a014c118822d12d601ec21c808d07b60f141ee8337001e011402092b9260a4814358878b09de02dc5828e4484a7026472d407b82760f641e2807b0736094c1ed83d902763354149834d00a608c459e808d0c720f141ee8101067e0cdc05b86b1014e3af42458573092a17242a780c78b22093c012846911da21f4063851927a2055482780951e7502de12385c90ae601848ff8045016e18a2149c39b0276014c1188b3d011a0f641ed83c5066e0a4c2ae857319aa094c0308ebd240a011498285f1160a0bf421a8b0723fd0bf666a845308220bf47648f5b012240b217ec2fd16220bb458942fd85e60bf459242ef88ba116425085cb0a790b164e8938c85270f641ed8c1b05250b0e11882270eee0cdc9c694f11732034a149c39b0276014c1188b3d011a035419b82530526104422982c3091612549a842c38afe1e2c8ff429382760f641e294b684a701645da8452849f093c73885cf1e21093e1278e53013239e2127c5cf013e3c6209dc0530736047c8d240d38f6a49e2046c05316720232066c32108a60dd413940b7816e052c0a78d80816f35f40aa8d92811b0e6c1ed83d903f204ec04680cd183602dc06982470af20f14127859f085d093e2bc83db078a0b12069c39b011a03341ed8053234a0f742b783c5243a3f8a066c05303f20f741e283db07b21ddc2b780b7069a033439e89250526) (ReplayFast.packedGroup 6 0x3d723e2c811104631723cccc5518b2203462146f786ea19cc8f546998cba0ab432b467186ea1fcc338464585c21a3c1da82848c5b00bc24a91fe8c270e9437b435b86b625822fac5d5131a4654a90835f28c9032e59180cb1d8d17c605f8b688bd70e7c190922688d7200c3d0940a838b2c540e2846a8baf0ad42fa45c984160a74a8145238ed2195a1b0ca41103628fa1a2c75327ee1e441af91d682070e243b18219068a148c45e836110c6040a2c0d1b506a914863ab879289df039c1ff91b082131414084890f0a4110ce0ef810a83a71d4c40c8790822b074c08a872a87c7104418a845287531a9432242eb8ebe08541a093e505d504561d4884b19922124668884319a6200408a8c8507b60f645b28c290b5a1a8c2198989126e14043094115822a2be41c488d68753212c664811503be2be21a1c389046b02ec3af91bc838f24544438104822b071c0f68ba903e62d942bd8cc90ad215d408a8cc51986014caa48c8512324794aa341c78af6332411a8c8507b6014c5b280ef01e62ea42f88cc50bae071c2ba8cc307ba16ac2e4905a846b08d45ef8387075215ec66485750ad2330c6628765068622f4489954715ea2d942d483e319a508d611a81d30e5508d61d4884319a61d7c40081d30afe33442bd8cc90ad215d46628cc30a0a16a428f891313121f145fc86a3046a323a1d4c575198603045b283e3198603045b287650af60ea41c384ef17bd15fe424879c89df334c6618cc90b520e8c1ef83c91852323c3d284ef199a1a943e1897f119a46646358411062a114c4248cd10d7e140418190bc89df30a46698cc3199216a40e98da52b3a334422385010d460c0c85e88f1216d0ea60e988d70e550bee40f8307085509e60748358846b0f1c61441d38ed6330c3b3879703a608d42bf8caa846b1db464281d315f20e243b58cc3017e1e5c1988769199a1d9c66982fb280e22d445e8865232a244c2c08561199216a441084ee83a71e5c3b68c850ed6330c2bd8569199233143168ba92a92247c8e3823519560e141ff83a903a610b211ac76b19861db4642862d17521d9c66987970af633242d48569198a1d4413c949701822d94aa48919119e08d42f58c6a8c5b1e5c2bd8cc90f321da4666876d190a1dac661876719a61d4439c80ef0c5a1a646358a971956104c0f6845305d22a641c38bdf22660c846678cd1103a14043864a99a2522c5461483df16c92a5e3b58cc30c5a1e5c2bd8cc90eda32143a8838507522c545b281e703c641b234cc76b198618b43cc87970ed233343b68c850ece334c39c8785046a1bdc6558bdf070a0864370462d8ad23314282876719a61e5c2bd8cc90b521e643b48ccd0eda32143a887390f0a22d445e88b710ca233448988dd1316551c28e8b650d324e7411f862d18d608d437b8cab17be0e145a9462d8d321db4642876719a617ac316838519551a663cb876d190a1d9c6698413083232ac64783a917f118b607787970ed233343b38cd30e721e142f58cab07522dfc219869905e258045ef45eb87922e022bfc23518d61db464283310ed23334669875d15f202fc1c48343116a22f4432919510c6244c4c5857f0b02158466485a90bd613bc3e1881d0d2a1a946688c290b5f0c7c391458195f21d742888a97153233142c087830a0a03a44af854515ea17e431684e30b1617842d793568aff46543b68c8507120cc439a8b510afe333c6648561198a1e0c4b280a708ea08fc33942fba37e321413c83ff03962e4c661876b0ada156c3ce8cc9198a2f7c2eb82fb19a620848d542fb8712507405d8b6507d630a410a82fb0852237c45c891b2a260d025c9d1bf190a0e243b2874b06b109e607380eb15f215a46624235a37e32143c2841107461cac8d487390ed61da4661823517be0c541248453070209cc8a081bf01ca08443178af8846b33346618cd30822321412d8219034a08d4188845307be09e46b48b650b6203047ed43a9875215ec8d48cc91042334a5c8c97128bd2e3e0ec835490c30fec8cb44df89be21825c5c76306812e0e17b83fd08612e068cc8c8e91af111c400884b1092210c6648cd119a61d7c5c08c290d46235c5c18c6b16ca0f2464787a50f7a261445c834104220854acf8bde97031d7c1ef83c716ca323c2d6954f130a22e4a978b1501762e0246bc75f0d462e0c5b283c9191e46643d288d71b792e0e2d6945d017603045c0caf90aea330a5bfc3fd0855256e1c8843123b64a9a386c6cd2a8a256c3864b7dab3a1afa175c2eb2a612dde24a924a82bf549c0af889311a92dce3b5872a96df1e0c1b1891d0a8d2db67ca814f1d1d05860af814f02c1064e094819296d7475c3c94b69871254ba5b3c5b11f292d8606080bd13452d6e4df89c50432274a0a4d203029e052474d4b538ec60864680414982923a2a5a8c781048a029a5a7c75923f12d3607388ca9697503c8ea810684ab1ba412a86ee968f1fc438a93170aca215a5a2cea51687028c5a0c0591d952cfe266846c967b18d4339845f00352cee1fe8241071a4dfa59cc26d2ada112c1914b3781de4d6a59ad0eb0e8641fa597c22b23152cae143827e95971e2c5654b27859e25a237bc2490ded2c9667c8cfb103632b20a7cb23029e2c94593928f1ffe2cac592814f028e05547f58b23164e18840918ff71b3e367405c8b2f0126)) (q (ReplayFast.packedGroup 6 0x1da41d191a9237e25fc5cc889b095e116400c800d0476307460f827f0632389c6e94c1f92fe11643e28ae1159e0064006823b095e11643528edb210a04b4144821b215227ec18a8968983b46fc39587690032003411d83a32352289c50f872b0ed60e8c8d48b99113612b42508459001a004c87787bb166a171460bc57b0aee017a609c31f063209fa5e8c45f08b62f4257ccf4d1db51f16877870321c114ee5068ad3248229621dfcacf0d4a2b821a7c45f08b20064006865b0cae0d3c11940578f8a015a111c459207a383c70882230296056480190e9077e2be429d927897332e6422c90e1001a4d34608c0a11db1303e2578019054a0a0a606cc0d181e2b1c4018ac4981f203440c8aea981b2b9c57488071585089e00984a7044d302e257801918130f64603c3c505053016173827e98030a943614bff81ce0d0a1abc7710a79099e22f845b0dc644ba130c26706ae0982096c12d042a085c5284b9988b22e648534bfd9506226c22d8b4314fe470440e8a7d14f211dc2b08a7697f3122c5844bf597ea2bac40a8ac497eb20844048ac697e720844138ae697e32f6c573882715892fbe257801907ce305a5f6c5750ae2018a5f5c56b15492fa6574880915cd2f9e44d8bdb10362024a528ae897cb226c5418a811006206454294a514f12f8e517830b14790f2e257801907960f841414be18c364fc25e9cbdf17a628325efca09073e29fa5eec81914f12f6e40d882115852f664db881b134d2f5e3da94cf16092f562578019054a09fa5e9c81714152f4636f866e979f117c22d8add2412283a5e6c45f08b629f490489fc9797117c22d8ac92412281a5e4c01323891bde257845f094e116c37b4bc7874e1ce25e2c7870f5649e2370c3850dc104265288aa113622abc1c48108978702fc7d74109817e04225e0ca93152a200c54d4bbd86c228ba5ddcba514192ee622f845900320034a1087690cb92ed62be805c9763006400691bf175f56741194bad947a28fc40b8a40975312bc25086c306222d0a39cc4af094246a48fb87690d790d961b2873923ed2e6622c8e11095e00645cc908317512e8e5d18ada9757122c0304ba985622e64164c031095e0064006801304fe55cc1649256974b27f440d8a0a97472b6440d8a7c974311dc86c4b9f94e62a4c40d8a9497330ba411887d6972f12b425085750af617125a1cb4315c22b7c40d8a7e972b2dfc5618ac5102e2b025c9c29b0d852e064ed89d7102e27625bfcb7f15c2208c5734b7f903a206456f4b6595162a5440e8a90968b2d14409882515d12d765ae8813103e2baa5aecae510122b825a2ca8510162a025a1cb431506205c5404b43904a207c5734b39904a2b0a591d4a501112c7658e8817103e27640fb8a80963b276c57381f7104a2a0a586c39f07c52be6250845f08ba1f349dc4a99801a004c02f410f895a043a54bc4ad094e446c2f9490f8af226d2478c24d0ced226e478889b0572243a4c4c7730471249600984a712490ae64c482b900b2433c05180a11d55262604a80991d55243e478889b1de6416404e8091219e016415c48f18942003403c829911e22c3444d9059121e433c05980971ef5243e478845921cd23c6478890e92ff1284006807907be01da478cb0d05d2226c22c80a3208602cc04d8f3e9137226c86784a1001a4eac478889b219e11645ae47d7895e128415887d6921f433c250800d275523d62e8855491e30034009932091af54f41ca80e923ad233e0498f7a91372264250942b1e11226605091168fa3457c2dc47c9a32e54d45b4469181d20e548f087908b2f0dac90f45259dd23a849e880a300b23b1a232ce8d1cf2054477442958e061bf48684177894a1a42087c017027e0f4c0a240b187760a949e940398ca63b6431c80391cfe02c477b94c50d1252e41d688891d2502c66a18d410ca6194432588a924f20adc2688597295602c47838b1d20d2235a058c6530c9652ac6a186511a82165c26880b11dfa00e44548e7f09d2043c749852f0b8a1f446b485f91e120a54752410f8ca6192ca5584d11a863504454889b299d02c605894d11d2502c6a6283ad007239fc3298ed90c7202c44448ea52b5e3bda058cd431a8218e432980391152533c2cd8e7f1db202c40c381891cce13dc2a485ef0bf2185477b8507124e25ca058cd431a8218e4329864b007222a4a678e7f1db2448477b84d1295614949d14039823e00e4058861b26d63bb47338d431a82026c76582ad2ada2ce40088043008a38741a583808073194c76c863900723bdc25f889902ee043c288846511d6241446780591d963bf46a18d412b822edc2498eed1e0e23942fd87010a05043e0bb80591d96010477e80391dee162c44c86531db212fc08f84551a86350446795c113324a845db84931dda0cbc749822d045609a478388e50bf601b4a6980dd070248ec38081471b42252475f849f0e4223d448140398072043a0bbce6721f63bb46a18d4101363b2c156956d16720044021804506964c7a087cc2301633a947768b4323a100e66a08d43023e194401b864b0a62043c0bb87c924f2533c0588039271a01048e8489989162264ae0909111af399ca368eec91333a9444c826d1d96233c04b8e66919f2d14776489989164a32421c4dd11311f165918f8f1f8d1e663cc87c51892202c62247f3a686) (q (ReplayFast.packedGroup 6 0x2a12624c41f0dca4562492c149173211643e290ef0d4a285c5ed81971886249459a89fc924b116487786a5142e05f40c18c4920363abc0488f49124a02748384bdb8f8a310c00c8bdb001a052453d8b9908b243bc629823b05521c8a629c3e907ca2a0c3528a168c8f29ec108845f0032003422d8a47047254b490488bb14fa24f432347c5829229fc5cc889b08b21f125edcb9917b60aa43918149173211647d98a7e97b7310c0a484af17b6314c1e78fe298a72a0c44d84af00320034119959d15022d0c4018a8517e62cba5edc4af07ae3f8a0cbcc43032e12bc0a48bdb0ad22a0a624c6a50432285c1f28a4697b7226c5cc845921de1eec8744b35863a1c8a3a1c3e518a5065e62181970e860f941e98bdb053a2cd25edc74308b2226c5cc881b0f6e05245ed8b4321de1eec624919b124a0c4c1578f6506c23b54041809113e607aca024c4991362e6422c87b702922d0c87787bb10362fa45ed8427280a05e42ad8eb6966b116444d8b9918be3124410881f08be116c62d8b3515822b3c52a85611566086450485771522482462a4c5fa10a1eec83f4c5588ee2b5a624c45908b6436c3dd90d6966b2e6462d889b1042116487787bb18922cd455d8c4f801a004c2bd805c989312bc18e83a704e624ec8fa47439136207c5cc84af0032317c6278743074e312449d827e9893316c5118acf0d4a31223a1cb9918b6226c22c90ef0f7641fc3a18c550d4a04b4503474388b241fc5cc90ef18b61d0c50f4c5f973200640068c5f069e3c0a62fc4af00320034627959d18a608ea627c89b10361edc0a484af00322d0c6278be8832f12bc0cb8c430ad30fac00c83d70505065e0cb85691885317644d8ae7101e2bac0a48b43095e00646274c51a94a27d22b4c89b15ce203c5758149168612bc00c8569189f2fcc13f4c2988be116410a821714b22b4c3bb865e97e712bc00c8f010f660a0a2b4c89b15ce203c5758bf3158a05245a18013094e079c18e8569083e1b9412494a5178702241734569895e00641e9828483cf226c573880f15d62fcc562814916862e640f389b903ea156c2b48361189a27d421085ef81de17a40dd4569862630a22adc013094e022404586e52949079e080800d002601720cbcc43189e31441f2865914b2079c3ce8459001a005c3b58aa90ab626e40cb80bf1f91156e22f845908b615f42b49209152a2adc5d08ada83cf29645cc8c5b15a61d8c22c8a0d043241fc2ad889b095a1164253857b158a15a42fe860b2102406c0f385ee8ab7116422e89b91786156c3b5853d156e02e40749422978726e422c800d002e2aa40cb8bc298b7117c22c8c5a8cb32e6422f84590a46084400c800d15a60f9452c82390ec63174562856d155215ec4dc8cc7117a244c2b08659156d317644d845f08b2116c414881515c22bac3ce9209063a1ccc3b58adb22fa290462e857d0ad22a545d08ab698bb2aa452c8459001a005c4dc80df017e0bdc7db4c51803200346288bb1237e08ea628cc431732117c22c8c5518a2316e3b4865e98ab12bc00c8c53879e0a0a628cc4f15a6289c5cc84af08b2006452c87632256086c45d9085127a1a84570827f04ce2b6c323c62b0c8d313e6218b99095e00643b387dd0f5a0fac1414c4988b243ba621c1491732226c4e48c43189227646278821102a276c4ee87670f561f72627cc4f138a31244ec89d10af6005c006856d01b61e1419b876d24f222a41ce4c4f93a231244ec8c43029227245cc8459001a117400b833f070a313c4cd80d918a2276c3b3853d0fba50444e687ad13ba1d9490989c718ee22d2628c33f18922764621814913922e6444d845f08b211743db880913ba0fc4877919d0f761dac7e380bf1399313e624857b13b13126621814913922e6444d84ad08b200640068013094e005c1c8881b104e203c41289db13a227744eb9411105e44d43d590ef23e61dc43b9808f138604fc4de939501c227146248c4d839e020c79f4c4987fa128422c800d037e01dc96182f7010610a472e8f271eca3c5c46f858d117244ac7df4c438292272444d845f08ba310c62489d9101e20944ee89d70f0e312a624c1491392310c44d845f08ba1e1462489d11052275c625c0310f9931260a489c918861e1422f845908ba1884622cd450f99310e44d84ad0942172c4ed85cd103615b44ec4c4195be2b944018ae0969702fc5a54c3f895a1dac1774c3d903a274261dcd850f9930e644d800d002e036407081f90aea2e524c4c019001a1dbc4c44c378436259a61ac69f143d30ce250800d00ed30c65138c2f944a205c5114c2b825207047f54c298dca1c7a611cc23078e4b82611c4af003209fa610c0e70c5d304e25780191f1505265cc81490e4616be2578019182505262578019029235bc257814900323df444d85af172a25fc25680171702308409f81f11845309e2f491b2984711646114c21913616bc5c08b9512fe309c1e28c20984f0524612c4af00320a0a0a4c5af12fe226c2568459001a005c1ec83df078e0f840a18b951702052406c81f91847088c76c414992fe11640a48445044e4b32610c459183a307e02b862102913076006801701b215bc07045af92fe2e6444d84ad094211640068017237e1cac1d191a90ed630741ef83c70b9a050c07080570b5e1f144eb45af983a2e642d74c1d8e56) (ReplayFast.packedGroup 6 0x5245cc889b08be116422d8a8114ba1df4199835716862a0c8778bd10ea61ee43dd8819174629e463789e317ca108405b85e90d921b9453b87fb177a1ccc122865714f618ac4b090d921da25042a0893086af052454080571732226c6218bc50ee60d5a298c109028e003400b8bef0a61015e00b8109028e12b41ea81430292226c22c86e115022a144018a830e861d8c3e28c5300ad1f160a486e10ec6291c540889b150a200c54187d90212051c00680170b7a03844864763913605243708a81150a200c5f78a828e87317408446e1913605245a28be90dc2203c57280310ec61d0a3bdc2d903691d8e22f845908ba38443e6474397de314c59746e191362fa40a487d9168a04241ea8adf0062106c3bd8647828e116422e86e10ee2307429e441b8212051c22f8459001a117400b8bef0b7a1f3452b80e1154e03046c343d58212051c0a48b991136003400b841b168a1f641ea8be90f5a0f44a5380e1165e2a9c52b8adf01821f143b143d59136052420d87d9168a04240a38b9908b2003400b8a8114fe2a144018a830f5a0f44a538a4701c229d43ac890d018247cc1ea864714f61d0c50b47d998be4aa220dc1491136117c22e919d2366106c3ec8bf115022f7454147d98212051c25684a108b2003400b83d10ee203842e383d500fa015cab8854e8837117422f919d0f6604240a38b9909421164006801718d6106c1e894a70fb20f54070807d00ad106e25780190f66106c3fc8b2702922e6444d8723168531be52e8147095a128422c81290766400446a85cd112605840e08c6d8ade269a635c4ad002e050c613813e97d32fa440d880f15d531760a38c32983f116460f43578212051c006801706ae14c6070853118a531563c387ab006249e2629c109028e003400b80e10ee205245cc889b0fba30743d58c5f18aa29e21abc1090292116422e8b2f148e0e2c3ac890d281e25bc45b8b1506ae29d2486c89b173205240848c43121a2a144068a790b7a29d406087c4988711640188e1314fe2ebe3828230921b1e1c4864b2f9136117c22c845d104e203c4128b2f0ee214f42de8c5f15821e1c3d580310a5d2cbe5978bae987704240a384ad002e2e5c0a1957123652ebe08481470942116400686590212051c5d2c4ad002e50ba5cbc459028e12840068658965f042425684a1028e171c22f845908ba005c3ec87c512ce1e1c89a919d0f9a04fc0188d9913e204a453549679556030452d47c588be116422e8d8718751dee257801907ce0a0a370c147001a005c07086e08ec72a9c5cc8109028e116400c800d002e1f748f9877315a2295c07080c10dc20f5411d8a250e87086c7d746e188b2051c25684a1001a005c0a1865980ee015a1b0c147095a128422c800d002e317c56187870f5631a401892790ee21dcc2e380e1154e295c2d5819781823f1a0c1c96714b104260c18197021208443e281491732226c257845f08b2196432b87330ede2d0c3a18a5715ce2fa41c286e117a23c0445d8ba306c2228c3b18b2f17751d8e12282f104b91d0e5cc84591136065c0a4865908be195c3b78b430f8a1ccc3a881090422206c4078c5d15d608ac7808bbb06c20c1464146598306042400c800d0476310c1f58109001a060c00c8239032e08ec0a48b9911362cd45a1463d88be1164ac2452388be116429145c198a620a44098ac6832f065c62181091732117c22c8019001a148c78141978212060c0f382a917321c8cace87c51136310c5cb81090306079c32c8821103e08440cb85a714aa2b0456787630dc216fc2b088bd154a2acc48985050a39079e00c800d175e08ea084c1090307310c25780190e8504263e28197188605245cc889b08be116422e81090c7218f42e08b4317e243bc2df877b03ce2b9c52b8be90d4a4674512855b08b205f40c18c65174a086480d8eaf01223d22632c4af003231920f3c63d021218e42e08c43032e226c3e28bf10b7e1dec0a48b43095e117c00c845d1036203c575919d07de079c2ad8c65863a312414245c18c7a1f140cb8c43113617046328b3998d22ce45604c699052209c56f4c6591361f1431e8c43032e170462f878708be11746254c6188360a1262fcc5f158e203c5614c5f904e2054574463d972e18f2629cae5102a2b025cbc785032e310c22f845908ba05f4622490d88be11743e6463d821218e431e8a590a761d8c3e28385032e169c621890d0b7e2aa42b08ab70a0a147448a8865172e484c4dc490d895a12842e2876b0f3918f608487c5032e310c44d88210c7a314c4868a4e98a7096c6274bdb84b62c22486c45904321b840be88bb2036228c21382608c7b04243ad87c5113620840cb85a718862e6422c90ef0f722f6c4fd8a05066216fc2b08a0114061e0c282851d121a245443388650c7a1b825edc4ad09421e743b585c50aee24962bd8a9882131f140cb8c431732226c084845f08b217044928deb1576209c568492588be11743c28c5b157620a46258ace82131f140cb8c43113624945698a51103620843af8ad1157616fc2b0857b021124965cc84590cb51f165cc845917b6196c0cb8c430292226c22f845d14f61f1401889251506170453c8c5313fa4b3c540880d150a1e1c3e64c53829229ec4928a83173211643e290ef00622f6c0cb8c4308be11741f58c530f9a04b46ea4c55901a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56743b48a090af646741c6824105e226d453581cb066613bc8d146599136207c02b846307ab15dc548408f8212065c02b8019001a004c00b8577011e27044e58523272a118c2b689cc811f04240cb857707aa023a291c6b70a45023e009800d0c2e018400984a7011e015cace856d0c8e313451c84631465191e4f6846313cd185e00984a7011e28c462689e487ab04240cb8577002600340fa805e86af220c08541979136206c21189d916862fa40cb8a6d0f663c041ab83d314490d5e25780191655065e0cb889b0846206c2578019075a1e941ab8bd907aa0e1452b854f87ca0a0a1eac89b0c2e2fc4199842317d20f544f983ff1686004c253854f083e54942f28ab501d6191c512831307622344461823f1785191e44d8be908462d0c1438bf28a9f2fc40fa89f30846004c253854e8c2f2fc40fa89f317d2108c5a18013094e1b942a7cbbd011e31321abc7a50666108c44d881b17e22fa41ea819713e60ffc5a1838f0396039c1ab88c307ef065436f86e5174609145de4195847e226c5a1845f08b619dc5d1824504862ef45dd841f2a4a0c5c2e882e700fe065444a83b087ab226c5a1845f08b61e043c18ba3156a1b7c33b85e506ea1ff21abc89b1036065c4f983ff11a2465a0cbc89b17d22fc42118b431036116c21081eb17ce309c2f480b727fe1b945368ab5174633bc5de8c63066609140cb89b7071e03a446188d12a4e049c0ebc55b0369065e44d842316862fc45f485e9084203bc2ad81ba821304240a3800d002e065c0eb91bf2a71075e0cb80b91136206c211845f08ba2d0c5f88be917a22e8c3c085370ade155c8ce89b7156a29b41c781d701d20ccc1fd810710fe23348d888d3048a27cc5de86e517cd0d0e21081ef249d0726210955a832f051c44d881b084612b4250800d002e173407080db237e2d0c5f88be9154e31ac5e885b11746051c250800d08b615e42b1811b173e2ad423b8077039104260a3889b103612b4250819702120d0c2e68aa70b623f6a1a1c14711362fc45f48c6b1036108c02b845b06860d5c310856f0ad635344db8b9f03ae12347d0434387aa155c52b856f156a26dc0eb80e906850fce2318aba87372b3c2318aa482130e6c0cb91bf028e0fdc08480571136003422d854f0aee0fcc7ed8e7f0f764f5433a454f828e0fdc0848531a5b63f6a1cdc197028e0fdc084839b1fb50fce44d882115162924543857b070a54bc2b089a9117a2a240eb886304f10e6e0a392db0b62054c5558c6b1f2d065e0cb91bf028e226c40d842300ae2fc45f48c6b029e0d5c1ea8aa70a3202f45ec839b0eee2b442318579173d0e6e1cd8be9028e108c250845f08ba46741a983f329f608a41548bbb060a3b1a1eac45908ba0d863bc853c86af051c44d8bf1084612b42508459001a116c2e686210ade15ac4db8b9f03ae01dc74e4197828e226c4108197021205742bd81b9949e030454f41979036108c5f88a57017603045ec856f154d05765b08a4b017626aa0a4caa501822952084c56d187d015e44d845917320524084814700ae065c1ab81b906c20fdc1b790ef02ba2bac3dd8fc70ada259a0aecb9900ae226c1b083d50a461164084814703720fdc1ab84ad002e20242008a5915a60e1429889b903ae02ec7ce954d117a22dc44988dd172e10a4093813f03323e440ae453180ae226c0cb8361029215ec1b743d58212051c02b836103720fdc1ab81491732226c22c8a83148e43bc3dd8fc7017603044d3857514e90dbe5fa8a851506201c53c4361832e015c3c281491732226c22f845d06c20dbc1ea87cc88371704542881114fd0f5601885c118850dbe1b080570f0a117c22c845d188a18841b0c0570ece06e40848147173212bc2508459001a129c3ee927f0cb106e61ab80570212051c00680170371065e02b91bf00ae04240a3800d002e065c0dcd53901c1065e0a481b906c2291c54180570212051c22f845908ba0fdc1f8919d0ed629d42d881968373015c08481471732226c25684a108b200343b387ab178a1f7419b836f0062384c3d781b90c2a08c46c285c70e0a15d420d436180ae04240a38b99095a128422c800d002e0d5c1b085750b9a03841ea8109028e00341ab801700ae0d842ba80e1094212b42e6845914b22aa40608fc70b562b146358b9686c30d84084814700ae0d5c006801701b20fdc5cc845907ab0f54877441b94aa02ec4da43f7895a12842e5856d0b990f5644d87bb02120d5c0a381491732116461d83f70a9e40e4157842723350d86084814706ae003400b80d90292128422c89b914b2075c05d8f9d07e246ccab88617172d0d5e8df80568447088c57088291589088e40f88211581015e084814702922e6444d84ad08b2005c1ea814300ae0d5c1118a6d06660fec1b08b4317e22b9c8778bd10e861eec5d18781183e02e42ad81d902be04a44f98421294a17a4a4981bd0dca2f640728bbd071e091417b918086c30d5c08483d5044629b402b8017028e12b40a1889b08b20d8489a89f3025236645e2841b0ee6191a111c35700ae088c2988b2f066e0d263b98bc484470d5c44d881b06ae04241ea8a6f113605245a18bf10e8600c402b8787002e051c256814308b200348018ed90252088c0a783f307e227d40f78fc90842156c1a48c6525dd0d5e02b80170212051c25683d50286) (ReplayFast.packedGroup 6 0x30340cb853b0afd065e52c810915ce226c3ef81b1188211645068197060e084410a865b0d6e289a183ca5907161d643c9896f116e0694a6483072b7115fe0478a83113604243ef81b1188200c460684af095a11741cf832104e608442bf872308a60de42078bd68aff06fc0f881f913ea30844dc453b895e129c29d832104921bcc390453b86ea0da400c800d0026096418c93b100b90f560848ae714b21d6444d87df0362310422f845b2412099c5068a4104820bcc8e94307811e2a0c06083df13b506c6405880515cd04263ef889b03620424183856d07aa0dbc2bf8a5900ae116c2b085770af62adc54a89b908c60e2456991c10a762b6a1b7c33706dd15fe44d880502120c1c2b683d500ae116c52a85610aee15ec5598a91136a0e6c1c491c10a762b5a1eacaa9100a2a92183c307100a201c560430795c2204456241098fbe226c25684a1001a129c00b8307021215f42bb85711372159456291bf1552171455b85ed14b2037c2ea80e9017e0e244af8fd9123e182c6b1410989de0c1c0848a94860f13bc01881b10fbe226c403830715760dbc2bd84ef14a215dc2b68aa113620e245468561155e0f545e5853b88ee14e2183c89b100e13bc0d884af095a128422c800d002e0c1c2be85770ae226bc8df8a9f0b8a293c06f80bf1fb64b6c3dd92a513a20f7c36243079136201c0d8800d00260c1c4928a9f0aea1dac291c57f00c50f560068013247d0c1e3d0889b100e1dfc02b8463060e2a2a1b7c785095e12b43b68359a4f20f143da430780ae118c288875b09de00c43c28459001a005c2bd91bf0ac226a452480df15120cc405f8505060e24543978af50c7e18ec9528b0503490c1e43285f083631f7c047805711362a0c1b788050ada29fc53a818389de15dc53d846314e5023e02b889b0846023c3ef880906de2fa45ae85770ada13bc54a8aa908c62b4a047c08f15d6226c0d8842315ce0e440c18ad30eaa0c1c0f0893f12da1e4a183c08f15d6226c0d88bf108462b9c1c8818315a60c1c5cf855f156e1d543be94a5275e27d453783ff066603ac460889b1686117c22d823f044619dc5dd8ba3048a1c8418b8bbc860f2b9c02b889b08c62aa4ad0896d12f224fc8ca81e1294a27d49d78a6f060e155c55b43078efa03ac465823d9136117c22d823f0cee2e8c1228477177a151c2e8952483c32d0c36486e50dbe2ef45d1824512c1060e44d84230362023c5758bf115ce0e440f081831611088e5a1824304822e8c1338bbc8307226c5a1845f08b648245d18183048a2ef43728bf3062e1adc38d418395ce226c5cf845f08b648245d18223047a060c554423d8eae1e4c4b6893f232a158c55b84770cd225943648c5084472b9c3be89b903062aa429089790b0a116c2f280b7236627d45a68a6e8307117c22c87750cba0844116818283c3023c0d88ae70722226c5f885790abe15ac4dc8ab7155203a43ab81dd16d506c60478aeb1136117c22e845b036256743b491c109de28348ce8adb04462b841c68307048629bc3c085610af60ccc1fd8ab7137203a49bf41b1811e015c44d8ad30362078411141b1811e2b4c02b81b1158a07862bb8a9508c615b455441b1811e2bac5e88adb0f0246fc52c8331070a042454a85711552065c3ce85650afa1ccc55b89b922fa03a40f08a4106b20ff412291ac832f29645698019001a283411c9240821346fc5698057003200342318aa90ed61e7411c853a811f226c4108109032e023c0d88bf504463c04399879d0a4506c60478109032e015c2b681b107aa15dc13386590ac2107c3728f01294a1ff4399879f0f6617442bd879d047a191c1ff874314022a8c4d58a9d0dc229823a1c463140e2b244d88aaf14ce1b861c6824301d211dc1998b6e847b27fc5438a8d13522a2452f8a8f071a090c3ae80e90f06141419983fb04790f560d8889b103e015c0e5c39b07a906c644d881f08be117422d959d0ed247042bd84ef16ba2a9450489b515ae15848ce875d071a1e041218ab314d603a419983fb236222d490991bf14a9023e08481971136015c04781cb0ada1d0c0d88b5d0aee0bc627786588363226c40f8057095e129c22d8561184e52940e4879f0af615dc0d891c109de1bb20d8c6c905e22a444ff8a87151a2a2452f86df0eba141419981b1151d0bc61cd86df0dc2118c51c8a07159226c455782f114cd1b865198a01154626ac54e8a6105e30bc43c080e90dc11d0e02b959d0aee19640e487330f39196654d8ad508c62aaa0e5c89b1042015c22f845b17ea28dc05b83fd155a1e0c0e5959d237e1e749048abb149e1dac55e8331070a2a7c1228463151615f44d780e927f1072e44d85230445023e0848197113620840478223146e27a40e585238cb22aec277c52309dd1b861998b3a8cb318e45028019001a46fc11c9241149d072e1fe889b1042015c22f845b2b3a46fc3ce92091576293c3b58abd06620e1454f8781048a118c545857d0dc226ba047c109032e015c22f845b039615dc047828709de4f5c2b68659237e48242bd87430d4a19d451889e5151e29244d48781048a0e1410d80e710591d0e5508a3913da2b2452889b107fa1e041228331070a1b86a0380e7228d19660848c4f032d13beace8bb88397065c44d881f08be11745ae8a3d13e215b42b083fd154a2acc3c18659159e)) (q (ReplayFast.packedGroup 6 0x12b4250801902920a0c1e485cb037108d650e881d144506e62578019180e12bc25086c3160e226c03e815f014e005c1fa81e7187246cc62d8c3f2ae206e440e8a2313ae2b3c96d86a52025052605384ad09420f7c1ec85cb187230fc1d1889b0e561ce43b481b9103a275c0a4853083732b044e881b915764b6c34f8fdc832b12b425381a12aa5057e572881d158d029e0af8445014d0586190805c814f057c44d80a710321df403e808f08be11640098b43150a29e40b089a7072a097452e8333032a2f940f584210bd2072436486e50dbe1c4c16c8c6b037a1ccc5de8ba30cae0394201824514f623144a28960832b023c053889b103229e40b089a704ba29743d28333072a01f4542815f05d21df40df89e301ce10141618195080a039c19983950efa0d8c431823485872d0c36486e50dbe2ef45d180830d5d097603e808f04ba2a120b0c89b014e20640478a7900fa2a140af81bf095e00640f781f5028a2c9c9d7415f9136029c40c807d011e057c5428a7902c2097630d91b282171df41ca810b10fe465439691b082c3226c0538819011e057c53c807d150a2d0c3be81bf08b62974199816117ca02dc0f786e50dbe29dc4d38bbd174603a41ca8403048a4bcc1b14161811e057c52e889b014e206453c81bf13c605140fa8161134d08d61ca810a82c3039c1ca87a50efa058443f810a82c3039c202833300fa023c542889b168646c40ca86e50dbe2ef45a88ba2828b005c2568145011e278c52e87a51136206453c89c9076604a446888d5112605842d88a7518da1014199807d011e2a1444d8b4301ce0fdca4e415f9136029c40c84af0032057c11a825d13a20f7c141425d8efa01f444d845903e207dc0fc89bd13ba2e044e3899b080a1c840c98333072a039c36486df138627540418245169a22b44a382ed05e625844e089bf13a61adc115865a846b01f444d823503ee27740cb8b80846b0f244e8415f9136029c03e815f046a30340cb8b94846b07cc13b81f9078a07c40f9889b102e06fc12e823513ed09760fc8147001a005c1e280d9044e128403b889b032630bc52a89b500e202ec969423593760e5407389bb046a296a0f9c4af00320f1c13f415f894200340a380771136029c40c881700fa057c5328a6b14e207c40fc822713c226941ca8193145a020c39086df14d207cc50a83d9148a0cc405d8b51116a2da20f9c07105da396a0c9c415044e07e400680130dca0b9c124805c82bf005c0a384ad0286226c2578019184a0a141ec815f181a2e543728c0f0e3d057e0a3889b014e205c0df807d08b2003422e801703e207e406c815f03e604a4469819311a223544da89a31172224c780838b2a5e0584399815d0b4e14f20f9c1f113e21b9430d8da683271e9422c845d0252234c07388d50326224c2e881611b4e255c2d385b10dca1ccc29e8aa482bf296c4fb89bb017610143e441098252020c72a814f1e1d029e04784af00322a04604808f1502295c053810902be26dc5b480bb182627620d8c7750d89057e44d8b951586023c540807d15d206fc25684a1001a005c0f681f313e604fc4ec85cb00ee16b40cb8a6d080a04a45b680b902bd065e2578019032d042644d808f150201f45748a57014e2e542578019116a233408489b703da07cc4f989d911a629b40cbc7b3078e3c0413f410980fa2ba422d810901ce03a44f980b71569042645e886314ae0e240df810a80fb023c44d87df021230340d88c41032e200c54082c314ae01f4053c1bf03e207e40fb89f3136e2ffc4ec407d9136200c52b825d0f4201f4053425d8ebe0ba418f83190642289451f8a0b04820e1c10a83411176228c12e407d881e295c3af84a10032003400b8453078e0f241cf83a1144a01f44ec8a0b046626dc06c853b042a02ec4328fad1f3239cc4c58159051a1f0a053c89b1006295c3d0877f095e12b400c801714da101c2d78c2507be27640a180a714160e7c0c88284814f165c3af8331070e17dc51f8241014e114c20989f3076604a44688feb1172230c0e08b1501d626dc553855d1569029e1988367074226dc05d952f116a029c2bf91b08bef0e1c198841104ce064456c83a1048626dc05d952f116a23348d883b30aff03a44f98ab50bce06da29dc383073e0d0410a8a0a85870424047889b032e200c54087df0362310460684af00320e5c1618191078a0a12161c89b100612b400b81bf03e207e40fb89f3027e26dc4ec80e705860f1453642c38f420ecc094819311aa176c4498ab502c216c42ab8aa6832f226c08487df181a023c5418ae7032e14ec55482c30af226e41ca857f037e07c40fb89f513b6039c05e8107078a21fc53788cd0f520eca2bfc08f1506065c1ed857f113604243ef81b11882023c5418197072e064460682c30a7612b42508013094e005c2e686270abe17dc20983c501164bea2bfc89b02121f7c0d88c41011e2a0c0cb8397181a0b0c2bc8031001a0ddc1bf859706424bba161c53b1552023c5418197113604243ef805708be116400980171782118c569877707b615fc029837f0cba0f14161457f801a004c00b80db2a22018a29dc7df1136042429d8c0c81a712bc2568379081e034a0cbc10911361f7c6068197155214ee2b583d5801a004c2b7805e860f228c6fd419787aa29640478a83113604243ef81b11882) (q (ReplayFast.packedGroup 6 0xe6c40e83f3153d040e2be85711136035c08191bf149e207452a4103867e029c04683a3113601f406b815f0d8e1e1417482310fae12b4250800d002e171406f8103153e26bc05f8fdb25b61eec4e883df046a079c62d8fb504362aea081c75f103a2a944da85a90be202fc45e89130aca2bd455940d7811a029c03e889b095a128400684a7002e035c081833f028a2b1c08a857d0ae226ec2b285c51556037c05f85ed0b523e8c3028fd8828b003400985eb00c200340098bb48207035c04683a3014e0644277807d00ae128400c800d0026129c0a28103244e0c7c9eb823700f2022c8df808128de2942081c07d020505162f58103a37e296a06bc08d014e0034009848b01ae040c2f58060820713bc0188785011a01f402b84af095a196452d876b06b1035e245808d0746029c0c884ef00fa015c06b851108c6196451c92270bd60c7c5038103143d035e245808d0746029c0c884ef00fa015c06b85750cb228cc91385eb063e280450c8103870e0baa06bc08d014e01f406b833f091613bc1d180570032003422d876b0cb2489c2f5831f04722804096882a81af122c046800d0026148a046c07d011e015c44d8a8501ae291c046814514f2207453f84ef17a2057453d8a7d134e0e24081846314ea1dac3ce89fd04862d4a081c08f011a226c0a28a79103a29fc0ae89a701ae12b42508a730ae217140ef8102828b023404780d7148e2bbc047813f0ac229dc2b68a7500ae118c53d959d17fa27f42bd83870a72269a09fc56d14ea060c02b408d811e035c523875f066201f4542889b08ba116c5a18a8110320e2c53c813f011a29dc05b85550ac6278c2ab8377134e29d43fe93ff24261b945d188b516a22ef2046c89b011e01f454280d7148e1d7c5a18a810716206453c813f236629743d28149028a2f941a186e5024e2ef4201808d244905160a4808f1502226c053807d150a035c523875f16860e2c40c8a79027e05145cf89e30ade29d45e88ba308ee259448b87928293226c04780a700fa2a1406b8a470ebe2a041c5881914f204fc8d98145029229d40dc86268387063c7f541b98b7e0fc20a4c53f0a2216120a2c55f0c4e29dc2d385790ad6269c53a80bf24262bd448988bc827f023c44d8a81103229e406b8a470ebe01f454285d10bca17a453b89e301d604fc4d38145173e06e44af81488373023c540838b123222dc90981498ad629d20a2c08f15020cc41c5814514ba052448e8977281d05260478a8101d61df444d8b4300fa2a142a3847714fa36ac36f823c828b03ac0478a810efa226c5a1807d150a117c22e87b3233a4ebc78086c90dbe2ef45d18409048a23141b18945123a25844af8a7b0eea29d209fc08f00fa2a1444d8a81103229e42f28a770bd2278c07585d101ae291c1c5856f23be29d206bc07d011e2a143c3889b08be117419b91bf1502206453c80d7139204fc93c919d0f3e29740a48a77037217442f489e3028a0ecc07581c111a2269c48d856f12be29d20dcc08f00fa2a1405391bf1502226c40c8a7901ae31ac5a181b903ae278a0dcc45d08be01f40478a85027e46748df8a811136206453c80d71392061c0e181448293117422f807d011e2a1409f919d237e2a0444d881914f2035c4e4845b016e158c4f181450382269a09fc08f014e46fc54087531136206453c80d7139201f45428057095a128439987790eee072453a85cd14f6278c2d88463173e157c3138a770ba215e40759387017a269a06bc08f1502226c03e8a8501ae29d409f8b9f0abe29dc0a487330eee072453d89e301d615e44d383950a42477c4b685d1127e07843fb4149973e117422f919d14ba0ccc3c3833724f21e7c2af8a7716862a043be8bd1174615e44d38395029229ec31585210e3225ba0a4c39508b256cc108822d1776088c5a48262827f023c06b813f14e9035e22c845d01ae16fc1b0413f811e01f45428057095e117c00c845d08c629ec3bb919d0a9d029e047889b095a12840df80a7027e052453c881d14fe05740dc85cb237e040a0dcc0a7237e023c053813f1136052453c881d14fe05740df817d020505762778a7b00ae15d453a84630afa29ca081ca471136207453f800d002e269c0818a7501be16a405f8fda820713bc53d845908ba1dac29e879d0172040c4fe4149811e04fc053856114ee05242b68a7503ea269c3ae81bf237e291c1c4874b04f1052609f808f014e15b453a875d0ac229dc0df89c90b6215ec4e48a750a0a269c05e81c70a3d04fe05384ad0942003400b81490ada07dc0fc82270b9a036c222815d027e1d1c30d917482bb128400680770ada12b42e6807d06de2aac4ee8a5b0b620304179413f888a10dc0fb80170ada07e40f8822707461e14009856101fe0e0411f815d037246fc09f41b9802e15b400680db094201dc4d28a61138e02f42d8934882bb12bc00c83c728524eba09fc017001a036c256813f02ba277c4d189c5149604a405e8b6682bb0ccc00b800d01b6128403b82c302ba0bcc2d889ab13ce2a741c480e716d210140dc42f39d7239ea161c333139a26f44cd89cf080a0e2407385f103731e0c8a34149829206e422282a50e45097625684a102fa172a0dcc0a7088a2c1c27793d700fa12bc25684a100320a0c1e283c9032e079c2e589dd158e28a452d8ad50b5a086c7584149895e) (ReplayFast.packedGroup 6 0x1d2487081332225099e104825980320034956424188b2004c253845b057a1b3404590f101ea02047834209811a2b9c25784a108be11643b482090d32195c9cd8bb08413023457381118ed2117c22c865c811b2834104808d022229041208259088e0caa12cc80105d2117c22c87170cae196c3a8821116e10446046820908b2006400681110e2e0c4c31e82330cb504460468a0d07261e34174845f08b6044418888510dce2b6c12191dd16362832088d207011b082450683930f1a0ba422f845d0026116c44d808f00fa08c45418aeb0f0e023418c83110dce2e545d48a2715b6090c12c8111113a2294466897904ce56e43bb83db0e9e46744ed8c6b0f3e29bc1d989f503e217a43bd94a484cf12bc22f83af0ea21e4a12cc211185102360478a8300fa2bac20a8787041228341c9877d05d2117c22c8019002629040468241275e1fe453787330666100c133865d063e2f4410895b904b2332c07291450221099e520807d15d602349d78a6f08060ccc0478a83082a1ff4506824111360e4c3be878d172a52942f289f5156e03ac18388c4841328341748ad304122904120898684132834569878d05d2117c22d82091002550c4ba895d05b608fc1218adb0cee099c37386c915c2214438583110d42289a16dcad3141a0824400954312ea228c1c982e904c908265698a0d003200340478a830622289c11b820885b317e420d42c39072156a058c68901610a5640385f484c71c2414a423d8eae2bd211ac7651629089e1ca879284470ac4a8742138712484a06ac0d50461079e0238b6280970b6c02541e1892a4a7a0b8c81302e1065630d819483af008446341c9900e4e5a0e3c4f1166107061ca852083730a8433641b787461b1a028c4f100a1018e3db806283670c5c62441ad82a2084a098c06d0261064625f8f1e830712fca1d41718dea381a0b0c4c71f7d057e319907a828b13a42c7410f898a4a7207acd212229035e26095c881a7115c6f640a782363a0a046c063011e2a0c03e8aeb05d208c404687870fae018c167808f150601f4575805705d208c40468327014e0a6400982d917f2020477640a780c60b3c520801305b2029c0478a8300fa2bac02b82e904620234570889b0e0613fc040897f1cd24b8c0418ea703e227d2053c2cf00c6023c541807d15d60ba4118808d1136018c5628b7f095e129c37680cd0942116c8e086bd014e2b82066c45f08b64822053c0630a02116c8e08ad300ae006400691bf222608e424c408d882a1e1c00c801306320c8436f8259001a004c92b4063811a226c06b8063181a029c5ca80cd0742489c00c8191095e25a2066c08d014e226c06b8063172a03d4606406380c615e4066808d014e01f400c800d002e034c0a289bb02be043c5148161081e0f141e4845314b6277406c839f0176070450782332391058603e80a7011a034c0a289bb184a043e0c383df078e043c4ee8c2b14e1034e066808d014e003400980d30306018c066808d014e01f402b89bb13ee057c209845302e22c5c2f38ab901d201f404680a708a60e5c52d80d715d20e540b089dd03aa2d3a0b8c0b3035a05c43134183819a0234053807d00ae003400b814513ee104c0af859708a606cc0db80b302c20e5c9ea89dd01b21854123416180fa02340538453073e283c00c800d07b6296c1ef8a29046608540d2415f801a004c0b04145819a023405380f5801a004c069c5eb00b9033603180d7011a029c03e889b0026034c066881702be051452a83c507b629ac5c08c6b0af226d461589f1294a17a416c80f4828b0334031889b102e243c06680631136205c0a288b712de503a0a2c5f117d5033644d80d7019a2eb40a284af09422e4c250800d2756018c245805700260334253808b01ae2b7c44d80a708b2060c34f86a315a230c4154865a819b035c56f889b00fa034c031848b011a029c02b84a1001a004c25380cd06222ea461780790d46060c16c8b228307020497240cd81ae023444d807d01a610540538453072e295c3af845b08be1b9c56c808f073e2f4c12183a1136e0e0c56f8d01042a30c41ef89d901762da445d88a306120992031c0d7011a029c03e889b001a004c06680d3082a060c229839f0742018a0a2c0d7011a226c03e80d3082a029c229839714ae0e844db808f073e2f4c1c18adf05ea090417582651862227c1ef88b7028a27620c1c0d7019a060c56f8a93011a015c44d84af0942116c5ed8a0b063630bc36186a30ce9060e066800d0026018404680a7113601f406b80d3011e1d4c40b815f05d2060c257801907c625a20c1c45f08b62f7c8e9824104862eb43738ad682bf226c40b808d00fa035c0698415014e023c22983a1072e2f7c4da8a55239e503c618896f07be22dc5c0814581762da2069cae9102e2b92066c0d7011a029c03e805708be116c0188b09073e0c842f5920907c6114c5748add1486104c20780d30efa1d4c12289f714e2033432c877914b60e2c6d58144819b0c841cf80cd0ca21c8a0a4c3c7050905162b789ba820715dc32c40d781ae15dc0814115825a281c4fd821b13f1040e49280d7811a2dcc44d80d702062d94053808d074601f40af86c70f0a0ba411887d7095a128400c85c5022a316c154959d29b2079c3b484ad08be117400b919d07b6050c6198247187a275a08ac0571136)))) (q (q (ReplayFast.packedGroup 6 0x12b40d887df0bda09240e989b7156a077c2ea8e452476418a0e9c08d073e018c424884d00b6004c25381c91b4200c404580890f8224ec108858305ce12b40d887df0bda0924400875303a626b42ea8b1900c62004250800d131a54544d2827700f2431c88680a11df9074e031884d100200c425681df072a074c4b68977131a218c219810501ca0d7c05c838128121cc436482ef0e3a0f24a6242e780c6200456189af155a1d4c1ca879112de25dc45b88630b9e07544e883db0682293a0e4c45908b6016c031884d10920e7c0d887a11002117c9048031011a072455e8ac3135e1d4c1ca879112da24fc4c68311146e092420882e70d921c44a04835d081a25844f48abb0f8245dc2c141c988b6016c031884903621e84400845f241211740e48ad91366077c1ca81d312da25dc4c688630866173c072835f156223d43f541c980b6018c424839f03621e844008031011a0c1c19081c9062227cc51f82eb0f821b2418c8ab48643016c0318849136e077c1cf81b10f421f7c04689931106041405c832706421d443af835314ad0c9e4c98883020a02e404684af09420034108832714ae54441148ad100f2289436286a528ed0c9e4c98883132222dc6638389154e173c2ac8ab48643116c031899112560e7c400845f241212bc253893b0de60c7e38e86950f790c1e1cf831f03be0c1a18fc75300c6200418f8c2d13250c7e3d08063100207244ce831113420bac3e086c9135a0c662ea87e686231b54a0b43078f42018c400845d08b60e540e9896d12ee263443184330b9e03941af87eb2812174436486d50aaa28d4179c2492b1906c60318801011a117422d81b1060e2124426883b15d22b1c18882f300b626ec1ca81d312ee218c49b84330b9e039455c85590aaa2aac2e885a90c1d0c1e0d8808d060e0c460df9378860f06c40468307150a0c449bc80630062117c22e862510a61e141d3879715e624ea188c45908b6290c17b831124162a6a188ca4300c6200402d89bb071e0c445c18ae911be159444185cf15710c1e0318801106620e40d9830700b60c6454089a714f21d4c1ca879112ee218c2e7941914ee09044f1431980c620041888ac3147e26dc17b83fd071e10c446f88830b9e506455a824113e50c46031880107221d4c3c88979238e2e0c1a289a0860f0234179c00d0026017c09193788363018c018808d001a004c253808b01120bcc0d8830706221e1c309805e8623129c00980890116096c006845b179e2a6c8b9805f04de184c3e08ab923de11dc6da4307894e004c045803104b61164006845b037e0c1c5e78a9b22e64bf43c580c3157242545d04307894e004c044808b00621e1c41c8613063506c604682f3094e004c04582490112018c02d8307106620e437282410b061c7434a81b1298a09cc1c1831106360c6453b8ab511c6298a18dc31b03ba077c53c431b934e078c4d743198b9e269c4d288e3136d0c46031880110fe221c46689792a662a044308a6c836312bc250845f08ba467413b81b0860f016c0318801150a26ec0ee838f060e211c2af8ae915720bd63a982f4860f2a1425380130116016c4dd81dd049236840318031095a12844298ac70f0a0e9c2b893330b8a2aac17dc5a920b90bce25380130116022403188010062096c22d839f1092213441d87c1158e2f3c5748ab90ea60bcc54d805b13760e540ef82f581d25002179c4fd08ee43da175c2491c2d0b6e7a9848d1ead0906047845d08b603ec2aa86192bd10236120808d05930c74257801911ed023e047806315050aa6031807d15d50966031880113622a8453d8a510eba07741c782a8822312bc250845f08b204443b4822b04b10aa605f858084b31b0c32b4241895e128412c86bd0592090414c82a884830234164825904822b3c14c830f094e004c045845905b6483476c42db84da1262120c4a7095e116c22f808d24120b2418786ed04b20b6c5648a390532090216dc45b08be023490484a108b21a7c56d8a410d9a43c4120916909310b2612c84af09421af4006807905520ace1598a27186a288a159c3bf0d461a8456942a99e0a016422d910108b243bc68c911284b3023425784a108be1164253845b04b22004047806300fa2a0c575831b062a105436192090cae1bb439987f884b3226c04684af0942116415486c304b10aa60468459001a004c253822b06360c3c32d811110b2022c159862504cf35ac9968f75013e399a12cc26d0cb508de0068013176a018210bc1df16d5082622f84590ea21d6c3a9865f15a104b61c683fb05f5049634f9118811b023425684a1001a004c092805900c201742bc85732162281450085a92756085a092c125001a0acc22c801300b201842459345001a004c8e28d6a824b04940098459001a01848e2848b055e4d1a092c4590412084432d812d046e0034009805d0422047c09283530e620b2211bc08d240e018a104c4af0942006400681a50412096411b82330d8618f212cc2a90349085e22c82168413069404680630e2e082431e82a92b71085e10b8ed521ba02547b24217801a004c03091c50a4a122c040420984b20692046c267034a099c1048ad3011a2b9c3c28a0d095e12b4250845f08b2117425382170432289c52c83370eda46fc3a783e505620abc6ba927f079a276c3da8833106a2b8456285012652) (ReplayFast.packedGroup 6 0xbe456e86cf1ec2020c4f781f1206625fc0f7c0911d9d07a617c86cd219904260848019095e31820efc09701263a7a084cc23021106ee7628091205106ce17681491445065e250800d036642fc7bc80970126020c82b8ef1032e27c20d9c1b31ec2028c2248f3e83671284006809b0132020c04a903313e2065c76741b1894e004c045808d0942003417c8193157a1b3485f8f61012a02640418ecf206627a40cbc1e900ed064e17c84af095a128400c8501217e1b3413f83df0b9627542d690b68253117c22d88f08213042404684a700264f8a085cbe305ee0be453f410980fa042403184af08be006422e810b10b21e5c8ce8284821718940314109894e004c045807d011a2b845208109011e042c0c98a4115c20be425784a7019a1bb40948ada832714043128ac482172a0c1fe808f100201f457082f9011a116c62689f5032640a427f8501152a2b142af88350bd2016c55b8ae7037626e4074895b06f6042c56991b715b5064e0ee81e3137217bc5624109948201f457082f9094e004c045808d021220f456285011eae1124814897f01223b12084c39f148201f457082f9094e004c045808d095e128444d845302122b9c066959d0dda2b6c35e826302531b3485f41099136290457082f90f1a2e540fb81f1163a31ac4fa81f3010629bc0948f2480fb06c4177830703620bbc0fe8ab700fa077c573845f08b6482456d80e9072a04240478a83100207740858a410dca064c2e88240832703a40858a41083e07741ca84af08be116400c87ff26721ccc141948b15a61d545b5410b83ba0e543c0824505ee2e0c8c188df0e5225c40f74109820201f417781b1011a003400b883b0bd625fc085856b058607dc0f881930c36276c63580db13ea29048d9810914dd042e03e85eb037e105441d839f03620bbc0fe8ab703be2b9c07481010f0e117c22d920915b600c4009858304ba0bec2e8819527ba065c1c081b314de08fc520840302150bee41d839501d21e0422c845d12ae369c8d987330dca29bc29e8a410666100c05c8245235a4a5a0efc5770ae215f44198ac5155226e404791bf0e56077c52c8733017e255c2e8941c80fb06c40fe8ab705de00c422f845d15d601f440082fb1506100418c8ae70f0a15dc2b8857d0f2e2b1455489b90e9e1754074879f12be167c3f5431995062bac03e88010f1a0e44429856b0af22aa44dc953d01d207748eb42fb83622bac03e81fd156e0bbc4268849158a2b9c17d830780b626e217dc5d500fa20040ef83950483173c074887f110e46544bc85430e4e07ba0fec2ef0362159c2b2855f0ab226e45738ac51552077c17d8a5903fa303444d953d10a625dc4318105017a0f6c4ed41fd83620bbc2b389b90aca2b9c1ca85591552157c56281fd100220eca9e824112ee547c4fa41fd83620bbc2b2855f0ace26e42ac8aa9158a077c17d8a5908b6023c05b85eb07b607f217dcae70eae0e5405f8d8885df06c454a845f08b6482456d8031011a003400984a705f62b1427e805f02460c1c23b8ab70f160bba183c45b21ed0bee0d88a9508be116c9048adb006202340068013094e017c0918563156e11dc9bc8e1f29790bd605f869081f7117422d80fb0aa90b9e57485d5158507be1ca879083ab0e541c78a8083931d7c3a98a568363018c22f845b241200c404684af095a117425381b10fbe07240f7805b05ce07540df862510a6080c10283a70ae21e5c2b2874f0bda1ed420c813905f603941bd827304221e84031880105ea26b45568a77153a0e3c200862f149a44e411484310602286a17ac32105ea548c4c988831236257c4d5838f0b9d0bee00984a70e7606f4124808a85eb018c4008a7914ea16a414a89350c1d075622d81ef00b607240d8806308be482404682fb108e157c2b582f5060e075453b43078f42018c400840103ba26dc1c887530f2225b44b7898d12565024364831e83ab1e84031880104b62f3454089a714ea1d4ca9e869103aa25b44ba80b9017e27244c6893d148e0c441cc83e52a2228bc49d8a1714f6084431583a885eb018c400830705ea2a044d388d714e90bd620082f506324fdc4db42f580c6200455389ab07220bd218cc50508021dfc0318801071e03a42e7887f110e26348ca897928121514a9e831915b10c1e0318801135a2ad453b838f06890bee173845b03de016c0e481b10fbe018c22f92090062023425784ad09421174253885306360e9c2b887970aca17143a785ed0f6a0c1c1908aad05f62a72190c31b0f42018c40085d514f22af44d78401071e173c43f8863131a23841888431146e0c0413b8a1c863319946e191b0860f116400984a720a233d481d902d0142022c0598ea322e224ea173c1c903621f7c031808d06da0df43c2827310a61894250800d29ee030a0f7c1c903621f7c031845f08b64824046800d00260c1c3c2885300be116422d8dff1c3e38cc708848d01460b9c0f78dc6860f00c4046800d0026129c02f812305df52f49bc42e78fbe117400984a701122a5c4f2896b1512176c88690c701363e0a0e9c417298907260e4800d0026023402f80630062129c0e9897f05ce02240f680c30c250b9e046844926f1074e04681b10fbe117c22d9209094e12bc3798bd50e3907261cf80631092213402d8013094e0724018808b01121f0449d821105ce)) (q (ReplayFast.packedGroup 6 0x23c006801300ba018404684ad0942116481285732712047c554902b0a323e6a077cac500b628340478801001a004c02e8063107621245758ae701f6064c077805314b2517c4b6896f131a22dca8a952d14de08541e38a268327064c047806310762b1457580fb0026023425684a7011217cc4fa81d119e9064e224808f80b60034009805d00c6023404782a90742048c91340fb8ba217642ea89f501f62ada031c063011e016c006801300c2017411b819280c7302c03141b79586320c51b41b1a64a42a20cbc0b31ec106560598ec0825b1be4767410980424d82031c10900b6023425784ad0942116400c800d002e065435e8239034a018c86590a70c822b3c5698ad114a2205c096807716b606dc581942f029d04b60ca805b011a11640848063214e00640068239034a12bc25086bd219619045038ad115a62b3c88f8979238e04540cb8a7b025a0f4c533419780b6065400c800d047206941ef811480c7016c0ca8019001a08e40d2811502220f7c02d800d0362018c0cb8111032a006411c81a5022a1284256801700ee2d6c1e381431aea1d220d8c05b141a0c245704195832a075c02d811107be06c20ebc05b001a004c0ca805d00c2065c25684a100ee42c408f8d91137e0c244eb4197801a2f220cac05b011a12840068013032e01dc0ca41b7811a3b2a0cbc05b036202341188639028e0f7c047819703ae2c2c765828700b6023422c81b683af016c0d88147050e18e404684a108b2196ca7c8ecb036f429c006801309860084039886b11d62eac0eb41b1895e1284361834e832b471475a41938af22162092c4af001a004c253801708b6095459e86e882230444504830514fd0446184830b13f9042611b805b82120a7402d407d84ee29aa02dc109032a064c02d807d056604441088063100204943518a5523962b7a092ca1323962892084c125021209240469370824b0424124808d0d2e0492094c0931a6d049602d806300fa21640c98695041206544008459001a004c09483a500be196c2af856b024904a60848249011a09ca092c1250d3e04a20cac1930212092403e808d073206541148272832b12bc22f82b3045a1ddc1d7419380fa12bc2508c0109420034b0881b1032a0e640848ed100fa016c03183a710b2023422c8013094e51dc04480b303d6064a0cac10904920234250800d036e0424124808d054606520dbc079032906c60848249011a0e7c0d8897f032906c603e84af094230020cac459032a51da0cbc7850f0e21420cac0b31c2a38d422c8013094e0224059923b032742a436b90e2825329ec1858258824b2b7c55989b514aa0bd4552405b80fa2b840848197011a04940ca830b1506064c0d8805b12fe346c06a405b95ce016c4dc839508be10441cf84a7095e5164124845d070204a407287ed107a1d3c5628751042d06c61cf84a7095e516441b81b7178e226c1b2936912fe06c20c9c10900fa2b840ca830b1506104425384af024a5164124808d152a13fc0c941b18e0a51da0c9c00d0026129c02f897f0362521c69b8089013a064a0d8c00d002611020cbc10900fa2b840ca8303144e049436482a915d6200413b86f114dd0656092807d02120924257845f094e116c0ca86730dd104a620f889b172a157c09441958212107c046823100fa129c257812528b22b841248197011e2c341cf838104e606544548956832f116411886c908be117440087ed0e9e1d443cb8ae70f1e429c85d89750a022574562870b0c4a1a549bd41298492004c00b808f161a0e7c0fc81f1233d049603e8ae10212023425784a108be116422d912f15b604943658aeb083e456409486bd032e02cc96590a8832f2b8404684590e021bec0a4c0b321c504a6046810900fa2b8412481290291064e0f68db882930234084845f08b644bc56d807d15c204943658aeb083e456422c800d214e42ec6a986fd0a024d3444d8ac50c4a3ad2092c08d219a049403e8ae102120924046812986060c2c5138a8304564dc2092c07d15c20424124808d095e128400686bd024a0c0c1858a27150609dc1cf958d14de0f7c03b812905522bac40086f08253129c009808908b21e1c09480b3259104a67268f0b247602748374125811a4332084c07d011a12bc25381090dde04945708a4115d60be436790cc824b12bc03e84a10292044435e84a702121bbc094808d024a042c0c98ae515ba290c0f78ad4832701f408484a7095e1bbc09481490222049408584a10d7a0aa4400808d0f42064c0cb8ad7159e091436a83110c56199c4c94197811a01f425384af02121bbc09481490222128435e81250216064c36790d1225a42fa0c9ca3d147628e436581e8824b12bc25086bd0552129c377808d1096064c0cb8a3d146e28ec51c86cb0a0204920cbc4a70026022c04681b115ae1b540cb4193894e12bc3778ae5158e064c521414982120aa403e814910a107be36681e98d3e43420d9c0992065052603e84a7095e04243778129011a05245708a4103d22b6a0a4c10900fa213c0468801094e12bc37781290026022c00c81b3147a290c51d86cb0c4a25fc0f78303029228420d9c4a7095e1bbc0948013011607cc56b8adf15ca09143d086d508160c447248993036607e40f889b5293a27c20d9c4a70026022c257801912fe06cc0f7cf6103de40ca0f9c12903d2) (q (ReplayFast.packedGroup 6 0x3845d78e34836f01dc3ed805281a30574031819300ee014c22f845d01a2109c11887cc81a303440ae8063032601dc029845f08ba1f3403b817d1b71034603180d1036e36e40e88204836f014c03b84ad0942171c3b8806302ba00340098bc501c21f649678bec82bb01dc02987d5113503460ec81e313a101de029800d0942034403c83eb00ed03660eb8a5481a3034406c805904b6003400991c504cd034606881f301b2018c0068013059227f40f18059238a4cb2068c1f301b2018c02984af003229e40f7831b03b227441eb83e901a22994527815d140a0c74141415d85d2014c12d81b7046e018c53c8ac302ba4edc49c41b7953e1d943b78767036e2aea0f7c06314f207cc06c805303de293c10487510ede1d9c55d81fd140a06de10c81b683fb0c7418b8a1d146e0ff40fe41b795860ba48e781b706262872104c06314f20e1401882e900a62f1456384010852237c45c82150412226c3ec92cf09de281455d82191715085635c86b5143a44ac55d41ef83e600c406c806300a61dcc5e282150e2e07ba10ac1f30062014c3b98bc500c629e406c820903df07bc44d420980622f14563840105d2117c22c8801107e195c561895b157507f61c282e908be116421488df117244ac1a08abb042256a20f9c0d905d2018c029845f08ba08c4070889b1e9e1f1a0ebca5b021b117c22d93910fd228ac36486cb225e294a070c06300a6038408681d680fb018c085830b00f907b611887c683d31d5c52541db88020fec53841d7967229e4540882314fd038616c85c114f1036606c80e100a50726180830b1445049636486cb225e29f2070c4af0ad1036602980d90f9e049403180e1063608146dc8053178a036422f845d039227743e384ad094e1e2c92c8dc10baa273a0e4c0d900c6038418d82051b72014c09c8dbf165a2e947f5413988be11743e3412581b2018c070831b0271036603180e1063608146dc8053095a117c22e80171136064c06c8a7913a204940ae8bc50e9e17043d692cf028628147f583052461049602987710ece1dcc0eb40d99136018c07082050636014c006801703b6036406d81250ece1dcc0f487d8824b205403181931b72014c5e281c913ba2aac4b38124839312bc250845f08ba129c19b8bc50e9e49fc12389dc81b3076c44d80e100a61164006845d002e1dc429e81c9237e03620edc89b00c60384102831b00a61164006845d002e076c0f6853d01b20cdc5e281efa37e1f620f6c9a71392003400b80db14ea16ac05e8fa283b7018c4e48053001a005c3b8877326da2bb453a81258b563e8a070c06300a6003400b81250ee21f3c3b3877311361f6407081d703d2272453a8a4703b616ac06081231f4507a6006801701c231a4413882f154e276452b8a3f0b56030417b8fbc83af018c3ec805314f2274454f8ac3149e07641c88825046a2b0445b882f11ba28dc17b91e8824b018c0928a7913a2076409c889b00ae05742ba857d153e2a2c2318abb2b3a08da0aec06314f2014c3ec8ac3178a20940188ac08273018c53c805308be116422e88010fa603543e38bc50f0a2b1c5618401072210b446f8971254e195c55d412580c6014c22f845d027227240ed812500c6014c44d815d0fb22a045e28823006229fa0aec89b00c6014c0ae82d903a22f1209cc06300a6078c09c889b00ae20540e485750afa07445e282f105b107460918db88393018c0298c6918aa1f620c9c7850f0e1f6209cc05308be1174092c7d301aa1f1c09180c2822b02cc769410d8ece2f12068c0d10ee2116422e85c30a7903ee12d8019001a08cc22f8459022a1dbc32f86b514aa085451140ef998e22ec4518260811f084422f845914ae086410a8ad1144a1dbc68b408d88be116c092866e80c70f2c029405ba922357469780951be5014e25684a1001a004c02d806300c20174047880101de15e42b993890afa048c08b856700a6280c5028a0b140216a40f781ed1409014e02d800d0026018402e857d0ae615e4077808f1002018c029885317a202345538a7515461d4c0eb408d80c6016c006801300ba01842bc857d011e014c4298bd1024615cc25684a1271203bc400808d0eba04e40f485a9021a29f407d91070146417209cc05300b60034009805d024601842be8573011e12b425093890af203bc0468ac3150216a4086c30503a1014e02d800d002601740308567022e15f42bc80ef011e2004031883b00a607240f9810d12fe064a086c4ad094e17b41c9879112da25bc466892b021a07f4526829514b5043625684a70bda2ab4563810d13d22cdc093940d08d6299409c89d083fb1efc58981fd14c60f244e741fda32a552414a89f714e2277409c8b3683e7016c006801300ba01842bc84ad094e159c0478063107617b408b8053024615f42b984a1271203bc400808d153e2a745538aab14961754a2f896d131a5454530897f07920bf496d89cc83df20ec0298a0f13f60a544b6945e83db27f40f1905c83d3018c02d800d0026017403085790afa023c4298bd110022af453c81d7860a03ea0e8c1e32055064e02d800d002601740308579095a129c2b385ed024615f42b9808f09424e24077808d15862ad42d482e705f903ee1c9824308d20992077c05b001a004c02e80610af2016c006801300ba048c56280ef1506078c02d8a0d060a) (ReplayFast.packedGroup 6 0x116c3d591fa817b2a64047c05d00ee15dc2af8579011e0e3c1c889b6811f0174046807d113601dc029808f017a1dbc05f8ad113622abc19881dd101e09e456a887f226a20bc4f68a3917a22d4456440bd80ba023403e889b00a6117c22c80bd101e4c3456840bf8ede1dcc52840bd811a00c40298bc5019a2b52047c76100ba014c04780bd018202fc4cd89b707d61e4c4cf896f116e44aa05ec08f0ec2014c0688a57136e02f41f489d881a30174046803100fa226c029880f0f2625dc43180d101b22ae41a48a4c81b301740ee85ce81a30234018805313460d244dd408f8ec20174046803100a6023c068879312ee218c0708bc50ee6293406c89a281c301f444d805d101e2ae44dd80d983ba4a5a068c05d011a00c40298a57156a26dc3b981dd01d22f140838ae910c6100447083e7144a0c04214408f80ba023403e8053067e034455a89b703ba03a4317821b011e289450586b9166903463b0879312de22dcaa6405d811a01f402b807700c6014c09f8a8100ba1d443b8876f0ee629d453d8a4708c60e2c539855f0af21e4c53b89a712de03a405f91e523be2d2c11e85d1037e169c313405d80c602340188053178a2a140668a7b01a2018c046807d00ee04fc54087550efa226c00680130ad629d42af857914ee269c02e850501d20754113825b23be25b45e687e30fc224fc315835b10cd034603180cd14f601f402b807700a6116422e801314e6118c53a85bd242a14f2066c08d00a6117c987408d80fa015c03b806301c2033453d808d0ada29d42318aee811b018c04680cd148e038453d80d100fa015c44d807700a62d1454087ab226a0e2c06c89e314ea118c539855f14ee03ac8ef85d123ce1bdc3fd40cd81c20344046807d00ae226c03b8053104a0c2c11880ef0f5644d45e280d90ea21d9c5538a5715a227cc2318331070a073c1ff8a930abe2ad43c180eb01f6033456c810d147e042c081821b144a07141f589d882170064006823b04ee12bc7f1410380a601f402b8231178a1d9c5688463094e004c03b91350112040c040810a821b091436691d882172b4402987ab00fa1284006841f061e1fe403c8a2526621a8475d410380a601dc89a807d04622f143b389f3094e004c0448f472032020c51f841f17c103ee068807d11362094029808d01c203bc1858231178a1d9c5688a571312490450540ef80fa226c409805700ee018c5a2856d02050386068807d113601dc0318053001a004c3b780e104622f145a2857b2b3a0172070c0530ede018c22f845902220c2c18180ef142d034603e889b00c6014c22f845914fe034456f880f15ca03843b78bc5046204440e480ef8456345a070c06314fe014c03b807d1136034456f880f15ca44d44f883ff039e1eac0468a55070a015c06c8aa507362a442af8ab301d6477ca0785d112f21fec8e3841f021610a206cc07d00ee014c25784a108b211743b885bd0a7a529c8fe8c1c81a301f402b80770ada072c02980770af626d403e856d154a1d9c3c2808d14aa018c22f845908ba56740888a09046203bc3a7821101f61aec949408d80fa226c0318053066e1dcc5e2808d14fe2b9440791bf15bd02360298773066e2f1403e889b00ee018c0068013182e2d1203ec07d01a202341c8880101b2100421588df12e2038203ec07d01a2014c03b884502b9036603e80d1011a0e4403b8053106221144008ae5061603640708979238e10c40ec83e913b90386092808c81b3014c03e80d100ee20c41e881da80fb0234068807700a620c4422880100fa2b9452d830b28be25e48e3893914e20f5c5c789dc80fb014c03b884501a203640e4807d0f5210040468801061629541d88b9111a10366068840101c2036404680d108020e444008b9a81b30344046839100ee014c41888451002291408680d90e4a1e444bc91c7086207641eb89c4821b0e444c9899712e2471c09c40e181a21004046807700a6211440087a901c2295408683911326265c4b891c7127204e621881dd13461e442b781e8811b0234068807700a620c4420884510022b7c574830b0d96100409c8a57032629b43d4951d1271064e068807700a6210409c8a57070a20c45748401011a211456f86cb0616129c25786630dd2200422f845d00260ce43d6819304ee022c51f8245036e1d3c3b78ad10e1a55144a391c7116210c404c82c6836f116422d878b1c0a38647108ab508ee0a640408d4a83271eb419c8a57070a100440084af0942117c22c845d144a10ac46f88db1172263489587e915a21c943b783410e9e084470282230cbd04e603b805310622104574808d108a2b7c36580d10616200409c83d114d904e620087a90fd2265c8e383e9171e2762046c07700a620c442088450272023456c413980ee014c41888450272023456b41398272064c3c4805308be11740f64193861603420aec3e7039104960688391024904e6068839100ee014c418880115ba0c2c20080e114a604e421c8430827307641f489d4824b20043ca40e187222e6a068c05300ee21144188063100229fc54288411502034409c83370672291c52e838b0eb203849fe899281c31ea4203845f08b64e443f48125145d0346031807700a620c4542884514fe12bc253878928b229f43658e4a80ef0574031807700a6117c22e8193189606dc068806314fe))))) (q (q (q (ReplayFast.packedGroup 6 0x6b60d680a11e4a3d641329210835b123425b93651ca6395401281ad020e11241124265896e12347f881070892181c867426381263aca130cfbb012e3e820ddc1df0375097604990b926e63fda12cce7901263eea12bc5191e3109562639558803b007c00e8fb0836f1a0c93182a5002206da0e1c18d038502c60b380b084a317f4779424da37e1612081c5a50205092e057801a81d316340744249915214ca123c6870a5d091685380b31eb9090e1a6817528ad090602c9345091a3d9a11fc535023e037209cc119256d00de1a6803704161a3c14e8fe30b92535ca6a83b5291e057495c88ab027203f407f423d81c615ac99e423b896e12e476a4239829a1634087408d811a2cf20b7c4cd02dd08de731928f1cb908d691a86370a6508ce02c8e6a823b04742b592c6845f1c4c167829b229a4ad41948635087611447f286eb09ea1ecc3fd422982464012113c6251e1108963038e6c84470a6c891421f8336086e174842f043d08661589092842f06643d1421583464e92104c4ab1cc907f66238f5e82231a3c08841f382f2175a0f7c609000907b60bc93d483d301647bf41e380b23c4a0eec68f059e43220edc4f50b3a1a3408141d982da3352096c7070259075eaaf828305c20b740ead39d24a507467918d531fd9072e157943283933da402c90a8838b135434482a70d810476b018381023a4fb20dbc2e304fd064e03693d8832312543f88d7f26c616742cd938282ff1254017817e815b244411740a5859e0a5c6ef955f002208341da847c800b001405280ac83030ef4141417f8a6a047c91a80651fce08b406f40f9892a047c7f39244801b003407c4169801a18a20aec00d0e1d03f600680fc827f00341254139801a1aa2092c00d1fd1044600693ee821b003491e410b801a0892081c00d0965006e006801a81b3054c7f540c7876a0b7c14040ad800a02b40508eb4815b001475240a580b24cb203ec00d0082082c1509191069621ea03ac015015a221200cd3cf1d32026c72b400580fa4b9c002807d0032020c80e4019800a01f41578c1b02da3fac84d9047206a24cc7cf851908aa4b148258641278e222447383ad0fca4ad4826400580fa4b9c052803f08ae01ac03e807500524b14157909b1266306c03c80d9028e05b42528feb0216020c00c903920363e742c6802301522174167904104fa224400292f9246d020e1578c1b04da031c1e79268803312341578c1b02da3fac0148079094a051c962909b01b224cc01f845700d604342c68103022202a408385b3004a4e7c9a0885d0bf2020c47382cf10e623cc7c680188223115c49982af183605b47f5848d213600a403c92c501b2051c086810301da3e646c08fa92aca4ad498582cf11ce0eb41da83c9002a0044106913f11e64b74191939d08f2061c0b48982821b1234252803f08ae13840358fa3204202a4012956511ce23ac439913f11e6216c4828963040e416c4b4930b057a41847c686f91b95042e81f905f1f4e1234083939f268217e42fd808311ce419443988f31f19040e2c684e100d61be433d81910d4e19047cc40a580fa0ba403a806f1e6e029443c88e125ce426c79a848d258a3d0401484db08ae0ba479d82af1266306c03c8f11028e05b425193411fd6239c03681030322041c3f285b31002111c34d85f91e863cf41aa8b47182901f60858b2900f9042e03a902701363cda03ec00d00ea00a4085809b204a1234086811109a606049dd806700f23e6c7f58147050e02a414f90192aca241c4739033227e1a3c4b1807c8223042c04d9025091a01ac01493671ba23e6c9a085b311ce40b443988f30546576c03c8feb020e4e7c2fc80831f19043604d8029269a40c2085d2611e6a4d3c7a0848d09b6115c01493670546576c60d80791fd605fc251806d02063c442d98191273e3cf433d81871afe3d0a083c48d2275040e79a8f111e8a123458740e18a3216d203ad3cb24ca2ca407086950166388c81a9041005201d4588903881f70034269932f09ee164c5aa927280eb115c03a95db1fd501d6014867b097601b42c688ff11220a8c03c8075093e05fc92d91af1f390386594934f01c103be15794a081d302a442e40e1816640fa06cc4b90976417a06bc24d236d03462d190fe819b1dd494a40bfa14a02cc7ad40bd817a02fc0508093206e02cc79c40bf817a40a44469024817b024404f809d1eae354c850408f9d3e3a6c74c809b1aa6395a046c00d04a2095c00d407da7de40b203bc04709e2124c2414063812a3d5202ec0951eb9015e224885880a705fc78e4019a2223e1404c9066802f05d41ce4013a78e45bc06b400d80ba0234018807d113601dc0318053002e00342bb856b0af22a9c4078aab226a20bc1618bc513ce28cc3b78773189a2a8452581fb07d630dc50c400d80ee00340099229002e0174046807d113601dc0298019154e203c5559135105e0b0c05f89e7146603442c2401987aa01da00bc51100ba01f402b889b00ee023c05e857b019a005c32c880f1526118c5684017811e014c03b80bd0af601740468031003200340098017226a20bc5e287510ee6036454989e51462185c524839107fe0bdc0fa81c52725036603b808d0586014c41791350a2201f402b80bd019a01742318647147203460918c4c819b014c3b780cc817f01f403b805308ba) (ReplayFast.packedGroup 6 0x565405881412a4a09ac09b81230bf21a2479081bd0102441c719848b023a494c7e9828302b60f5c5c6882516b1091e07281f9801644520efd0e101cb077c77e81df1a86002c40082e90462077c78387e30dfa06fc34a82b1088a0864aca81412a4a344462c8cbb02460e447908b010522260c45380e506ad077e04a8f83012a002c3008f890dfa1f8c0dec80105d208c400582b1088a0864a9280b1028233f46888c59197601c4091868917122c040f583d707d22efc1418c8d24a61d342b58ce4835b13b40c78d952a1202120afc58d02c1050615880b123da5652058cd5b03a602c40658141088610dc02d92b9005e053c0fc9004828302c406581d3005e05042fc814fa55e0b8a0a0c02f001604f40a081710ffa0dd41b3827325750506005822d062215b42bb8b3e827b091c17d90ba81971334158958a8163074c00581df00b609fc14981ad1b4e110c21b92b9037a07e40fb81f1056e02c415291250d7e032c0af916705e6555a065c14f08c902c600581d303be09fc14981ad1b4e06f40fb82b700b6110c21b92b9259a08ec117813d2b4a02c434480cb2422459c179894c827b07c40fb81f90bf20f641e3813d242222cc935413d801600940658141027a128c25880091fce1af4957848b0c722394ad6422f81420aa20dec00b04fe0c3c18982a50f3206f41288289045d06f630086071d2d06b60ef92cd0476002c0b887fd267210843fb837506ce3f7c39987b12b6609cc1a981410d7e0fc41438147253606f42458493058e018c140809503590a4e0e981df00160a9414940c199f6321c5bc8cd70b6203049a442938d7e1da432e91f70c6618c41b483671809077e00582b1088a1afcad987f702e21da418d41d383a6002c0ef802d298a0a848c8841722b20f4493a4137826e0a4c19c8827102a344219cc293026e32ec4068cb684ff091c13f42fb8dfe44520a0c167028109e65c2827916ad08ee4bd859104763b4a15bc3451709094e77880931ef1091e38486fd219908b63fe87f706ce1ccc8fb41d383a635840ef805a83a70adc35f864b03a654340be82472439074e00581d3045a0bcc8c8422d83a6110c21b92b91295074e15b81df0d7e194400581d30f3a08b413483ef275e05c49ba833883a70adc6b081df00161afc3288653067e0d9c0e991f706aa0ce40b8955102ce4b341299211261242ec17d90c286ab05d47a8433f805a0d54090833e86ab0adc01686bf0ca247dca81801123890ce612990ce83bf0adc2229200816b02d48a0833881c312fc070412583be4a1a03ec12500f90cc60048330860f207c18340cd8f1603320efc09b03bd0c560928bb685eb13cc17a41818d260602179c31505e5084e3b28212869f1be426f434b8016373a1a4c77d0e3105a60228168868f0e2429c427d80d609f21a2c78d128509de13b90f509d63daa0dec1f500c9003600681bc8687048c30d922b04050d060029044867f4ae48e243398a9a03fa19bcee51dc23b8c2c592168663143407e431b8e560c6a07ec0fd0aa90cae773808121b10c9e86783030643233c779431f89e2011c17b849300a255aa137c7cb07720fba090c26f068e110c09083aa861f33e41878cfa863756741964319a1ba17f486f4313862617f430390b88627430430090b6862333f467d88091959013e02793c307010c3e4018cfc86174abc0dd4309964a0c2467f882519610c2640f881d102e32ba183c805103a32ca181d0cf0136028473642f98a6e037217bc78b1bdd0bb61518eec84a7094c181830105da319a129c25317f60bdc60c425386160be45fb41bb8376006600c93cf0146094a128cee904a23baa11dc4bd04750b1e73f8efd1dee0b1c76c4293826e45fc67c880f195905c665e82931c0205c440b8cbe860b055c16f42fd806a4d3217dd0cf161e3fea17ac04d1af2157c24440f1813e0012044c0f1090a0222005d265001506ee0dd9287115d0b7e25f82de80174d3c005424b8056092a005c00b04cd0bc6304818922ad0bbe04c809f1cbd0b9e04c800480174d3c00542e38246125416c92bb200a011402182730aaa14aa117c0931e9506de0498f18801706dc0238493224e154c2788481001608bc13f42df8a0e249c070422f85d208c438982b1045e5652164cf710cf23c62151c0931ee90a067ba910d201a063c682422f8592260a005c695067a002c1518281036e13c402386830e260ac4aca9459045d0a8e04a800b8546002c0db422f8592260c2498553224d002e27886830e26516434a833d008e4abc249800b25ea449c138855305a64d520dbc1b7045e018a16bc491263248e4028914e80c7018c94090ac80c7018c72f809b1d85018e050806284ef13742708f6c836f49940db40f1808236841b580f104e64bba0dbc1b708ea4d3c13b82d70562453431a82b10e260b3c95a88ef1fc90b6601784950a4e2cfa13bd34f036e11d400282d9013209da16cc1b7258a099a16bc1bb04ed0b2616b843b06510b1e2fe858b03050b0e0b382b38246512a154c09b1ccd0a9eb0091c4830714640128182836f06dc15340a7a54257040538272854f11d411782a6823b05d4015811c8213130c08442a7a69e0a5613f8295054751b47334295812a0a060508f5c83030a940c0427f9dda3dd404990ba829f053c12c8b5e84f3203c5c44277915e4a1c112c0a30009)) (q (ReplayFast.packedGroup 6 0x32e03882b10092002c8b680cb013e025402c8f428197039475440098f0a15842bb86850a1e002459f40758e5646a432786be80e301f4024800b0562180403a87e3023a08f417484cd10020ac423784450fc6180408e8219065a074c06591ed2af201c4075821d267e350c10d407180e203ac13c40e5813208ca03ec6fd00eb012499f800b1e0e025402c8f8880934d3c03a8049007a01f48288eeb013a42e203ec075009201f4063c09f01463b2203ec03d00ea012475180a1205901d6962804900fa01d4775809100b23dca03ac04900fa01d404f807d807a01247519051012a016479e4075813201647324049963e012403a803d1002189c063800b01ca04a43f1860500fa04f6005813c82531814005910b217e4a242c5800b089a3f5c0ab81c505bd039630288012142439437f84270fc6091a063c03d1002189c03a86050092002c15880c7023a1f8c07292c51de103963f180e4823b20041238cfd0846479ca92830916fa0c92063d2c5007a200431380750c0a0124005811d0252052c7748f210e821acc3fe8e8d029a031a0a5c6051002002c0b18f210e821acc3fe90090296031a0b1c6051002002c0ac8f210d661ff4063c0c716f504a677680911ee904763f18ef101cb024402c8f78818f0f241eb83071a0501d601e90530093012405180c70fc600f403a80490e121804400800b01ca0b1431340e589aa200407240c7807a01d402480c7000a04160148d56818f002c045c09b1e8501d6024803d014602847524049963e0122039ce5d01323a6a024c0490c0200f4400800b0c4e01d40398059020a031c04541058c02200400590331d6a13543f180e599fa0aec23740c78fc601f667e82470ffa10840e78bb280e7180440080730fc6019a039c07300f901d601e804900161bf403a805901174d3c76740758dfa01d403ec1b31ec101d637e8073a58a4caa024cb1f0c0200f4400800b0c4e01243f186fd00cf33f46d391e7009b08b41844049807a002c02680590091013601e800b013e1aaa024c09f206500f658f803d042e012401e806721be44148058d59220a12fc00591111c5638a44008d5b1dd600840a9822321721bfc34482a5018e26543fe807522820134845828900e62ccc62c886d02ea201c8ae91531fa101367158e29009901d61528d5b1dd6054c11190b900ea422c1448b33028205d47e840759ab63bac0a98e2b298a0eb490c807d1fa1019e024803d1ab6019c77a8e911dae181c11182a5132a01d404580a71cf9022e08391571e1a3b9203ac2a5132a1a240638d5b1a7e1a5419e91410099019e050803d0092088c863404d80820a944ca8689018e53141059191065e00b40ae93332aea366a024cb1f0252019c02680e5007a04746ad8d3b1002094469b86ff0fc6002c34482a5018e1ff462c8cfd020a2e24232808b054a265434480c72282110c0f8838100ea4ccc02480ff1b36155c6aa412981ca019c026803d0dfe1f8c400800b02c61a2415280c70ffa31641449089298a07ac5c48129020a33f20b1c6ff0fc6200400585fd0d120a9406387fd19fa3164082816282530f241eb8cbb1042344a082c1f701170c0465d4067963e0134094808b009a04a485b831300ce03943f1803d1002002c34482a5023a031c7fb87fd02a633f45c480eb83ea06f4580406780ce00f2045cd5b1d89019e00582230279013607287e3007a200400586010dfa0854026808b0ffa4ce43fb952506ee0fe40d187450f3e43e42aa862100cd022e129804d807a200400581ad0099019e4008247193231cc5d98ced084a0ccc15f878301d6217a026c221042a039437e86010fc600f40df8cfd02462c04045804d09aa49bc033932f0ad6157c1f28ce519e20d1c646408b8dfa18043f18cfd091a33442bb856b0abe34446728cf1072a173c44389790381013637e87e30142180467e8123160212dc0268ae308aa06fc6998ee31b16334419b93eb11f615dc2b581050cfe1a046888ce506922202026c4e9009a13cc17a81f90116198c28182bd09161b744c0848312aa061c29f892f0bc5094e6e280e4844308540508d5b1db1085601e8801001606b409480e50dfa1f8c0918b010c0233f46ad81bd17123b2c37e87e303d701c41528c58837b06fc0f581f7177e32ec1ff80e7037907e62ee866305e9074e2378c58835b1ff4a92821482c701c45c440e581ca07e20a0c15b25ae457c07040e581ca002c6ad80a11e0d04a602c803c81cb00f40058059219900f6110803d01ca356c77540e5844200f407290b901263dca01ecd5b163e04a412981630dfe1f8c1108801001600f47308289054a31643fe95252add00f60a0816304a6088407288010016024c7748251054a00f408e8e8c807b0b0437f87e31002063c0d69157007a39e40ba955118fa2efc17591668253058c11088010252359c0e98f4a8253098c09481d282c72c7c07282211d8a42842618f5704a60c4c85b858b023a3fdc0a98d95031e24b48ab8923111609642da896302ea00ac08c816284a70884072800b04a642fa0e2c639038908866ad822f0441091e67e8da7195908860728ecb01ca01720efc2a526ed06f61c791c282830394966411d854a0882072cd5b01ca13443ed817d0562569491740e5823a0394776411d81ca443412387e303be039440082e90462002c15884450432) (q (ReplayFast.packedGroup 6 0x1f467b847719d9046e084800d003a08c405e802f037603c4279849101850426006804d003a433c7658057021212ac02e40f982ea03e2084c4bb0212228408d80b31302578c0cc8fb7030e378c89b8ff28237025403484bb09ba4b347ac921108aa162c2fd815b0a3205042da869b2759042604a80ed089212ec118862502460acc7a7820302ce061c08480b30082067c0d18fb71fe644dc6f1802d054d042696680631eb20b6c908939f1e4903b608c81752895003600e804d001a3b1405e928f216e12542c581bb0db242b401790291d8a13240348df30462030c172849f217e11b42728511124236da06ac8692a15023e08d81750409003600e8ec5219e0134047802f089213246f982310c4a125409184ab200a4aec159820324a63d5c022817502ce48b4006815d1f7609cc20c825d050e52da047d0a101663d5c02b90a1216e0acc22a84c9028e05d40b38fbb1fee097434d909680971e24243403780ba3b2a00ec01d006e03540258af921c605ec36b404b806e012c016960b011d0226b00831e8097042406a8037003a04f4020808f02f600a49dd80ed0096028c6d8800509e60222047c10901aa00dc00e80a30142023c02b8ede827b042406a8037003a04f40bd80a3029f026c79a413d81aa00749664109806e498400e80d5009a00dc87381091ec604f405e8ed2827b05ec16a8ed3051a05ec769862302fa11248c682011f8a061c0cc91371ffd042600e80d5021201fc00e80d5006e05ec96640d581aa498401b40d581aa02cc00c80d5006e02cc936830281ab035401b80b324c206ea009c67b00250356059803702f60c8402b8037803a00dc87780d5016600dc07ec09b1f0d035605980371eee035404b905481ab0c340599477006f04f407e801d006e035401480a3013600146ab8f3482973cb44b98f1c815b16240568586827b007407e90e08213025c81b40fda6f603561868036815b142407e40378212007460881090e0e013405684550166028404d80d500c6006402d830326ca12342fd858b1d7e240c31288e9157e55949a0834f1cb251e401b8e6a82133bb408480b305450426056801d05aa013476990dd21ce4354034828d0b16138c96680bd021241f400f810b10d24b5ca858fc502a63ffc22481991fbd042e2c584e524ca4392084d0d508ae0a340348e0b062a439427286ad10d21edc96b84491f8a0464ae08175069a0aac06e40ad803a013408487070146028404780ad01663c6c2fd92af005a042a056c0a10146023c023870709ba0b549668ed509e650f42fd858b1d1601b4af18eaf051604f42458ebf0cb652244808acd20d623f40568edc827b13cca1e8e8b1302061c2c589592b8224b48468e768217196c24c822719e5042600e80470216019c87080b303763bb40498f4b1ee21904164926b22ce122c12d91a70212081c0a9824b1e51042e016810b01660c2a085c02d1aae4b3200ec10b027a00749108224827b021c085c01d02160894085801d0db20062092c461013608da085c01d095608ba00ec01d0216049482a8035012e3dda094c0470a1614240f3801a824b488408540578c4605f4224805725565232085c01d1dde042c83c411d893e4ea2085c01d01d712aca3b40cf81263bb202bc6230faa015a00ec01d2442033a072c4c9098a3ba206bc52b2a0d033e00e84ab05d902fe05f8ee8819706dc73c4087899e4ea4abb916d2472032c8b2401d9652007201ac49522624a448b69179006a010494190050456453c8b9813f019e021a00ec01d0db20492065c22b05ad00760928495005e06a406580410352035c24a802f009a239400e9255093e030a00ed28f0a6a4a148aa8495005e18e4072858b098a007432680eb00c23bb41158069144241aa075c28d1a76092206bc0eb024901ee8db80d700f503ae24a802f08da127c0d480c281cb3ba48278fcf22160a340aa8e4e8187030ca5f401d803a3bb40ad8d7a803b019c8a4895110e23bb400e950a8197030c17240c7805e4ea4238849f25a2492205fc0931ee101d600a833080cf0a2c1468eb2809b4434033804d017e0254764802901325374816404da21a019c5948ec9009a12ac04a8f5a80cf443403380a10136031c1868074818f443403392210136028410440b1808e157407b810b22c101f62ab855d15f501d676b80b31cc9019e8868067014633d2033c0b3221a019c051903a80cf443436c8224809b031c81640498f9601c2004c0491002019c03e8067009a00240248695067a02c43e584ab00b601c2033c04905fa002c30080cb00ce1f8c004804900ea030601781b9029d02c605886bb22d902c601a84730ad644c2038c2d90c9205ba026c0cb0c0201343f1800b00ce0124400807100f9013606580090c020124005804d05fa01d60dd86d9000a027c0518ece809b0134038c6210d2a0cf40248801095602c2026cd5b00921334400800b00ce013403887df08860c3c03a91f707b22dcc1ef864f25aa0302038c80119f6019c026880300e233e2065c009027901f6947862680e32dcc395864f1b51019e4008066809b200402683108013180434a833d00921334230880100160ac4237807d00e2032c3f1811d0c4e169c3ed8dd7251614b4ad28d130c9e097c0048ce50eba05c41ed83c9191a328c3d287c3130a22e446c82130a3a2c04282856319e1) (ReplayFast.packedGroup 6 0x340be82b300410076186801d00ba3b6200ec01d00b6028477b405b80b602cc005803d00ba362c006802100b64dac00e86f501da39fc9a088eb120a3afc77e405d8142007202dc22f003901260ba8119001a512c010401d861a0072020c05f00ca0114139401d801a007440080218e46002c390401da1c2007400582ed007a0084776403da6d6048c00684932bc64d2ca568d791142019449d941f0a96154c390879b0e6a18941b9402185da010400e800b0246003401887210c4a0084016832f238a09a4a6680ed040648ec01dc7310e7e14f4a404021803a002c0068721026a0bb434a8123047600841438289132a422441580a7299a38b47d884f91fdd00869b58021220e03b401d882b20923ec201dc06908aa443487b8e311fa6056c28c867925ae190c31f886910da21c40a2915d01564e3c12a4021a21603d482480ed1fad0076006871d24ca0bb2006c01d0956003200ec01d001a048c24a80212575003600e8d5b003a003401e804926d600ec01b4049807642ea010d2530016008201dc03b0956007401d84cd005e07b4a43805b0d120a9402486c2807700746ad803b01360284006801d007a4dac733403b8076356c00e403b9dda007400680c10079008634481de803b0074910802101d60072010c01d004207cc00e928f003a12ac01d803700763b14072801d0042003485b87bb09563d5c6f98495024604ec0bf900525763f9c7dd8045008658040ad812d03360d0c7fb90b924e224a49af403b80ce003400e84ab00761eec05081248077007409190050086011401084ab001a1c14400829d00760dc402e4067801a008400e8801095600ec00e8123200a010c022802109560034382829d06e201743dd80be80bb315c02d8301025a32e201dc8a900761cc43ee403b84160a741b888a90fba1cdc39a803a80430074910805d00423b2a02ec01d0956019c010805c80cf42ec010c067003a008425582a880cf0284010c01d251e12ac05f801d02464c64006870500ce007494787bb01ca12ac01080750bf2186c05b814702ce35640b085b71cc23a34775892101520cea05bc61b003a048c8028045092a3f9c95d800d100212ac01780bb03f609cc1cc922d07760f0c1f88143294e128c2364075803a048c802804525760034400849504e645ac1d3852b088602dc09b4021801a200400e84ab01961254091802f0a6a05d406d80dd023601d4126401d861a008485380211d9600846a9805d0039018ea478b208043018c0108ed880c700846a982a900390086050801da1760c34067801d02923dda00ec0cf02120b54146801d02fa2bf47ba8621024602cc9b593df1f8a3ffc86f82d1243500760678109051a003438282d509ae007401592af004100760068063003a02cc9b5831921ba3f147ff87bb02bd00767b18f711e323ca45af801d0f7616343e892d680c7048c00681671eea02cc86e8fc5018638b2010c28d001a1c14034812302ea01f4031802101664dac86e8fff21aa437c3dd815302164272010c8011ec63dc479480210f76054cae39099170e17f433d87dd1ee6076c7bc4063a2f6440c4cc81391ec63dc47b9851100c63d2a084c1151cc1030e3dd80bb81860f841ee8af1166602ec60140c395fe315c5c380bb07b2322a031c6410d390036186800c80af427c8578ff51f7211247f8400d801a0504765400d801a4dac0a0805b219e187409d812300ae00bc24a92bb200a3f9c09f8043129210fc0d392b90f3634242954057801a4dac0848141277a018c0919211219e1874966813d01860254006936b219e3c9413280571eb10506006936b045e030a09ec19d03fd04b622184370701046e30d81e1237e08fa084c0c3001a4dac084830281870c3406190ba8213112430e808e820f112430e8101833a059c10040c39dda0034060d36b054501f61a882f8801b00346ad800d00fa12ac19380ad8c4a030203ec07d1e1201f444c90ce80fb0034312800b08921f4c42c88550f2e4ce4152935d0d7d01b67fd90c304ca3f02026c187006b3bdc749939f1cfd007612b8f70801b003400e804d219e01b403e9031015a42f404c80351ebd02b685e809903f901f60bd807d217a431485480ad119242d2056c5fb015a3ff40838fc302e60aca056c165056501b600e800d217a3b34a6f801d001a06c476684ab28e90036036928f01860134036800d015a00740438035000a026425d9179028e133c7ac92912606144478a9323124244fc9c595db1e49030e036928f015a0074036800d009a40a485b84c522f2051c2679291260614447dd9323124244fc9c5927680db013400e90cf001a02b403681010186042408280990c063d6424993bb0c3e06d4792818b176613fc5d34109a4c240aa080c0c3000a026412240c3a4c242da036c00d00da0414056937880db01342c5800d003a030c2fd81010166427c22b92652156576c7f9806d24160d3a080c0ad01860014026800d003a02647a98f5505b60edc6ed8f14818702b4006801d009a428405990291eae06342ff95db1fee455c6ed8fba815b00748678061001901f68b6829f010e00a43128123257612548029253008a1a5c056406182f20aca006c01d009a0034084811b1d32180c6978231003202cc76086d91d8600bc00c8041092a401406182e500c2040424f812d24aa11b4abe856f15ee)))) (q (q (ReplayFast.packedGroup 6 0xba414a405b80ae354c14a80b100ae354c02d8ef704ce013477e85fb0b1601b402b942d028e13fc0c180ed1cfd016e02b8d5304ce013402b946f01623bf4118812300b6122c6c592f51a863bdc450858b0bf639fc16f8151028e3a4c222958e80b7013402b80b11dfa12ec0d2915b11ce23ac89f890510863afc77d942d1bd2051c0c380ed010a39ec36d8e8e80af01cc02b80a3020a0ba4006805a81470ba4006822480af01cc174805680e7019c0088073214d016e0518011029d0136026805b011702cc006937880b701349de800d000a004405190a680af0034055404d809a020c045804d00b24ef402b94eb000a07bc02d80ad091a3dbc0e58933200e0bc47e640ad80b2456c476915d0132072c499814a80b7126400881cb1266026402d81d100431464010405b8132078a02bd3bd00ae016c047c09903d10186303806081170134039c05929d600447b380992079013602c826705d208c402b861b088a023c94d8551091604040268066802b0ba4118801480cf004476c405780e6015c269811080af02b484d8057282601ca02bc073008a4ef40338059000a1664002805905de136c246956511d6241404584bb00ad022e0ee82b880e7011403980b1016a02dc05980bb0146022a05dd0330132065a05bc0112082028c85540b5aa0202d405984d3005201e414393bd0022001405180991eaa3d1c16d8906816b004405a9025013603ec79a40b58022028c04c80fb1ea502c60228073016102b602280ad008a02aa058c0ab015b02cc0dd40ab80223a6c008801901460652039d09b008a0164133406780b20044039405b800a011477b802900224ba400e404580223cbc00e40118022003402d801100cd006e27892490cd6011c2488041224e00bc2679131296a1954066812901a2348c05840118036377c008808703ca011424884f1224e492498c923901e609c489940458156011407840ab8156006c03b8553008e125402081e5016e48e4055d2e703ca016400d80ab022e02b468e80b5016f021c4c140b580b24b9c68e81e5202e18b2056c04505cd02ae24a801b014f494c6ef4015859e1a3c27a947d0029021e14b83b52569005627a84450d1e0a5c1678ddf256a0c8c00a80110c6a08341da89830de645040d080ff0bca080a022c02f255e0bfc00d81e500160b3c091849504524bd403a855124a60114312914d24ba0c748d98de10dd6127c8db925480db1c0c784401ba51e006a02ec00d00d1006e02e801b00b2019e006800501462ca475a401b80ce006c7bf809524423bda033c01b00ba001404c80050146027c7ac92e70a49006e033800d00361a5419e84cd00da021c9818d5100e1021e00d806700da021a046c16707760fb2043c00d01721a5419e8d7300e30ac4222849502de01c497a8087043501b6033801b012a003499f8d4300d9021ea88826e80db3c8410d4067803600bc0338069a69a06ea033c05d000a027c02e801b000a02649628e668037006c02e8067000a00347c480952442352c034401b80360174033800500da00346bb806982461254034821a80db003404a92e71e09006e02e8067000a00340f2802f003634ac26793a7092a05dc2a8930709f6040a00dc05d00ce001400682ff00ba019c002800d00da3dbc73381a508ae006c24a81231fce35cc10f8f2c80db01740338005001a4b9c0364075805e048c24a82291596494c0bb92c708960b2c94d8419050901b603a805d00ce001404a800d03ca00bc03685fb12163bf2042c00d058600c2036c45700d61be433d8d4300da0d3c47d858d1dfa573c749407580ba019c002800d25ce025402e8ee680db122c963812300d3494cab94067837e4de497381bf04cd018e380902e80bb1244017931900ba37348b2811c80bf19849b7933680bb011c24890b280b71b64043801880af1834437404b8152063c09781ab1b29012699c83ee80831e2c02540098dea3bf40048f08807b1f4c01e401b803e054c00d403d8e2e3222018c167088a0a5c1dd86d307da1dcc3ee869300b9008605480250b1a053416f8507224207348c4401b851e1f9406a400d80820034010801d092a006c071805e8037010400e8495001a00c4010871d007a05dc3f8861d02462b2c224801b00220114021864507021e6c42982b307d60f5c0eb401b803a1254006803100421c7401e8177024618745bb801b01ae14ac49d834a803700740918495001a0084083804901ee05a42a480310e3a00f40bb861d15964ef4224802f16ee023400d82730696083c13d82750732434a020c041001a015c0104041803a125400680210c4a048c56584ab0e3a00bc02d86250246112415982030082059c916405f8c3a1f4c224802f0062048c24a8acb00e21fbc429879b0081016e01780310d1e535c2e488a904161b8c16e82e100c64ae411a815d016a145202bc0ad003900f630e802f024612545658191034e48aca2a879b024100de4be83c101ed007600e90a7007a00dc02d812300be12dc033800b003a0034010920b299a03b4716806d00ad00f601b8981033e0034018802109e64d2cacd806700164dac091803d09261894951810d295a35e43cd844f0b2a16ec23f4067806e47c4006406189c202144848502806f00dc0068021003a0184765403780be01bc00e803680bf007485d405da6220f0a00ec01d00b7) (ReplayFast.packedGroup 6 0x43c99180eb0a2206ec44b940308fa031c0294027802a2ca40134055829a018201ad2e70029009e013803700161b2403f809901de00d405b80f101e603d405f8457000a055c2ff8117202a061407681b5015206bc26c808700aa44f49cc85410f4e102c33e86270a3624c440093c4806f4a3c00ac00b002a003401b8015802a042c28b801480db056406c403782360052016c0910681009e03f84e704ed005600a8027001900560168ddb002900b608b8027802a24cc008402388aa12fc96f4017823e05ac03e80ae802b002c0168037002a00340844015813e02cc011801700da02b404080a12826009c14792d710d2405400a913f00c64d7c05540818122005a036c0911e5e0282011c02329d60282011c09f0162115c01f909b015a055c3479413059e0a640138023039603a40314037806e01b401b807f010200b433a81330a2d00de01b810c8043007402b864100410436086800d0091043604b804e81130ad40ec408780d616340c482cc806f00dca09801101a2038c24c81cb29d602ec0398021009100de84d8010805b00b403682e9046200da016c02d010e124c0288047011200a48a840e581ca0432044c00d022d021e23a8103006f124c02884f1008e0bdc6ef808703a900b6016941300d900b6278804705ee11d4081802d00ee154c01b80888213042405040378d1e0b8401b924c823312640514115a8260062057c0af02d650d419a83bb022a555439e820f24f6107408c411b80de045a08cd2b90495045e03f81ba822b02bc0b583bb066a16841bf83790d6103960c480e48007063c84b935f00064c0200dcb9d0035044e262827c805700ac96341118102028a086c1c30169042e051813301a1042604b80c081cb063402d40138df6004a002c00501c9041e0028d58820b00141304103800a10d2080c0050c2103fe002911481fb00146cf40fb800a38da07bc0051c4903d60028d3481e7001469c40f1800a3bba077c0051d3d03b60028e8c81d7001477940e3800a3f4a06ec0051c79036e0028e3a81af001471540d5800a36ea068c0052225033e002910e819b001482a40cb800a3f52061c0052179030600290a0817f001477440bd800a442205dc005220d02de0028eea816b001482840b3800a438a058c00521a902b600290dc8157001486f40a3800a4382050c005206d027e0028fc4813700147e84099800a39e204ac0051f41023e0028fba811700148724085800a40a2039c0052019019e002904e80c700147ff4061800a3e4a02fc005201d01760028fee80b700148054057800a3fda027c00521750136002910c809300148294045800a445a020c0051c6500ee0028fca8073001487b4035800a3b82013c00520f9007600290728033001480f4017800a3b4a008c0051dd9003e0028d3a801300147ba4007800a00348144005800e0284003806f000a01640068eb4800b001c00280111eba1fcc245800f000a001c0378011048200247b7400f800e01bc133400982460102003c00905d2003400b800f000d005e00482e9001a579a007c10504490026007934f1682001e003800f258a00a402e40079cce001604c8095001201fc0079171052a00240079171005a09b41568897000a471401c80068013026404a80190012003c75292c500c600ea004c6f5001e004400e92c5004e0024008801d0c4a1144a16800f00160a6c19482cb2676005c01e87d30091009e0078011003a4b140058f070dea1bf40078011003a0a6c9628695067a350c0898f08803301340228035004e01fc00c4045806a009c00792c51d49009e008801d004e048c2498041a5ea494c1358271008e124c020800f0d2a0cf4005868905364d5418b82cb009e260c99a855300be421a013c011001e0074962800b1e0e0044007801d258a01140338d8b034a3b9c01384550022003c00e92c504761384035803f1dfa3bdc47d85fb0b163afc02d8903120239fc47488f311fa119c23d85110da226642f0818f1d2500d69de8034809b4d3c007403b801e002c0264035800a003c008801d258a1a5419e81230aa2186c24582b1088a3cbc9598101010a080c01d81870342260c24b8323057a00d4008823b00fe37dc76a80611dbd003e00780571aa603f402b8d53001e3e1c04c80571aa601cc00780951f0d021630d944880e701cc02b8d53001e021401480ef055e072c49994eb20be306c7f58fa71e8200140a380a90a324ef44a79064810b003c7824073801e0034818405b896e174a02bc00f0022015c76d80a10022003c02b8edb012a072202bc011001e015c174800d0dad015e008800f039253d4008800f00524ba4854400f801e027c007805b00e6354c02b8f3e80e70044099801c80b7003c008805b00b201b600680bc80b700447b38057812a003a029c715087a19c442b404d813640ca007c04d00ae003c0458d5329d601b498e808500a645a4269805b013201ca042c05b22d2134c0398603039602640f493f51e5901ce04280a280db53ac6a9849900da426c047893300e6028e4998fa4811f0214301808f0b160c12042d05d1e7e17ec9f381cb1fd501ce04c8f1c80db53ac6a9805ba0c602647c1400f80ae354c14a80571aa6099c02d8123239a003c848848b005a4abc02b8d53002201b47978e6706562dd4035849b048639fa036c04d1df9016e02b8d5300b6)) (q (ReplayFast.packedGroup 5 0x41459480a10a32004a005c00d000e025c005801901123faa005c0370cf6131400384ed00d6049c2c68097012a00640a880a9056a45b4050800b08aa009428c8953093a263c43e888f22ba0314064931512c603842dc80e70712201c0804007806e023c003801d00660ad400b816d02f2015c042858d0152458c44880150186044c22a916d0181005e975801c800f576c04780070052003410880150186008459480c0802b01fc034400f81a24d3c001400b81423fac22a84bf0325000e0018010800b0eb409593b48007001407f8003114200bc0d28039002e002c007806f004e08ec00a400b8122006c0248003023e002c020801e8037002c00b807f0916044200bc003005e12549c2930301f212d400d802d002b009c00b8014803f0ba4118802b24a623e200bc01f000601ac03f801700da144c147950b10d213942c680728007000c071402f800600bc0714027804e2bf428b402f9ca2002a013c00b000601bc03f8f2f049d006e04880188007000c28b40158122019a007c10b0017024c02740038006002c00a80b9001a0ba4118800f01b601c4045400f802a000c051800d05621114797812305d208c405c803102de125403892bb0f0e03dc56580d72a2200f40ad85f90b160374025808d01f9000e01b801b001a00540518031009a19ec2768123092a494c0138177005e1324174823100ea1894007957312d24b1c15e800301f9006e00682e90462005407d80b31216048c013928f092a086c067925302ee02f400d84c700be4dcc1658b2a806f001407f4015801a010c797812305d208c40998461002a02ec01b855124a60344039804d1e4206049f385fd0ffe00f40224043824611140b381fb05d208c4020926725ea00de2458dae806b055c02a4031801a07944854005800a0054091800d092a029a013c2ff0019006e07d812304363f9c0cd400f899600c2002c0151652045c00a82e9085e001406a80a4800b0244002803501dd001601a901501da003c00d801505d210bc00284f5005e4ef424a8027013214d4294811f0bbe48d47f38065008601ec06f8271117e0d4416987f50d15009e0c4800b01e24c5489f892103ba08e4075401b802a4a3c97380be800b006c002806f004d001600d806f001600549478037012a02d40668005008e03947f59137051a0a3c08a8084808f006c037807f202a06ea01bc0910037005400d85352522006c013c01500fe047c24a80a70375006e013800b002a071c01b84cf0036372201bc0770aa614fc2788015249211d408181c7008e00bc2478051090200dc005807f013203bc05b80f1017e055c275818d0b160014254892d1246) (q (ReplayFast.packedGroup 3 0x19ec97393bd013e00ec22a803f01a6127443a888f05324ecca73800522c50006aed800b0026025401a80610136001c01b84ed00d600a496292e70196027c262867b08aa008c09888771122458c00082af00f2001625280048027576c072810700263fac98a8891000e00dc96292e7019a00540504013abb603940838007006e004c02d931511224b1497380cf0156005622a81128027576c005803500fe06d40728107000e00dc27692e700520abc03c84b5258a17fc041801322ae0c1402f864100b9004e03180b30cf64c9c08c865b13d5002e49980079bb6001c0058097001a4d3c066400b800e002c0068037012e) (ReplayFast.packedGroup 2 0x400180488003003402c800080070004001934f1aa62ca40514003802202740008059009d0006004800324c202ec001800729d60124aed80050002001c01b84ed25ce003c262867b0016021c039400b88aa115c9de80b0800b0004aed800b000e00dc276806b012a0184007858d098a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36300 : (runProg 6 (evenMask 217) (s36300,get4 s36300 0) p36300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 49] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h68 h85 h94 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36300 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3264,Z7356,(R u1 Z9 1)⟩,⟨(R Z827 u72 72),Z4280,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1560 27),Z5430,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2443,Z6482,Z2443,Z2443⟩⟩,⟨⟨(R u8 Z305 8),Z3433,Z7526,(R u8 Z305 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4544,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1812,Z5586,Z1812,Z1812⟩,⟨(R u37 Z2714 37),Z6914,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z565,Z3689,(R (R Z7791 u52 52) u116 116),Z565⟩,⟨(R u8 Z1215 8),Z5053,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2031 8),Z5851,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2869,Z7029,Z2869,Z2869⟩⟩,⟨⟨Z715,Z3874,Z715,Z715⟩,⟨(R u91 Z1393 91),Z5184,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2271 108),Z6176,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7160,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3280,Z7405,(R u1 Z42 1)⟩,⟨Z909,Z4355,Z909,Z909⟩,⟨(R u91 Z1598 91),Z5468,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2474 108),Z6596,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u8 Z369 8),Z3510,(R Z7644 u104 104),(R u8 Z369 8)⟩,⟨(R u85 Z1128 85),Z4600,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1890 101),Z5703,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2766,Z6940,Z2766,Z2766⟩⟩,⟨⟨(R u68 Z608 68),Z3742,Z7848,(R u68 Z608 68)⟩,⟨Z1245,Z5086,Z1245,Z1245⟩,⟨(R Z2141 u44 44),Z6038,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7053,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z757,Z4068,Z757,Z757⟩,⟨(R u91 Z1426 91),Z5220,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),Z6272,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3106 57),(R Z7194 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3302,Z7451,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u27 Z941 27),Z4416,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u94 Z1643 94),Z5488,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2560,(R (R Z6660 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨Z478,Z3572,Z7673,Z478⟩,⟨Z1158,Z4660,Z1158,Z1158⟩,⟨(R u37 Z1911 37),Z5752,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2802,Z6972,Z2802,Z2802⟩⟩,⟨⟨(R Z668 u69 69),Z3786,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1329 u30 30),Z5110,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2181,(R (R Z6086 u52 52) u116 116),Z2181,Z2181⟩,⟨(R u121 Z2938 121),Z7079,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z778,Z4132,Z778,Z778⟩,⟨(R u85 Z1487 85),Z5312,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2371,Z6332,Z2371,Z2371⟩,⟨(R Z3182 u30 30),(R (R Z7234 u52 52) u116 116),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3331,Z7477,(R (R u68 Z190 68) u72 72)⟩,⟨(R (R Z1012 u4 4) u52 52),Z4480,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨(R Z2593 u116 116),(R Z6893 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z510,Z3618,(R (R (R Z7744 u52 52) u104 104) u116 116),Z510⟩,⟨(R u85 Z1189 85),Z4716,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1962 37),Z5811,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2838,(R Z7001 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R Z695 u30 30),Z3833,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u27 Z1374 27),Z5154,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2255 108),Z6134,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2954 57),Z7116,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z796,Z4208,Z796,Z796⟩,⟨(R u94 Z1541 94),Z5383,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2406,(R (R Z6388 u52 52) u116 116),Z2406,Z2406⟩,⟨Z3214,(R (R Z7287 u52 52) u116 116),Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3268,(R Z7371 u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z859 65),Z4300,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1570 27),Z5446,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2450,(R Z6538 u104 104),Z2450,Z2450⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3441,(R Z7540 u104 104),(R (R Z348 u69 69) u72 72)⟩,⟨Z1107,Z4560,Z1107,Z1107⟩,⟨Z1817,Z5639,Z1817,Z1817⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6920,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3696,(R Z7805 u104 104),(R (R Z589 u4 4) u44 44)⟩,⟨(R u8 Z1220 8),Z5067,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u121 Z2093 121),Z5859,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2879,(R (R Z7033 u52 52) u116 116),Z2879,Z2879⟩⟩,⟨⟨Z726,Z3878,Z726,Z726⟩,⟨(R u27 Z1397 27),Z5189,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2275 108),(R Z6201 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7168 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3284,(R Z7426 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z920,Z4368,Z920,Z920⟩,⟨(R Z1627 u30 30),Z5472,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2488,(R Z6610 u104 104),Z2488,Z2488⟩⟩,⟨⟨(R u1 Z411 1),Z3531,Z7649,(R u1 Z411 1)⟩,⟨(R u94 Z1132 94),Z4616,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1895 101),Z5707,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2775,Z6944,Z2775,Z2775⟩⟩,⟨⟨Z621,Z3749,Z621,Z621⟩,⟨(R Z1251 u72 72),Z5091,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2147 108),Z6046,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2918 57),(R Z7060 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z761,Z4084,Z761,Z761⟩,⟨(R u91 Z1430 91),Z5276,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,Z6301,Z2341,Z2341⟩,⟨(R u57 Z3118 57),Z7200,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3308,(R (R Z7457 u52 52) u116 116),(R u65 Z125 65)⟩,⟨(R u91 Z967 91),Z4432,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u94 Z1648 94),Z5493,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2573,(R (R Z6693 u52 52) u116 116),Z2573,Z2573⟩⟩,⟨⟨Z484,Z3578,Z7680,Z484⟩,⟨(R u85 Z1175 85),Z4676,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1915 37),Z5773,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2806,Z6977,Z2806,Z2806⟩⟩,⟨⟨Z672,Z3810,Z672,Z672⟩,⟨(R u94 Z1345 94),Z5116,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2197 108),Z6094,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2942 121),Z7085,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4148,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u94 Z1529 94),Z5319,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2378,Z6338,Z2378,Z2378⟩,⟨Z3192,(R (R Z7253 u52 52) u116 116),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3372,(R (R Z7483 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u68 Z1018 68),Z4496,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1735,Z5549,Z1735,Z1735⟩,⟨(R Z2619 u52 52),Z6898,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3633,(R (R Z7755 u52 52) u116 116),(R u27 Z522 27)⟩,⟨Z1201,Z4728,Z1201,Z1201⟩,⟨(R u37 Z1972 37),Z5815,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2853,(R Z7010 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z701,Z3841,Z701,Z701⟩,⟨(R u91 Z1380 91),Z5159,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2259 108),(R Z6140 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2974 121),Z7134,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z806,Z4228,Z806,Z806⟩,⟨(R u94 Z1545 94),Z5388,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2418,Z6457,Z2418,Z2418⟩,⟨Z3233,Z7301,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3272,(R (R Z7384 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z883,Z4316,Z883,Z883⟩,⟨(R u91 Z1584 91),Z5452,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2460 u44 44),(R (R Z6556 u52 52) u116 116),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u8 Z355 8),Z3449,(R Z7544 u104 104),(R u8 Z355 8)⟩,⟨(R (R Z1119 u21 21) u30 30),Z4576,(R (R Z1119 u21 21) u30 30),(R (R Z1119 u21 21) u30 30)⟩,⟨(R u68 Z1848 68),Z5676,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6927,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u108 Z595 108),Z3710,(R Z7810 u104 104),(R u108 Z595 108)⟩,⟨Z1229,Z5073,Z1229,Z1229⟩,⟨Z2117,Z5870,Z2117,Z2117⟩,⟨Z2887,Z7038,Z2887,Z2887⟩⟩,⟨⟨Z745,Z3882,Z745,Z745⟩,⟨(R u27 Z1401 27),Z5193,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),Z6234,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3074 u52 52),Z7179,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3293,Z7431,(R u65 Z66 65)⟩,⟨Z929,Z4384,Z929,Z929⟩,⟨Z1631,Z5476,Z1631,Z1631⟩,⟨(R u121 Z2519 121),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u65 Z441 65),Z3543,Z7655,(R u65 Z441 65)⟩,⟨(R u94 Z1136 94),Z4632,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z1901 101),Z5736,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2780,Z6950,Z2780,Z2780⟩⟩,⟨⟨Z642,Z3756,Z642,Z642⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5097,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2156 108),Z6062,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2930 121),Z7068,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z770,Z4100,Z770,Z770⟩,⟨(R (R Z1469 u21 21) u30 30),Z5283,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2348,Z6312,Z2348,Z2348⟩,⟨(R u121 Z3143 121),(R Z7207 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3312,(R Z7463 u104 104),(R u65 Z130 65)⟩,⟨(R u91 Z977 91),Z4448,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1652,Z5500,Z1652,Z1652⟩,⟨Z2585,Z6712,Z2585,Z2585⟩⟩,⟨⟨Z498,Z3593,Z7685,Z498⟩,⟨Z1180,Z4684,Z1180,Z1180⟩,⟨(R u101 Z1939 101),Z5785,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2817,Z6992,Z2817,Z2817⟩⟩,⟨⟨Z678,Z3817,Z678,Z678⟩,⟨(R u94 Z1352 94),Z5136,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2203 108),Z6104,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2946,Z7094,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z786 8),Z4164,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u94 Z1533 94),Z5326,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2382,Z6356,Z2382,Z2382⟩,⟨Z3198,(R Z7267 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3380,Z7502,(R u8 Z261 8)⟩,⟨(R u68 Z1032 68),Z4512,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1762,Z5557,Z1762,Z1762⟩,⟨(R Z2642 u116 116),Z6902,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3641,(R (R Z7764 u52 52) u116 116),(R u91 Z546 91)⟩,⟨Z1206,Z4962,Z1206,Z1206⟩,⟨(R u101 Z1996 101),Z5834,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2857,(R Z7014 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u94 Z707 94),Z3860,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1384 91),Z5165,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2263 108),(R (R Z6154 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2978 121),(R Z7146 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z813,Z4240,Z813,Z813⟩,⟨(R u94 Z1549 94),Z5415,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2431,(R Z6462 u104 104),Z2431,Z2431⟩,⟨Z3245,(R (R Z7316 u52 52) u116 116),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3276,Z7399,(R u65 Z33 65)⟩,⟨Z898,Z4336,Z898,Z898⟩,⟨(R u91 Z1591 91),Z5460,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2467 108),Z6564,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u8 Z362 8),Z3491,(R (R Z7561 u52 52) u116 116),(R u8 Z362 8)⟩,⟨(R u85 Z1124 85),Z4587,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1880 37),Z5689,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2758,Z6934,Z2758,Z2758⟩⟩,⟨⟨(R u68 Z602 68),Z3718,(R Z7815 u104 104),(R u68 Z602 68)⟩,⟨Z1236,Z5081,Z1236,Z1236⟩,⟨Z2135,(R (R Z5938 u52 52) u116 116),Z2135,Z2135⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7045 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z752,Z3891,Z752,Z752⟩,⟨(R u91 Z1422 91),Z5214,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),Z6254,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u108 Z3094 108),Z7188,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3298,Z7447,(R u65 Z70 65)⟩,⟨Z933,Z4400,Z933,Z933⟩,⟨(R u94 Z1636 94),Z5481,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2541,(R Z6622 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z459,Z3566,(R Z7662 u104 104),Z459⟩,⟨Z1140,Z4648,Z1140,Z1140⟩,⟨(R u37 Z1907 37),Z5748,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2794,(R (R Z6955 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨Z647,Z3763,Z647,Z647⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5101,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2161,(R Z6071 u104 104),Z2161,Z2161⟩,⟨(R u121 Z2934 121),(R Z7074 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z774,Z4116,Z774,Z774⟩,⟨(R u94 Z1477 94),Z5305,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2354,(R Z6318 u104 104),Z2354,Z2354⟩,⟨Z3160,Z7229,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3316,(R Z7467 u104 104),(R u68 Z183 68)⟩,⟨Z985,Z4464,Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5505,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2589 u116 116),Z6887,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z506,Z3613,(R (R Z7737 u52 52) u116 116),Z506⟩,⟨Z1184,Z4700,Z1184,Z1184⟩,⟨Z1958,Z5803,Z1958,Z1958⟩,⟨Z2829,(R (R Z6997 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨Z686,Z3824,Z686,Z686⟩,⟨(R u27 Z1365 27),Z5147,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2251 108),Z6121,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2950 57),Z7112,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4180,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1537 94),Z5359,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2392,(R Z6370 u104 104),Z2392,Z2392⟩,⟨(R u94 Z3203 94),Z7278,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3397,(R (R Z7508 u52 52) u116 116),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1072 85),Z4528,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1787,Z5575,Z1787,Z1787⟩,⟨Z2700,(R Z6909 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z555 91),Z3665,(R Z7774 u104 104),(R u91 Z555 91)⟩,⟨(R u8 Z1211 8),Z5020,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z2000 101),Z5847,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2862,Z7024,Z2862,Z2862⟩⟩,⟨⟨(R u94 Z711 94),Z3864,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1389 91),Z5174,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2267 108),Z6162,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2982 121),(R Z7150 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z822,Z4256,Z822,Z822⟩,⟨Z1553,Z5421,Z1553,Z1553⟩,⟨Z2435,Z6476,Z2435,Z2435⟩,⟨Z3259,Z7337,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3265,(R (R Z7358 u52 52) u116 116),(R u1 Z11 1)⟩,⟨(R Z828 u72 72),Z4284,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1564 27),Z5439,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2444,Z6484,Z2444,Z2444⟩⟩,⟨⟨(R u8 Z308 8),Z3434,(R (R Z7527 u52 52) u116 116),(R u8 Z308 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4548,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1813,Z5599,Z1813,Z1813⟩,⟨(R u101 Z2729 101),Z6915,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z586 u4 4),Z3690,(R (R Z7792 u52 52) u116 116),(R Z586 u4 4)⟩,⟨(R u8 Z1217 8),Z5057,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2032,Z5852,Z2032,Z2032⟩,⟨Z2873,Z7030,Z2873,Z2873⟩⟩,⟨⟨(R u94 Z717 94),Z3875,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨(R u108 Z2272 108),Z6188,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7163 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3281,(R (R Z7407 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z911,Z4356,Z911,Z911⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨Z2477,(R Z6605 u104 104),Z2477,Z2477⟩⟩,⟨⟨(R u8 Z373 8),Z3512,Z7646,(R u8 Z373 8)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4604,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1891 101),Z5704,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2768,Z6941,Z2768,Z2768⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3743,(R (R Z7851 u52 52) u116 116),(R u108 (R u68 Z609 68) 108)⟩,⟨(R Z1248 u72 72),Z5087,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2142,Z6040,Z2142,Z2142⟩,⟨(R (R Z2911 u104 104) u116 116),Z7054,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z758,Z4072,Z758,Z758⟩,⟨(R u91 Z1427 91),Z5221,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),Z6276,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3110 57),Z7196,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3303,Z7452,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z945 27),Z4420,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u94 Z1644 94),Z5490,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2561,Z6664,Z2561,Z2561⟩⟩,⟨⟨Z480,Z3574,(R (R Z7674 u52 52) u116 116),Z480⟩,⟨(R Z1169 u21 21),Z4664,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1912 37),Z5760,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2803,Z6973,Z2803,Z2803⟩⟩,⟨⟨(R Z669 u69 69),Z3787,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1330 u30 30),Z5112,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2193 u44 44),(R (R Z6088 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2939 121),Z7080,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4136,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u85 Z1493 85),Z5313,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2374,(R (R Z6333 u52 52) u116 116),Z2374,Z2374⟩,⟨(R Z3183 u30 30),Z7235,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3337,(R (R Z7479 u52 52) u116 116),(R u68 Z191 68)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4484,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1726,Z5529,Z1726,Z1726⟩,⟨Z2594,Z6895,Z2594,Z2594⟩⟩,⟨⟨Z511,Z3619,(R Z7745 u104 104),Z511⟩,⟨(R u85 Z1190 85),Z4717,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1969 37),Z5812,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2839,Z7003,Z2839,Z2839⟩⟩,⟨⟨Z698,Z3835,Z698,Z698⟩,⟨(R u27 Z1377 27),Z5155,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2256 108),Z6136,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2955 57),(R Z7129 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4212,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u94 Z1542 94),Z5385,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2407,Z6400,Z2407,Z2407⟩,⟨Z3219,(R (R Z7288 u52 52) u116 116),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3269,(R Z7372 u104 104),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4304,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1571 27),Z5448,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2451,(R Z6540 u104 104),Z2451,Z2451⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3443,(R Z7541 u104 104),(R (R Z349 u69 69) u72 72)⟩,⟨Z1108,Z4564,Z1108,Z1108⟩,⟨Z1818,Z5648,Z1818,Z1818⟩,⟨(R u101 Z2738 101),Z6922,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3706,(R Z7806 u104 104),(R (R Z590 u4 4) u44 44)⟩,⟨(R u8 Z1221 8),Z5070,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u121 Z2100 121),Z5866,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2881 u52 52),Z7034,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z728,Z3879,Z728,Z728⟩,⟨(R u27 Z1398 27),Z5190,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2278 37),(R Z6204 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7169 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3288,Z7428,(R u68 (R u65 Z63 65) 68)⟩,⟨Z922,Z4372,Z922,Z922⟩,⟨(R Z1628 u30 30),Z5473,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u57 Z2490 57),(R Z6612 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u1 Z415 1),Z3536,Z7650,(R u1 Z415 1)⟩,⟨Z1133,Z4620,Z1133,Z1133⟩,⟨(R u101 Z1896 101),Z5716,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2776,Z6945,Z2776,Z2776⟩⟩,⟨⟨Z630,Z3750,Z630,Z630⟩,⟨(R Z1252 u72 72),Z5093,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2150,Z6048,Z2150,Z2150⟩,⟨(R u57 Z2924 57),Z7062,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z764,Z4088,Z764,Z764⟩,⟨Z1446,Z5278,Z1446,Z1446⟩,⟨Z2342,Z6302,Z2342,Z2342⟩,⟨(R u121 Z3132 121),Z7201,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3309,Z7458,(R u65 Z126 65)⟩,⟨(R u91 Z970 91),Z4436,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,Z5495,Z1649,Z1649⟩,⟨Z2574,(R (R Z6696 u52 52) u116 116),Z2574,Z2574⟩⟩,⟨⟨Z485,Z3579,(R (R Z7682 u52 52) u116 116),Z485⟩,⟨(R u85 Z1176 85),Z4677,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1936 101),Z5775,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2811,(R (R Z6978 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨Z673,Z3813,Z673,Z673⟩,⟨Z1347,Z5129,Z1347,Z1347⟩,⟨(R u108 Z2198 108),Z6096,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2943 121),(R Z7087 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z783,Z4152,Z783,Z783⟩,⟨(R u94 Z1530 94),Z5323,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2379,Z6340,Z2379,Z2379⟩,⟨(R u94 Z3193 94),(R Z7257 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3375,(R (R Z7484 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u68 Z1021 68),Z4500,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1737,Z5550,Z1737,Z1737⟩,⟨Z2632,Z6899,Z2632,Z2632⟩⟩,⟨⟨(R u27 Z531 27),Z3635,Z7756,(R u27 Z531 27)⟩,⟨Z1202,Z4732,Z1202,Z1202⟩,⟨(R u37 Z1973 37),Z5816,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2854,(R Z7011 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u94 Z703 94),Z3854,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1381 91),Z5161,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2260 108),Z6148,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2975 121),(R Z7137 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z807,Z4231,Z807,Z807⟩,⟨(R u94 Z1546 94),Z5389,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2427,Z6458,Z2427,Z2427⟩,⟨Z3234,(R (R Z7303 u52 52) u116 116),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3273,Z7385,(R u65 Z27 65)⟩,⟨Z888,Z4320,Z888,Z888⟩,⟨(R u91 Z1585 91),Z5453,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2461 u44 44),Z6558,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R u8 Z356 8),Z3456,(R (R Z7553 u52 52) u116 116),(R u8 Z356 8)⟩,⟨(R Z1121 u30 30),Z4580,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5677,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6928 u52 52) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u68 Z596 68),Z3713,(R (R (R Z7812 u52 52) u104 104) u116 116),(R u68 Z596 68)⟩,⟨Z1231,Z5074,Z1231,Z1231⟩,⟨Z2122,Z5871,Z2122,Z2122⟩,⟨Z2889,Z7039,Z2889,Z2889⟩⟩,⟨⟨Z747,Z3883,Z747,Z747⟩,⟨(R u27 Z1403 27),Z5205,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),Z6236,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7180 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3295,Z7432,(R u65 Z67 65)⟩,⟨Z930,Z4388,Z930,Z930⟩,⟨(R Z1632 u30 30),Z5478,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u121 Z2523 121),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u65 Z443 65),Z3550,(R (R Z7656 u52 52) u116 116),(R u65 Z443 65)⟩,⟨Z1137,Z4636,Z1137,Z1137⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5737,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2781,(R Z6951 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z643,Z3757,Z643,Z643⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5098,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2157 108),Z6065,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2931 121),Z7070,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z771,Z4104,Z771,Z771⟩,⟨(R Z1470 u30 30),Z5294,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2350,Z6314,Z2350,Z2350⟩,⟨(R u121 Z3144 121),(R (R Z7211 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3313,(R (R (R Z7464 u52 52) u104 104) u116 116),(R u68 Z175 68)⟩,⟨(R u91 Z979 91),Z4452,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1657,Z5501,Z1657,Z1657⟩,⟨Z2586,Z6884,Z2586,Z2586⟩⟩,⟨⟨Z499,Z3594,Z7687,Z499⟩,⟨Z1181,Z4688,Z1181,Z1181⟩,⟨(R u101 Z1940 101),Z5788,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2819,(R Z6993 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z680,Z3820,Z680,Z680⟩,⟨Z1357,Z5137,Z1357,Z1357⟩,⟨(R u108 Z2205 108),Z6110,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2947 57),Z7108,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z787,Z4168,Z787,Z787⟩,⟨(R u94 Z1534 94),Z5331,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2385,Z6362,Z2385,Z2385⟩,⟨(R u94 Z3199 94),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨Z272,Z3382,(R Z7504 u104 104),Z272⟩,⟨(R Z1037 u116 116),Z4516,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1763,Z5568,Z1763,Z1763⟩,⟨(R Z2644 u116 116),Z6903,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3642,(R (R Z7765 u52 52) u116 116),(R u91 Z548 91)⟩,⟨(R u8 Z1207 8),Z4980,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1997 101),Z5839,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2858,(R Z7015 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z708,Z3861,Z708,Z708⟩,⟨(R u91 Z1385 91),Z5170,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2264 108),(R (R Z6156 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2979 121),(R Z7147 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z815,Z4244,Z815,Z815⟩,⟨(R u94 Z1550 94),Z5416,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2432,(R Z6464 u104 104),Z2432,Z2432⟩,⟨Z3246,Z7333,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3277,Z7401,(R (R u65 Z34 65) u69 69)⟩,⟨Z901,Z4340,Z901,Z901⟩,⟨(R u91 Z1592 91),Z5464,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2468 108),(R Z6570 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u8 Z363 8),Z3495,(R (R Z7562 u52 52) u116 116),(R u8 Z363 8)⟩,⟨(R u85 Z1125 85),Z4588,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1885 37),Z5699,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2760,Z6936,Z2760,Z2760⟩⟩,⟨⟨(R u108 Z604 108),Z3719,(R (R Z7837 u52 52) u116 116),(R u108 Z604 108)⟩,⟨Z1238,Z5083,Z1238,Z1238⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R Z2907 u116 116),Z7047,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z753,Z4052,Z753,Z753⟩,⟨(R u91 Z1423 91),Z5215,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),(R Z6261 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u108 Z3097 108),Z7190,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3299,Z7448,(R u65 Z71 65)⟩,⟨Z934,Z4404,Z934,Z934⟩,⟨Z1640,Z5485,Z1640,Z1640⟩,⟨Z2547,(R Z6624 u104 104),Z2547,Z2547⟩⟩,⟨⟨Z471,Z3568,(R (R (R Z7663 u52 52) u104 104) u116 116),Z471⟩,⟨(R u94 Z1141 94),Z4652,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1908 37),Z5749,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2797,Z6956,Z2797,Z2797⟩⟩,⟨⟨Z656,Z3764,Z656,Z656⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5103,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2162,(R Z6072 u104 104),Z2162,Z2162⟩,⟨(R u121 Z2935 121),Z7076,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z775,Z4120,Z775,Z775⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5307,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2362,(R Z6320 u104 104),Z2362,Z2362⟩,⟨Z3172,(R Z7230 u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3317,Z7474,(R u68 Z187 68)⟩,⟨Z989,Z4468,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5506,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2590 u116 116),Z6889,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z507,Z3614,Z7738,Z507⟩,⟨(R u85 Z1186 85),Z4704,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1959 37),Z5805,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2830,Z6998,Z2830,Z2830⟩⟩,⟨⟨Z689,Z3828,Z689,Z689⟩,⟨(R u27 Z1368 27),Z5148,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2252 108),Z6122,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2951 57),Z7113,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u8 Z792 8),Z4184,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1538 94),Z5360,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2401,(R Z6372 u104 104),Z2401,Z2401⟩,⟨(R u94 Z3204 94),(R (R Z7279 u52 52) u116 116),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3415,Z7510,(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1079 85),Z4532,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1788,Z5579,Z1788,Z1788⟩,⟨(R u37 Z2703 37),Z6911,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3666,(R (R Z7783 u52 52) u116 116),(R u91 Z557 91)⟩,⟨Z1212,Z5038,Z1212,Z1212⟩,⟨(R Z2009 u104 104),Z5848,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2863,Z7026,Z2863,Z2863⟩⟩,⟨⟨Z712,Z3866,Z712,Z712⟩,⟨(R u91 Z1390 91),Z5177,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2268 108),Z6168,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2998,(R Z7151 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z824 u72 72),Z4264,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1554 27),Z5427,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2437,(R (R Z6477 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3260,(R (R Z7339 u52 52) u116 116),Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3266,Z7364,(R u1 Z18 1)⟩,⟨(R Z829 u72 72),Z4288,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1565 27),Z5444,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2445,Z6488,Z2445,Z2445⟩⟩,⟨⟨Z326,Z3437,Z7528,Z326⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4552,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1814,Z5616,Z1814,Z1814⟩,⟨(R u101 Z2732 101),Z6916,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3691,(R Z7803 u104 104),(R (R Z587 u4 4) u44 44)⟩,⟨(R u8 Z1218 8),Z5065,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u57 Z2067 57),Z5857,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2874,(R (R Z7031 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨Z719,Z3876,Z719,Z719⟩,⟨(R u27 Z1395 27),Z5187,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2273 108),Z6194,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7165,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3282,Z7424,(R u1 Z44 1)⟩,⟨Z913,Z4360,Z913,Z913⟩,⟨Z1624,Z5470,Z1624,Z1624⟩,⟨(R u108 Z2480 108),(R Z6608 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3515,Z7647,(R u8 (R Z374 u4 4) 8)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4608,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 Z1892 101),Z5705,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2771,(R (R Z6942 u52 52) u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3745,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1249,Z5088,Z1249,Z1249⟩,⟨(R u108 Z2144 108),Z6042,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2915 57),Z7056,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z759,Z4076,Z759,Z759⟩,⟨(R u91 Z1428 91),Z5233,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2325,Z6294,Z2325,Z2325⟩,⟨(R u57 Z3112 57),(R (R Z7198 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3304,(R Z7453 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z954 27),Z4424,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u94 Z1646 94),Z5491,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2563 u52 52),(R (R Z6676 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z481,Z3575,Z7675,Z481⟩,⟨(R Z1170 u21 21),Z4668,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1913 37),Z5767,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2804,(R Z6974 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R Z670 u69 69),Z3789,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1331,Z5113,Z1331,Z1331⟩,⟨(R Z2194 u44 44),Z6090,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2940 121),Z7081,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z780,Z4140,Z780,Z780⟩,⟨(R u94 Z1527 94),Z5315,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2376,(R (R Z6334 u52 52) u116 116),Z2376,Z2376⟩,⟨(R Z3184 u30 30),(R Z7249 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3339,Z7480,(R (R u68 Z192 68) u72 72)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4488,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1733,Z5530,Z1733,Z1733⟩,⟨Z2613,Z6896,Z2613,Z2613⟩⟩,⟨⟨Z512,Z3620,(R Z7746 u104 104),Z512⟩,⟨Z1193,Z4720,Z1193,Z1193⟩,⟨(R u37 Z1970 37),Z5813,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2841,Z7004,Z2841,Z2841⟩⟩,⟨⟨Z699,Z3837,Z699,Z699⟩,⟨(R u91 Z1378 91),Z5156,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2257 108),(R Z6137 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2956 57),Z7131,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z800,Z4216,Z800,Z800⟩,⟨(R u94 Z1543 94),Z5386,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2414,Z6454,Z2414,Z2414⟩,⟨Z3231,Z7292,Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3270,(R (R (R Z7373 u52 52) u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4308,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1572 27),Z5450,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2455,Z6550,Z2455,Z2455⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3445,(R (R (R Z7542 u52 52) u104 104) u116 116),(R (R Z350 u69 69) u72 72)⟩,⟨Z1111,Z4568,Z1111,Z1111⟩,⟨Z1819,Z5649,Z1819,Z1819⟩,⟨(R u101 Z2740 101),(R Z6924 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3707,(R (R (R Z7808 u52 52) u104 104) u116 116),(R (R Z591 u4 4) u44 44)⟩,⟨Z1223,Z5071,Z1223,Z1223⟩,⟨(R u121 Z2106 121),Z5868,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2884 u52 52),Z7036,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z733,Z3880,Z733,Z733⟩,⟨(R u27 Z1399 27),Z5191,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),(R (R Z6218 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3052,Z7173,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3291,Z7429,(R u68 (R u65 Z64 65) 68)⟩,⟨Z924,Z4376,Z924,Z924⟩,⟨(R Z1629 u30 30),Z5474,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u57 Z2493 57),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u65 Z434 65),Z3539,(R Z7652 u104 104),(R u65 Z434 65)⟩,⟨Z1134,Z4624,Z1134,Z1134⟩,⟨(R u101 Z1898 101),Z5734,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2777,Z6947,Z2777,Z2777⟩⟩,⟨⟨Z639,Z3752,Z639,Z639⟩,⟨(R Z1253 u72 72),Z5095,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2154 108),Z6054,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2928 57),(R (R Z7064 u52 52) u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z765,Z4092,Z765,Z765⟩,⟨Z1447,Z5281,Z1447,Z1447⟩,⟨Z2345,Z6304,Z2345,Z2345⟩,⟨(R u121 Z3138 121),Z7203,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3310,Z7459,(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z4440,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,Z5496,Z1650,Z1650⟩,⟨Z2577,Z6702,Z2577,Z2577⟩⟩,⟨⟨Z488,Z3589,(R (R Z7683 u52 52) u116 116),Z488⟩,⟨(R u85 Z1177 85),Z4679,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1937 101),Z5778,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2813,Z6979,Z2813,Z2813⟩⟩,⟨⟨Z675,Z3814,Z675,Z675⟩,⟨(R u94 Z1350 94),Z5134,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2200 108),Z6098,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2944 121),Z7089,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z784,Z4156,Z784,Z784⟩,⟨(R u94 Z1531 94),Z5324,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2380,Z6344,Z2380,Z2380⟩,⟨(R u94 Z3194 94),(R (R Z7261 u52 52) u116 116),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3376,(R (R Z7485 u52 52) u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u68 Z1027 68),Z4504,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1760,Z5552,Z1760,Z1760⟩,⟨Z2639,Z6900,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z541 91),Z3637,(R (R Z7759 u52 52) u116 116),(R u91 Z541 91)⟩,⟨(R u8 Z1204 8),Z4910,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1974 37),Z5819,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2855,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u94 Z705 94),Z3858,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1382 91),Z5162,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2261 108),Z6152,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2976 121),Z7140,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z809,Z4232,Z809,Z809⟩,⟨(R u94 Z1547 94),Z5401,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2429,Z6460,Z2429,Z2429⟩,⟨Z3239,Z7310,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3274,(R (R Z7392 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z894,Z4324,Z894,Z894⟩,⟨(R u91 Z1586 91),Z5454,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2462 108),Z6560,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u8 Z357 8),Z3465,Z7554,(R u8 Z357 8)⟩,⟨(R u85 Z1122 85),Z4584,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5678,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2753,Z6929,Z2753,Z2753⟩⟩,⟨⟨(R u108 Z598 108),Z3715,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u108 Z598 108)⟩,⟨Z1232,Z5076,Z1232,Z1232⟩,⟨Z2124,Z5872,Z2124,Z2124⟩,⟨Z2894,Z7041,Z2894,Z2894⟩⟩,⟨⟨Z749,Z3885,Z749,Z749⟩,⟨(R u27 Z1404 27),Z5206,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),Z6245,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7182,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3296,Z7444,(R u65 Z68 65)⟩,⟨Z931,Z4392,Z931,Z931⟩,⟨(R u94 Z1634 94),Z5479,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2529 121),(R Z6618 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3563,Z7657,(R u65 Z447 65)⟩,⟨(R u94 Z1138 94),Z4640,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1905,Z5739,Z1905,Z1905⟩,⟨Z2790,Z6953,Z2790,Z2790⟩⟩,⟨⟨Z644,Z3758,Z644,Z644⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5099,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2158 108),(R Z6069 u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2932 121),Z7072,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z772,Z4108,Z772,Z772⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5296,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2351,Z6316,Z2351,Z2351⟩,⟨Z3155,Z7212,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3314,(R Z7465 u104 104),(R u68 Z181 68)⟩,⟨(R u91 Z980 91),Z4456,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5503,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2587,Z6885,Z2587,Z2587⟩⟩,⟨⟨Z501,Z3595,(R Z7733 u104 104),Z501⟩,⟨Z1182,Z4692,Z1182,Z1182⟩,⟨(R u101 Z1941 101),Z5796,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2824,Z6995,Z2824,Z2824⟩⟩,⟨⟨Z682,Z3822,Z682,Z682⟩,⟨(R u27 Z1363 27),Z5139,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2222,Z6112,Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z7109,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u8 Z788 8),Z4172,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1535 94),Z5338,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2388,Z6364,Z2388,Z2388⟩,⟨(R u94 Z3200 94),(R Z7269 u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3384,Z7506,(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1069 85),Z4520,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨(R Z2645 u116 116),Z6905,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3661,(R Z7771 u104 104),(R u91 Z550 91)⟩,⟨Z1208,Z5003,Z1208,Z1208⟩,⟨(R u101 Z1998 101),Z5841,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2859,Z7022,Z2859,Z2859⟩⟩,⟨⟨(R u94 Z709 94),Z3862,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1387 91),Z5171,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2265 108),Z6158,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2980 121),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z816,Z4248,Z816,Z816⟩,⟨(R u94 Z1551 94),Z5417,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2433,Z6472,Z2433,Z2433⟩,⟨Z3257,Z7334,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3278,Z7402,(R u1 Z40 1)⟩,⟨Z906,Z4344,Z906,Z906⟩,⟨(R u91 Z1596 91),Z5466,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2471,(R (R Z6586 u52 52) u116 116),Z2471,Z2471⟩⟩,⟨⟨(R u8 Z367 8),Z3508,(R (R Z7563 u52 52) u116 116),(R u8 Z367 8)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z4592,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u37 Z1888 37),Z5700,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2762,Z6937,Z2762,Z2762⟩⟩,⟨⟨(R u68 Z605 68),Z3722,(R (R Z7839 u52 52) u116 116),(R u68 Z605 68)⟩,⟨Z1240,Z5084,Z1240,Z1240⟩,⟨(R Z2138 u44 44),Z6032,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7049 u52 52) u116 116),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z754,Z4056,Z754,Z754⟩,⟨(R u91 Z1424 91),Z5218,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),(R Z6262 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3100 u116 116),Z7192,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨Z88,Z3300,(R (R Z7449 u52 52) u116 116),Z88⟩,⟨Z935,Z4408,Z935,Z935⟩,⟨Z1641,Z5486,Z1641,Z1641⟩,⟨Z2548,(R Z6628 u104 104),Z2548,Z2548⟩⟩,⟨⟨Z472,Z3569,(R Z7664 u104 104),Z472⟩,⟨Z1148,Z4656,Z1148,Z1148⟩,⟨(R u37 Z1909 37),Z5750,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2800,Z6957,Z2800,Z2800⟩⟩,⟨⟨(R Z665 u69 69),Z3780,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5106,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2168,Z6080,Z2168,Z2168⟩,⟨(R u121 Z2936 121),Z7077,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z776,Z4124,Z776,Z776⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5308,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2367,Z6326,Z2367,Z2367⟩,⟨(R Z3180 u30 30),Z7232,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3321,(R (R Z7475 u52 52) u116 116),(R (R u68 Z188 68) u72 72)⟩,⟨(R Z1010 u4 4),Z4472,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5507,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2591 u116 116),Z6891,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z508,Z3615,(R Z7742 u104 104),Z508⟩,⟨(R u85 Z1187 85),Z4708,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1960 37),Z5808,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2831,Z6999,Z2831,Z2831⟩⟩,⟨⟨(R Z692 u30 30),Z3829,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u27 Z1371 27),Z5150,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2253 108),Z6124,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2952 57),(R (R Z7114 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4188,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1539 94),Z5361,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2403,Z6380,Z2403,Z2403⟩,⟨Z3205,Z7280,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3417,(R Z7523 u104 104),(R Z298 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4536,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1791,Z5583,Z1791,Z1791⟩,⟨(R u37 Z2706 37),Z6912,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3668,(R (R Z7787 u52 52) u116 116),(R u91 Z558 91)⟩,⟨(R u8 Z1213 8),Z5043,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2029 8),Z5849,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2867,(R (R Z7027 u52 52) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R u94 Z713 94),Z3868,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1391 91),Z5179,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2269 108),Z6172,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7158,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4272,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1558 27),Z5428,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2438,(R (R Z6478 u52 52) u116 116),Z2438,Z2438⟩,⟨Z3262,Z7340,Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3267,(R (R Z7366 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z830,Z4292,Z830,Z830⟩,⟨(R u27 Z1566 27),Z5445,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2449,Z6534,Z2449,Z2449⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3439,(R (R Z7535 u52 52) u116 116),(R (R Z347 u69 69) u72 72)⟩,⟨Z1095,Z4556,Z1095,Z1095⟩,⟨Z1815,Z5634,Z1815,Z1815⟩,⟨(R u101 Z2734 101),Z6917,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z588 u44 44),Z3694,(R (R (R Z7804 u52 52) u104 104) u116 116),(R Z588 u44 44)⟩,⟨Z1219,Z5066,Z1219,Z1219⟩,⟨Z2086,Z5858,Z2086,Z2086⟩,⟨Z2875,(R (R Z7032 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z724,Z3877,Z724,Z724⟩,⟨(R u27 Z1396 27),Z5188,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2274 108),Z6196,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7167 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3283,Z7425,(R u1 Z45 1)⟩,⟨Z918,Z4364,Z918,Z918⟩,⟨Z1626,Z5471,Z1626,Z1626⟩,⟨(R Z2485 u104 104),(R Z6609 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z406,Z3530,(R (R Z7648 u52 52) u116 116),Z406⟩,⟨(R u85 Z1131 85),Z4612,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1894 101),Z5706,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2774,Z6943,Z2774,Z2774⟩⟩,⟨⟨Z618,Z3746,Z618,Z618⟩,⟨(R Z1250 u72 72),Z5090,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2145 108),Z6044,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2917 57),Z7058,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z760,Z4080,Z760,Z760⟩,⟨(R u91 Z1429 91),Z5270,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,Z6296,Z2329,Z2329⟩,⟨(R u57 Z3116 57),Z7199,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3307,Z7455,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z964 91),Z4428,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u94 Z1647 94),Z5492,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2565 u52 52),(R (R Z6692 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z483,Z3577,(R (R Z7678 u52 52) u116 116),Z483⟩,⟨Z1173,Z4672,Z1173,Z1173⟩,⟨(R u37 Z1914 37),Z5770,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2805,Z6976,Z2805,Z2805⟩⟩,⟨⟨Z671,Z3792,Z671,Z671⟩,⟨(R u94 Z1344 94),Z5114,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2195 u44 44),Z6092,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2941 121),Z7083,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z781,Z4144,Z781,Z781⟩,⟨(R u94 Z1528 94),Z5318,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2377,(R (R Z6336 u52 52) u116 116),Z2377,Z2377⟩,⟨(R u94 Z3188 94),Z7251,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3341,Z7481,(R (R u68 Z193 68) u72 72)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4492,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1734,Z5538,Z1734,Z1734⟩,⟨(R Z2616 u52 52),(R (R Z6897 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3632,(R Z7747 u104 104),(R u27 Z518 27)⟩,⟨Z1199,Z4724,Z1199,Z1199⟩,⟨(R u37 Z1971 37),Z5814,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2850,(R (R Z7005 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u94 Z700 94),Z3840,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1379 91),Z5158,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2258 108),(R Z6138 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2973 121),(R (R Z7133 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z804,Z4220,Z804,Z804⟩,⟨(R u94 Z1544 94),Z5387,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2415,Z6456,Z2415,Z2415⟩,⟨Z3232,Z7298,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3271,(R Z7374 u104 104),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4312,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1580 91),Z5451,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2458 u44 44),(R (R Z6554 u52 52) u116 116),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R Z352 u69 69),Z3446,(R Z7543 u104 104),(R Z352 u69 69)⟩,⟨Z1114,Z4572,Z1114,Z1114⟩,⟨(R u108 Z1846 108),Z5671,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6926,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u68 Z593 68),Z3708,(R Z7809 u104 104),(R u68 Z593 68)⟩,⟨Z1228,Z5072,Z1228,Z1228⟩,⟨Z2112,Z5869,Z2112,Z2112⟩,⟨(R Z2885 u52 52),Z7037,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z739,Z3881,Z739,Z739⟩,⟨(R u27 Z1400 27),Z5192,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2290 37),(R (R Z6220 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7178,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3292,(R (R Z7430 u52 52) u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z925,Z4380,Z925,Z925⟩,⟨(R Z1630 u30 30),Z5475,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u121 Z2516 121),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z437 65),Z3540,Z7654,(R u65 Z437 65)⟩,⟨(R u94 Z1135 94),Z4628,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z1899 101),Z5735,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2779,Z6949,Z2779,Z2779⟩⟩,⟨⟨Z640,Z3754,Z640,Z640⟩,⟨Z1254,Z5096,Z1254,Z1254⟩,⟨(R u108 Z2155 108),Z6056,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2929 57),Z7067,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,⟨(R (R Z1468 u21 21) u30 30),Z5282,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2346,Z6310,Z2346,Z2346⟩,⟨(R u121 Z3142 121),Z7205,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3311,(R Z7462 u104 104),(R u65 Z129 65)⟩,⟨(R u91 Z973 91),Z4444,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1651,Z5497,Z1651,Z1651⟩,⟨Z2584,Z6710,Z2584,Z2584⟩⟩,⟨⟨Z492,Z3591,(R (R Z7684 u52 52) u116 116),Z492⟩,⟨(R u85 Z1178 85),Z4680,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1938 101),Z5782,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2815,Z6980,Z2815,Z2815⟩⟩,⟨⟨Z676,Z3816,Z676,Z676⟩,⟨(R u94 Z1351 94),Z5135,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2201 108),Z6100,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2945 121),(R (R Z7091 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4160,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1532 94),Z5325,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2381,Z6346,Z2381,Z2381⟩,⟨(R u94 Z3197 94),(R Z7266 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨Z247,Z3378,Z7486,Z247⟩,⟨(R u68 Z1029 68),Z4508,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1761,Z5556,Z1761,Z1761⟩,⟨(R Z2641 u116 116),Z6901,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3639,(R (R Z7763 u52 52) u116 116),(R u91 Z544 91)⟩,⟨Z1205,Z4960,Z1205,Z1205⟩,⟨(R u101 Z1995 101),Z5829,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2856,(R Z7013 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z706,Z3859,Z706,Z706⟩,⟨(R u91 Z1383 91),Z5163,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2262 108),(R (R Z6153 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2977 121),(R (R Z7141 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z810,Z4236,Z810,Z810⟩,⟨(R u94 Z1548 94),Z5410,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2430,(R Z6461 u104 104),Z2430,Z2430⟩,⟨Z3240,(R Z7312 u104 104),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3275,Z7397,(R u65 Z32 65)⟩,⟨Z896,Z4328,Z896,Z896⟩,⟨(R u91 Z1590 91),Z5458,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2465,Z6562,Z2465,Z2465⟩⟩,⟨⟨(R u8 Z361 8),Z3471,(R (R Z7557 u52 52) u116 116),(R u8 Z361 8)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4585,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u37 Z1876 37),Z5679,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2755,Z6932,Z2755,Z2755⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3716,(R (R (R Z7814 u52 52) u104 104) u116 116),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1234,Z5079,Z1234,Z1234⟩,⟨Z2134,(R Z5922 u104 104),Z2134,Z2134⟩,⟨Z2900,Z7043,Z2900,Z2900⟩⟩,⟨⟨Z751,Z3886,Z751,Z751⟩,⟨(R u91 Z1421 91),Z5213,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),Z6248,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u108 Z3090 108),(R (R Z7184 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3297,(R Z7445 u104 104),(R u65 Z69 65)⟩,⟨Z932,Z4396,Z932,Z932⟩,⟨(R u94 Z1635 94),Z5480,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2537,(R Z6620 u104 104),Z2537,Z2537⟩⟩,⟨⟨Z455,Z3564,(R Z7661 u104 104),Z455⟩,⟨(R u94 Z1139 94),Z4644,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1906 37),Z5747,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2792,Z6954,Z2792,Z2792⟩⟩,⟨⟨Z645,Z3762,Z645,Z645⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5100,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2159 108),(R Z6070 u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2933 121),Z7073,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z773,Z4112,Z773,Z773⟩,⟨(R u94 Z1476 94),Z5299,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2353,(R Z6317 u104 104),Z2353,Z2353⟩,⟨Z3158,Z7228,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3315,(R Z7466 u104 104),(R u68 Z182 68)⟩,⟨(R u91 Z982 91),Z4460,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5504,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2588 u116 116),Z6886,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z504,Z3596,Z7735,Z504⟩,⟨Z1183,Z4696,Z1183,Z1183⟩,⟨(R Z1957 u104 104),Z5798,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2827,Z6996,Z2827,Z2827⟩⟩,⟨⟨Z684,Z3823,Z684,Z684⟩,⟨(R u27 Z1364 27),Z5144,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2250 108),Z6114,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2949 57),(R Z7110 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z789,Z4176,Z789,Z789⟩,⟨(R u94 Z1536 94),Z5354,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2389,(R Z6369 u104 104),Z2389,Z2389⟩,⟨(R u94 Z3202 94),(R Z7270 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3390,Z7507,(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1070 85),Z4524,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1773,Z5573,Z1773,Z1773⟩,⟨Z2646,Z6907,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z554 91),Z3663,(R (R (R Z7772 u52 52) u104 104) u116 116),(R u91 Z554 91)⟩,⟨(R u8 Z1209 8),Z5017,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1999 101),Z5843,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2861,(R (R Z7023 u52 52) u116 116),Z2861,Z2861⟩⟩,⟨⟨Z710,Z3863,Z710,Z710⟩,⟨(R u91 Z1388 91),Z5172,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2266 108),Z6160,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2981 121),(R Z7149 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z819,Z4252,Z819,Z819⟩,⟨(R u94 Z1552 94),Z5420,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2434,Z6473,Z2434,Z2434⟩,⟨Z3258,(R Z7335 u104 104),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3279,(R Z7403 u104 104),(R u1 Z41 1)⟩,⟨Z907,Z4348,Z907,Z907⟩,⟨(R u91 Z1597 91),Z5467,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2473 108),(R (R Z6588 u52 52) u116 116),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u8 Z368 8),Z3509,Z7643,(R u8 Z368 8)⟩,⟨(R u85 Z1127 85),Z4596,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1889 101),Z5702,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2764,(R Z6938 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3724,(R (R Z7843 u52 52) u116 116),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1242,Z5085,Z1242,Z1242⟩,⟨(R Z2140 u44 44),Z6036,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2909 u104 104),Z7052,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z755,Z4064,Z755,Z755⟩,⟨(R u91 Z1425 91),Z5219,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),(R Z6264 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3105,Z7193,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3301,Z7450,(R u1 Z101 1)⟩,⟨Z936,Z4412,Z936,Z936⟩,⟨Z1642,Z5487,Z1642,Z1642⟩,⟨Z2551,(R (R Z6658 u52 52) u116 116),Z2551,Z2551⟩⟩,⟨⟨Z475,Z3570,(R Z7665 u104 104),Z475⟩,⟨Z1155,Z4657,Z1155,Z1155⟩,⟨(R u37 Z1910 37),Z5751,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2801,Z6958,Z2801,Z2801⟩⟩,⟨⟨(R Z666 u69 69),Z3784,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1307,Z5109,Z1307,Z1307⟩,⟨Z2170,Z6084,Z2170,Z2170⟩,⟨(R u121 Z2937 121),(R (R Z7078 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z777,Z4128,Z777,Z777⟩,⟨(R u94 Z1483 94),Z5309,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2368,Z6328,Z2368,Z2368⟩,⟨(R Z3181 u30 30),Z7233,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3327,Z7476,(R (R u68 Z189 68) u72 72)⟩,⟨(R Z1011 u52 52),Z4476,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5508,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2592,Z6892,Z2592,Z2592⟩⟩,⟨⟨Z509,Z3616,(R Z7743 u104 104),Z509⟩,⟨(R u85 Z1188 85),Z4712,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1961 37),Z5809,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2837,Z7000,Z2837,Z2837⟩⟩,⟨⟨(R Z694 u30 30),Z3830,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u27 Z1372 27),Z5151,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2254 108),Z6130,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2953 57),Z7115,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4204,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u94 Z1540 94),Z5381,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2404,(R (R Z6386 u52 52) u116 116),Z2404,Z2404⟩,⟨Z3211,Z7282,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z300,Z3432,Z7525,Z300⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4540,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1799,Z5584,Z1799,Z1799⟩,⟨(R u37 Z2712 37),(R (R Z6913 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z560,Z3670,Z7789,Z560⟩,⟨Z1214,Z5052,Z1214,Z1214⟩,⟨(R u8 Z2030 8),Z5850,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2868,Z7028,Z2868,Z2868⟩⟩,⟨⟨(R u94 Z714 94),Z3873,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1392 91),Z5181,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2270 108),Z6174,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7159 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z826,Z4276,Z826,Z826⟩,⟨(R u27 Z1559 27),Z5429,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2439,(R (R Z6480 u52 52) u116 116),Z2439,Z2439⟩,⟨Z3263,(R Z7354 u104 104),Z3263,Z3263⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36300 ok36300)
