import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s30252 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 1026937276360065108) (lf 6912598055) (lf 6912598055)) (node (lf 56630687899719) (lf 999897535378866224) (lf 56630687899719) (lf 56630687899719)) (node (lf 110016824881924623630434348) (lf 7231916400593078714404) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 149538950479904) (lf 3211615) (lf 149538950479904) (lf 149538950479904)) (node (lf 1433767) (lf 9297969746852769595420) (lf 1433767) (lf 1433767)) (node (lf 1744981) (lf 8117261023746805940236) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 1062957271447273532) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957988797898440714) (lf 1116999920173121560) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516135) (lf 8855446063959214129210) (lf 516135) (lf 516135)) (node (lf 53332555767837) (lf 8707863078881247084556) (lf 53332555767837) (lf 53332555767837)) (lf 70926889607277)) (node (node (lf 12819095707) (lf 1080971124496269356) (lf 12819095707) (lf 12819095707)) (node (lf 95509714816837451367415836) (lf 1112518859728715788) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6913040483) (lf 792718202181648410) (lf 6913040483) (lf 6913040483)) (lf 141304358904033))) (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 1117015865977405536) (lf 11879653541) (lf 11879653541)) (node (lf 1794253) (lf 140749501890620) (lf 1794253) (lf 1794253)) (node (lf 62129856929895) (lf 8191237164420267802660) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83418980732527781374738436) (lf 3195245) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477609) (lf 9372026939125384740892) (lf 4362477609) (lf 4362477609)) (node (lf 14295802005) (lf 738667308729532428) (lf 14295802005) (lf 14295802005)) (node (lf 8389566565) (lf 999906875724660804) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944730714125) (lf 1026927927893983260) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361316282518) (lf 9372062987713613070400) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 720657309608706068) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224653533)) (node (node (lf 4362346521) (lf 1144021519413788718) (lf 4362346521) (lf 4362346521)) (node (lf 17114341567) (lf 806232304564568090) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 1071941381092147226) (lf 15906676933) (lf 15906676933)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350181) (lf 1135043458626453624) (lf 33538393350181) (lf 33538393350181)) (node (lf 7315628109) (lf 122052099571763) (lf 7315628109) (lf 7315628109)) (node (lf 8855513644349823500462) (lf 7305793455477668479024) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838675991) (lf 3375481) (lf 5838675991) (lf 5838675991)) (node (lf 1080961229026328744) (lf 9371756731943835041836) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430150809) (lf 8781442889593360089100) (lf 14430150809) (lf 14430150809)) (node (lf 9298276040562678857908) (lf 1062971565098647632) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85837127663781805736280084) (lf 1008913529518686238) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526441) (lf 9298276037806919712880) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424395685918) (lf 9445525680646158417940) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358887615)) (node (node (lf 8265006124671624773784) (lf 954870335869190202) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288176160) (lf 891811143248035872) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16711999717) (lf 8707655924293503942688) (lf 16711999717) (lf 16711999717)) (lf 3293461))) (node (node (node (lf 94568470126724) (lf 3375445) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318390243469) (lf 6641602571436743295004) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 666609714691473420) (lf 14966972615) (lf 14966972615)) (node (lf 13577380161132323012656) (lf 1071953475720052784) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10268893333) (lf 3506559) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025198314593337380) (lf 7084387492795500675124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 9445615748240659480588) (lf 6241869851) (lf 6241869851)) (lf 2039993)) (node (node (lf 990878240020267148) (lf 1026927928699289640) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 33539064504365) (lf 135799081762828) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010313297) (lf 1153002877057892372) (lf 70925010313297) (lf 70925010313297)) (lf 70927023611969)) (node (node (lf 88255274378863047984037892) (lf 1116999922857476160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 135800692539428) (lf 581699) (lf 581699)) (node (lf 8255299691) (lf 8781532972581023940640) (lf 8255299691) (lf 8255299691)) (lf 3490079)))) (node (node (node (node (lf 155655) (lf 3391797) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 1135023667417153620) (lf 15503581351) (lf 15503581351)) (node (lf 117661570228418) (lf 1071955129416925232) (lf 117661570228418) (lf 117661570228418)) (node (lf 130307900350637) (lf 8191147092427720228900) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 864776895194464284) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509879364) (lf 6051252709085342334988) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023635) (lf 990900775847247932) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776339) (lf 878294296783290396) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564857) (lf 9298113881832055013440) (lf 1564857) (lf 1564857)) (node (lf 105180088500219139439820828) (lf 9445795892225754628108) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 70926889492573)) (node (node (lf 8191210140627843104918) (lf 1144021519279570988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 1153057303689166860) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520101) (lf 8781442897289941483546) (lf 59930162520101) (lf 59930162520101)) (lf 141304224751841))) (node (node (node (lf 2483134469) (lf 3178813) (lf 2483134469) (lf 2483134469)) (node (lf 12416589993) (lf 1035953271707844708) (lf 12416589993) (lf 12416589993)) (node (lf 1925327) (lf 107764152664132) (lf 1925327) (lf 1925327)) (node (lf 69826438324327) (lf 990882084149657636) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516339658901) (lf 3342701) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494649641645491191848) (lf 8855301933377975222302) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 52232641470535) (lf 8117306059743079727116) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564533) (lf 8707854102468317904964) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237069837) (lf 1116999920441557020) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639449) (lf 1080987063388209224) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 8781370836397368541204) (lf 1826911) (lf 1826911)) (lf 1153060609606975708)) (node (node (lf 87046201075363972919820312) (lf 954870335466537012) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819226783) (lf 882803943590625306) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 7305649331493499338784) (lf 134706081079461) (lf 134706081079461)) (lf 3490055))) (node (node (node (lf 11275534468) (lf 3162439) (lf 11275534468) (lf 11275534468)) (node (lf 59927477755949) (lf 9297870665461944008728) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906480325) (lf 129754385449040) (lf 15906480325) (lf 15906480325)) (node (lf 70926084202605) (lf 8707746005082144538672) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671546515) (lf 3473785) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 9298023798844391161900) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 76971183144972) (lf 16711950549) (lf 16711950549)) (node (lf 974935) (lf 1153051255569743952) (lf 974935) (lf 974935))) (node (node (lf 121506840682651) (lf 1116999920575774750) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 135801497608240) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 990873288056471572) (lf 140202699579551) (lf 140202699579551)) (lf 9445881518900173848766)) (node (node (lf 1335331) (lf 1035935129162006586) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 135800424103968) (lf 141300197744817) (lf 141300197744817)) (node (lf 16711999657) (lf 891800691847692320) (lf 16711999657) (lf 16711999657)) (lf 3424537))) (node (node (node (lf 918828892453707908) (lf 3539285) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693858444) (lf 7895981168451274506268) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1827023) (lf 8117234002149041668108) (lf 1827023) (lf 1827023)) (node (lf 16175194289) (lf 8781641067768174051376) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805780629) (lf 878287699444989976) (lf 10805780629) (lf 10805780629)) (node (lf 828761849185206420) (lf 8265006135112823734324) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967087323) (lf 8707754992490189996044) (lf 14967087323) (lf 14967087323)) (lf 8523833451)) (node (node (lf 52231030448159) (lf 1135014319756378152) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570860077) (lf 1112497969007476748) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695200) (lf 720660606801412122) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70926889525345)) (node (node (lf 125905692598437) (lf 117660831105096) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 882803945067020336) (lf 1728707) (lf 1728707)) (node (lf 1941739) (lf 8781541979780278698016) (lf 1941739) (lf 1941739)) (lf 3227941)))) (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 10920724719606218145828) (lf 1080981571400237142) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535120453701) (lf 107764152565820) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590573) (lf 882795691481989156) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161240211) (lf 3457381) (lf 14161240211) (lf 14161240211)) (node (lf 3288719401) (lf 8855301932278463594524) (lf 3288719401) (lf 3288719401)) (node (lf 12544308438262509764628) (lf 7305631306099873546252) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1859763) (lf 130849266335804) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952629915) (lf 878300893853155356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564851) (lf 9298167925027583557696) (lf 1564851) (lf 1564851)) (node (lf 123709890978005) (lf 7305604288900155785236) (lf 123709890978005) (lf 123709890978005)) (lf 68727329366077)) (node (node (lf 2214846489) (lf 107214061240366) (lf 2214846489) (lf 2214846489)) (node (lf 4228341791) (lf 98416223289364) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418382426180) (lf 990876586591354906) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141303419248833))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 15772016813) (lf 1144039662764933220) (lf 15772016813) (lf 15772016813)) (node (lf 1053962173398220994) (lf 1062957276212330564) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 110621361578709332567638062) (lf 1153011673150914596) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6641530511650192507012) (lf 3441009) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 9372026940224896368670) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038163) (lf 9445471633052583362572) (lf 14967038163) (lf 14967038163)) (node (lf 16712114389) (lf 999907975236288582) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129505521685) (lf 1144021518205829148) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120705081) (lf 9372026969911710318676) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 792714902304587796) (lf 53332690001951) (lf 53332690001951)) (lf 2089087)) (node (node (lf 123705863954585) (lf 1035935128759353396) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221944865) (lf 806234503990509600) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400238163494748198) (lf 8781388857392947822624) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260685))) (node (node (node (lf 1376408) (lf 3260747) (lf 1376408) (lf 1376408)) (node (lf 59926403915789) (lf 9150395792063801491480) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 135805658841168) (lf 15906480269) (lf 15906480269)) (node (lf 70926084202545) (lf 8117459201921619902512) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 417811) (lf 1080958476085690412) (lf 417811) (lf 417811)) (node (lf 136354475983060) (lf 1071933684510588940) (lf 136354475983060) (lf 136354475983060)) (lf 2023639)) (node (node (lf 88521223348365) (lf 878297596123529256) (lf 88521223348365) (lf 88521223348365)) (node (lf 11585104751532957909018) (lf 1112473779751305228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371950412022486253726) (lf 8117450179329202356244) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841393)) (node (node (lf 1351717) (lf 1144021520219095098) (lf 1351717) (lf 1351717)) (node (lf 869299194036617376) (lf 1112518861070893088) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16712081577) (lf 1062937480237908000) (lf 16712081577) (lf 16712081577)) (lf 3162395))) (node (node (node (lf 1687726) (lf 3490135) (lf 1687726) (lf 1687726)) (node (lf 11142328850567662002214) (lf 783712101901647900) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6510223433) (lf 9445399575458545303564) (lf 6510223433) (lf 6510223433)) (node (lf 1153054011731837104) (lf 9445732861622180626480) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416458905) (lf 878300893584719896) (lf 12416458905) (lf 12416458905)) (node (lf 1098977826827436180) (lf 1008905279020531764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967070931) (lf 999876089399083020) (lf 14967070931) (lf 14967070931)) (lf 16980599003)) (node (node (lf 10805829787) (lf 878304193461829676) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311925) (lf 135799081926668) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025212065) (lf 8117288053041151606810) (lf 123710025212065) (lf 123710025212065)) (lf 70926621089857)) (node (node (lf 8412526040113757855906) (lf 131948912115723) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 1112497971423395888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941613) (lf 1071944679627030560) (lf 1941613) (lf 1941613)) (lf 3375401)))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 1335429) (lf 1335429)) (node (lf 1333096279248805924) (lf 1026943873429831776) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 876635) (lf 12013142076) (lf 876635) (lf 876635)) (node (lf 9298240007368015970476) (lf 1062939679261163556) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46731190542357) (lf 3408231) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 1144000075715379228) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804037) (lf 8707583855704349605900) (lf 14832804037) (lf 14832804037)) (node (lf 8389599349) (lf 8117459212916736180292) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888236565) (lf 954870333855924252) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564823) (lf 9150666030031676768320) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 6493974571253223391252) (lf 139103322218653) (lf 139103322218653)) (lf 141304224768221)) (node (node (lf 53330676293663) (lf 1026927929101942830) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341855) (lf 135799618797588) (lf 8523341855) (lf 8523341855)) (node (lf 15906676963) (lf 891797393983979546) (lf 15906676963) (lf 15906676963)) (lf 9482770506746634698944))) (node (node (node (lf 1613957) (lf 3522881) (lf 1613957) (lf 1613957)) (node (lf 128655344124076) (lf 1144040762276560998) (lf 128655344124076) (lf 128655344124076)) (node (lf 5436448781) (lf 1112519963132674118) (lf 5436448781) (lf 5436448781)) (node (lf 132507192058031) (lf 990888681219260464) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957683957892) (lf 3391859) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 810742495758942252) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430036119) (lf 792710505600253964) (lf 14430036119) (lf 14430036119)) (node (lf 16980549813) (lf 999920069864292432) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537050976269) (lf 878300893987373086) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526453) (lf 9150666047623862812768) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 8117360107336654782484) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711701987074490430)) (node (node (lf 123708011454621) (lf 1135014320561684532) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862469153) (lf 1112485875721568288) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040911015) (lf 7305703374689027883040) (lf 16040911015) (lf 16040911015)) (lf 3440913))) (node (node (node (lf 3020136461) (lf 3211601) (lf 3020136461) (lf 3020136461)) (node (lf 15906250925) (lf 9372026936926361485336) (lf 15906250925) (lf 15906250925)) (node (lf 7449747535) (lf 5682263784414951669772) (lf 7449747535) (lf 7449747535)) (node (lf 62129722499121) (lf 9445624775231123537968) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1261038684137005078) (lf 3383707) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1466515) (lf 9298239971626505338924) (lf 1466515) (lf 1466515)) (node (lf 136354475983000) (lf 8117450174931155845132) (lf 136354475983000) (lf 136354475983000)) (lf 1693419988264583224)) (node (node (lf 720662262378037388) (lf 107213658587176) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738222026805) (lf 1112479277309526028) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 990873288056635412) (lf 53332690051105) (lf 53332690051105)) (lf 70927023808609)) (node (node (lf 55528894308389) (lf 1008913531800387648) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933327044768) (lf 1112485875990003748) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136355549855912) (lf 882793493264105504) (lf 136355549855912) (lf 136355549855912)) (lf 3293467))) (node (node (node (lf 5436088333) (lf 3277149) (lf 5436088333) (lf 5436088333)) (node (lf 11879702695) (lf 7822230220953321111580) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 693631312455745548) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 891820483057057852) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 1269787) (lf 1269787)) (node (lf 466967) (lf 9298239976024551850036) (lf 466967) (lf 466967)) (node (lf 16846119067) (lf 8191345237617185357836) (lf 16846119067) (lf 16846119067)) (lf 17114816699)) (node (node (lf 12819112095) (lf 963877534184423468) (lf 12819112095) (lf 12819112095)) (node (lf 68723570810925) (lf 1112510063635562508) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101304993) (lf 6493992588950267789338) (lf 15101304993) (lf 15101304993)) (lf 141304359002361)) (node (node (lf 8412526040113757855876) (lf 139646433034251) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 954875284410613892) (lf 990888681219186736) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 68727060930605) (lf 9445723845626832846880) (lf 68727060930605) (lf 68727060930605)) (lf 3522857))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 286725) (lf 286725)) (node (lf 11342766243) (lf 1035944475614822484) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768226848834) (lf 1112511165563125808) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110016824868412175078228012) (lf 7305703376888051138596) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1204243) (lf 3277151) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 9371756723147742019612) (lf 1564847) (lf 1564847)) (node (lf 46734814781461) (lf 8191048000041778364428) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 1071964470836232252) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 1135014318682636312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516119) (lf 9150666026733141884986) (lf 516119) (lf 516119)) (node (lf 68725987057693) (lf 8781650055176219508748) (lf 68725987057693) (lf 68725987057693)) (lf 68727732019293)) (node (node (lf 14966579355) (lf 1116999921515298860) (lf 14966579355) (lf 14966579355)) (node (lf 95509714830349899516968988) (lf 1071955127001006092) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504023779) (lf 8117360110635189665818) (lf 15504023779) (lf 15504023779)) (lf 141304358904001))) (node (node (node (lf 106663500726404) (lf 3440955) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879653541) (lf 1135030264486920288) (lf 11879653541) (lf 11879653541)) (node (lf 1925325) (lf 140754065293372) (lf 1925325) (lf 1925325)) (node (lf 69826572574823) (lf 8707745998485074772004) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83418980840616371656237074) (lf 3244397) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62126769446953) (lf 6641602572536254922782) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330671253) (lf 7231862344203410636812) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 1062957271447371844) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025429) (lf 1035935127148740636) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515577) (lf 9372081002112122585152) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 8117288049742616723476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139104664527069)) (node (node (lf 6509830169) (lf 878304193998700596) (lf 6509830169) (lf 6509830169)) (node (lf 12819325103) (lf 1112477079225761818) (lf 12819325103) (lf 12819325103)) (node (lf 15906676901) (lf 6493992592248802672672) (lf 15906676901) (lf 15906676901)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1144050657881211000) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241755149) (lf 122057803939920) (lf 6241755149) (lf 6241755149)) (node (lf 9372026984762365821102) (lf 882802289357127728) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5838725143) (lf 3408249) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564880044) (lf 7084387488397454164012) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711950551) (lf 9445525676248111906828) (lf 16711950551) (lf 16711950551)) (node (lf 991351) (lf 1071978764487606352) (lf 991351) (lf 991351))) (node (node (lf 85837127663781805736280076) (lf 1026927928028200990) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526425) (lf 9372063014101892137072) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 882786895388966932) (lf 140202833862875) (lf 140202833862875)) (lf 9445881521099734106334)) (node (node (lf 1008911880453079196) (lf 963877535123947578) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268019740704) (lf 1112497970349654048) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15504023721) (lf 8781442900588476366880) (lf 15504023721) (lf 15504023721)) (lf 3326229))) (node (node (node (lf 112160656171140) (lf 3391829) (lf 112160656171140) (lf 112160656171140)) (node (lf 130304007577765) (lf 6862963500321660567580) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 7231790286609372577804) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132188794928) (lf 1153018270220681264) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10805780631) (lf 3539327) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025198314593337364) (lf 8264979113515059462196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087635) (lf 891789697402585100) (lf 6376087635) (lf 6376087635)) (lf 2056315)) (node (node (lf 990879889489035404) (lf 1035935127954047016) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 33539064504349) (lf 882803942651101196) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555735073) (lf 8781650059574266019860) (lf 53332555735073) (lf 53332555735073)) (lf 70926889590897)) (node (node (lf 88255274414894044026257412) (lf 1135014321366990912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 96761050193968) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 9445615759235775758368) (lf 16040960235) (lf 16040960235)) (lf 3277089)))) (node (node (node (node (lf 286727) (lf 3424565) (lf 286727) (lf 286727)) (node (lf 1035923583082487970) (lf 1144030866671910996) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 126457663250626) (lf 1112519961656279088) (lf 126457663250626) (lf 126457663250626)) (node (lf 139104396091621) (lf 8707655926492527198244) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 7822284264148849655836) (lf 16040583343) (lf 16040583343)) (node (lf 12544200348022960848916) (lf 6493974566855176880140) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056419) (lf 120952453726268) (lf 2056419) (lf 2056419))) (node (node (lf 120409073901723) (lf 774704900767711243) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515687) (lf 9371900858127027437632) (lf 1515687) (lf 1515687)) (node (lf 105181121531399715726917660) (lf 9445804899425009385484) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 70926889492541)) (node (node (lf 1318945) (lf 878300895061114926) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 806229005626982420) (lf 4362592287) (lf 4362592287)) (node (lf 55531981545509) (lf 9445525683944693301274) (lf 55531981545509) (lf 55531981545509)) (lf 141304224686305))) (node (node (node (lf 4630618117) (lf 3277117) (lf 4630618117) (lf 4630618117)) (node (lf 1450153) (lf 1080989267981631588) (lf 1450153) (lf 1450153)) (node (lf 1794243) (lf 135802840023108) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 999889283538616356) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525703317) (lf 3260783) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524526761) (lf 1080950779504295966) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248672278) (lf 8191093036038052151308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 8781650085962545086532) (lf 7852433461) (lf 7852433461))) (node (node (lf 51131384569883) (lf 1134992876326060043) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639541) (lf 1144039658134208584) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034775) (lf 6493992585651732906004) (lf 53332690034775) (lf 53332690034775)) (lf 1153060609606910172)) (node (node (lf 88521357631641) (lf 963877534721294388) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325167) (lf 84667764465690) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 738678305187987488) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178765))) (node (node (node (lf 1245316) (lf 3162443) (lf 1245316) (lf 1245316)) (node (lf 59926672416781) (lf 6641602569237720039448) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758931085) (lf 129750358917200) (lf 13758931085) (lf 13758931085)) (node (lf 62129856946257) (lf 8781532981377116962864) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429642899) (lf 3506553) (lf 14429642899) (lf 14429642899)) (node (lf 434227) (lf 9371810775139363586092) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 990868890009960460) (lf 15101239449) (lf 15101239449)) (node (lf 2040055) (lf 1153052355081388112) (lf 2040055) (lf 2040055))) (node (node (lf 86322065875085) (lf 1135014319085289502) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 806225706555179020) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 1062930883168141332) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9408965512754617893054)) (node (node (lf 1351843) (lf 1080971125435793466) (lf 1351843) (lf 1351843)) (node (lf 141300197744801) (lf 1112510064977739808) (lf 141300197744801) (lf 141300197744801)) (node (lf 16712081637) (lf 87966299422752) (lf 16712081637) (lf 16712081637)) (lf 3473689))) (node (node (node (lf 13892968607) (lf 3359063) (lf 13892968607) (lf 13892968607)) (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 8191020978444014092300) (lf 1958095) (lf 1958095)) (node (lf 17248952557) (lf 9445723854422925869104) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805780629) (lf 878294296514854936) (lf 10805780629) (lf 10805780629)) (node (lf 1098979476296319140) (lf 8412580087702768582708) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853203) (lf 8781541968785162420236) (lf 14832853203) (lf 14832853203)) (lf 8523833403)) (node (node (lf 86441664369572614550798358) (lf 1144021519011135528) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860061) (lf 76971183071244) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 7231844337501482516506) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70926889525313)) (node (node (lf 125906229469349) (lf 123158389325896) (lf 125906229469349) (lf 125906229469349)) (node (lf 1859779) (lf 1112496871911751728) (lf 1859779) (lf 1859779)) (node (lf 1958123) (lf 990879885126402080) (lf 1958123) (lf 1958123)) (lf 3260709)))) (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 1333091880732508196) (lf 1117010368419266646) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 876621) (lf 107760126033980) (lf 876621) (lf 876621)) (node (lf 9298240007368016167116) (lf 891802890870947876) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7748434236364146507923) (lf 3506533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 9298023790048298139676) (lf 4362477615) (lf 4362477615)) (node (lf 14832804051) (lf 720652911562194956) (lf 14832804051) (lf 14832804051)) (node (lf 1728691) (lf 140746078945340) (lf 1728691) (lf 1728691))) (node (node (lf 981886983818403986) (lf 878304192388087836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466535) (lf 9371954901322555981888) (lf 1466535) (lf 1466535)) (node (lf 139103053766869) (lf 693635711844433940) (lf 139103053766869) (lf 139103053766869)) (lf 68726792364093)) (node (node (lf 53328528793625) (lf 954870335063883822) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341883) (lf 882803943187972116) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418382426148) (lf 882790194729222170) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 9482770506747171700960))) (node (node (node (lf 1155205) (lf 3375425) (lf 1155205) (lf 1155205)) (node (lf 12550774947) (lf 1080990367493259366) (lf 12550774947) (lf 12550774947)) (node (lf 5436448837) (lf 1112518863486812228) (lf 5436448837) (lf 5436448837)) (node (lf 110621361578709332299202606) (lf 882802288551755824) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822122132367603810436) (lf 3457393) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 8264916056523206393896) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134471) (lf 792710504258076684) (lf 14430134471) (lf 14430134471)) (node (lf 16712114357) (lf 1062958370958999622) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477261) (lf 878294296917508126) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825541145) (lf 8855446079352376918102) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 7231916391796985692180) (lf 69825498701855) (lf 69825498701855)) (lf 70927023726687)) (node (node (lf 123708011454623) (lf 1080971125033140276) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567473) (lf 1112479278651703328) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208400242012120989734) (lf 9445471644047699640352) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3293453))) (node (node (node (lf 106507) (lf 3293515) (lf 106507) (lf 106507)) (node (lf 59927477723149) (lf 9371810764144247308312) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 140746078945331) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 8191246178216592326704) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261025489527685140) (lf 3391869) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1482931) (lf 1116987273641525292) (lf 1482931) (lf 1482931)) (node (lf 123159665344664) (lf 1152998479011217420) (lf 123159665344664) (lf 123159665344664)) (lf 2039929)) (node (node (lf 121506840682645) (lf 878300894658461736) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325083) (lf 806232303625043980) (lf 12819325083) (lf 12819325083)) (node (lf 1843297) (lf 8191237155624174780436) (lf 1843297) (lf 1843297)) (lf 70927023841377)) (node (node (lf 29139809902627) (lf 107215269199936) (lf 29139809902627) (lf 29139809902627)) (node (lf 1153027620231119024) (lf 1112519960582537248) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136355549855972) (lf 1071944679626866720) (lf 136355549855972) (lf 136355549855972)) (lf 3195163))) (node (node (node (lf 13825851550) (lf 3178845) (lf 13825851550) (lf 13825851550)) (node (lf 11879702695) (lf 6862999529118679597084) (lf 11879702695) (lf 11879702695)) (node (lf 7583965257) (lf 5903651734897633214476) (lf 7583965257) (lf 7583965257)) (node (lf 1007733) (lf 8781713125362212110384) (lf 1007733) (lf 1007733))) (node (node (lf 1319065) (lf 878307490654584856) (lf 1319065) (lf 1319065)) (node (lf 466995) (lf 1080962874132201524) (lf 466995) (lf 466995)) (node (lf 16846151899) (lf 1062926485121794060) (lf 16846151899) (lf 16846151899)) (lf 16980598971)) (node (node (lf 122606352326811) (lf 878307491996762156) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221912093) (lf 990868890009886732) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821471) (lf 8191075029336124031002) (lf 17248821471) (lf 17248821471)) (lf 70926620958785)) (node (node (lf 8412490009117514285188) (lf 131954482479176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 96762392371248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478821) (lf 1153009474127659040) (lf 68726792478821) (lf 68726792478821)) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 1035951072684589152) (lf 11342766245) (lf 11342766245)) (node (lf 99740291233317385855844362) (lf 7986610236) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9298226494919463764140) (lf 1071946878650122276) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801155093) (lf 3457383) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362477613) (lf 9150539909450900865052) (lf 4362477613) (lf 4362477613)) (node (lf 16443482325) (lf 8781370831999322030092) (lf 16443482325) (lf 16443482325)) (node (lf 8121131109) (lf 8707755023276515573828) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236557) (lf 963877533110681628) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 9298239982621621616704) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 720657308266528788) (lf 139103053717661) (lf 139103053717661)) (lf 139105067180253)) (node (node (lf 35736342732825) (lf 1080971124630487086) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 990890334245060628) (lf 12953575611) (lf 12953575611)) (node (lf 15369789637) (lf 990876586591518746) (lf 15369789637) (lf 15369789637)) (lf 9482770504547611443392))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 128655344107682) (lf 1117024662070427760) (lf 128655344107682) (lf 128655344107682)) (node (lf 6241755205) (lf 120952453726259) (lf 6241755205) (lf 6241755205)) (node (lf 140203907735727) (lf 999895880608219184) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230220957885309060) (lf 3424627) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607917) (lf 8264952087519248678956) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798001593970114710) (lf 8117360102938608271372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 1062970465587003472) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237020685) (lf 878304192522305566) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622761) (lf 9298240000213807661152) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 8191147083631627206676) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358985951)) (node (node (lf 123708011454617) (lf 1144021519816441908) (lf 123708011454617) (lf 123708011454617)) (node (lf 96716463925156082222497824) (lf 135800423940128) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15503777959) (lf 792721500716531744) (lf 15503777959) (lf 15503777959)) (lf 3178773))) (node (node (node (lf 81000834017453136196747268) (lf 3244369) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611185293) (lf 6346391615862070296604) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 5903624713299868942348) (lf 6375989319) (lf 6375989319)) (node (lf 70926083956785) (lf 990888681219424304) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1261038684137005076) (lf 3408255) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1482805) (lf 9372026947921477763116) (lf 1482805) (lf 1482805)) (node (lf 136354475966616) (lf 8191237151226128269324) (lf 136354475966616) (lf 136354475966616)) (lf 1693423836756623416)) (node (node (lf 8117288054694580748428) (lf 954870334661230632) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026797) (lf 806241099718197260) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329681) (lf 999880487445594132) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577)) (node (node (lf 55528894341157) (lf 1026927930309902400) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027619828400288) (lf 98417297031204) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136355549839528) (lf 8117450185926272122912) (lf 136355549839528) (lf 136355549839528)) (lf 3326235))) (node (node (node (lf 5436219405) (lf 3293533) (lf 5436219405) (lf 5436219405)) (node (lf 131403519221927) (lf 8264952078723155656732) (lf 131403519221927) (lf 131403519221927)) (node (lf 102157552558725185994768402) (lf 7231817308207136849932) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111830139851395718072385586) (lf 107757508788284) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437673631771) (lf 1026927927625547800) (lf 32437673631771) (lf 32437673631771)) (node (lf 516147) (lf 9372026952319524274228) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 8707854071681992327180) (lf 1810525) (lf 1810525)) (lf 16846119099)) (node (node (lf 14966595743) (lf 1008913530458210348) (lf 14966595743) (lf 14966595743)) (node (lf 68723570810909) (lf 999897532962947084) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474209) (lf 738675006653104154) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002353)) (node (node (lf 1368103) (lf 139651063988296) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 990890336124108848) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68726792429613) (lf 8781650066171335786528) (lf 68726792429613) (lf 68726792429613)) (lf 3359023))))) (node (node (node (node (node (lf 548869) (lf 3326257) (lf 548869) (lf 548869)) (node (lf 11745435815) (lf 1080980471888609364) (lf 11745435815) (lf 11745435815)) (node (lf 98531217785703672605851654) (lf 1062947930162167856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016824881924623227781164) (lf 792723699739787300) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 7084387479601361141788) (lf 16040583343) (lf 16040583343)) (node (lf 51132995510293) (lf 8707556834106585333772) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 1153029265336860732) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 1144021517937393688) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 1008911876090298432) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 9445732841830971326476) (lf 68725718556701) (lf 68725718556701)) (lf 68727731888189)) (node (node (lf 14966579351) (lf 1135001672419401772) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 1112519959240359948) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 8191147086930162090010) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358772929))) (node (node (node (lf 1089541) (lf 3506491) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 1144037459110920203) (lf 12416524453) (lf 12416524453)) (node (lf 1695939) (lf 891820490371940420) (lf 1695939) (lf 1695939)) (node (lf 62129856897071) (lf 8781532974780047196196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980840616371454885892) (lf 3260781) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7583703081) (lf 774706002158518302) (lf 7583703081) (lf 7583703081)) (node (lf 9003002017000365523092) (lf 7305649320498383061004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 1071964470836330564) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069845) (lf 1080949679992307723) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543157) (lf 1026937269984591944) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 8191075026037589147668) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872513900345131228)) (node (node (lf 53330676293657) (lf 878307492533633076) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 792718200235491354) (lf 12819325087) (lf 12819325087)) (node (lf 16443547813) (lf 738678303845810208) (lf 16443547813) (lf 16443547813)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 1144052856904466556) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315496973) (lf 135804584968272) (lf 7315496973) (lf 7315496973)) (node (lf 9372022478413690945710) (lf 8117450194722365145136) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671562903) (lf 3424633) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564880040) (lf 9297996777246626889772) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15101255833) (lf 882782497342455820) (lf 15101255833) (lf 15101255833)) (node (lf 1040503) (lf 1153043558988234832) (lf 1040503) (lf 1040503))) (node (node (lf 88521223397525) (lf 1035935127282958366) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711688377) (lf 9372081028500401651824) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 891794094777925652) (lf 140202833862871) (lf 140202833862871)) (lf 9445881521099734106302)) (node (node (lf 1008911880453079192) (lf 1008913531397734458) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228420168508112928) (lf 87966299349024) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16712081639) (lf 9445525687243228184608) (lf 16712081639) (lf 16712081639)) (lf 3375385))) (node (node (node (lf 112161729912964) (lf 3473749) (lf 112161729912964) (lf 112161729912964)) (node (lf 130304007577741) (lf 7084324429206577840156) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695943) (lf 7305577262904345001996) (lf 1695943) (lf 1695943)) (node (lf 16175194349) (lf 8191345257408394657840) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805780631) (lf 3211649) (lf 10805780631) (lf 10805780631)) (node (lf 93091568007182266614972436) (lf 864790089333997620) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255168603) (lf 8117459182130410602508) (lf 8255168603) (lf 8255168603)) (lf 8523849851)) (node (node (lf 1302559) (lf 1080971124227833896) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 1112496869495832588) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313249) (lf 6051252716781923729434) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590881)) (node (node (lf 88255274414894044227608580) (lf 1144021520621748288) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1614019) (lf 98418102337584) (lf 1614019) (lf 1614019)) (node (lf 15906726115) (lf 891800692518862880) (lf 15906726115) (lf 15906726115)) (lf 3326241)))) (node (node (node (node (lf 286731) (lf 3473717) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 1008923977362178134) (lf 1384489) (lf 1384489)) (node (lf 126458200121538) (lf 1153019922709741616) (lf 126458200121538) (lf 126458200121538)) (node (lf 132507057823917) (lf 8781442902787499622436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161191059) (lf 3375461) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 8265006121918684200988) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879316) (lf 720652910220017676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056403) (lf 122052099571772) (lf 2056403) (lf 2056403))) (node (node (lf 837756402579759250) (lf 878296495806578716) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515671) (lf 8855446067257749012544) (lf 1515671) (lf 1515671)) (node (lf 105181121517887267174711324) (lf 693635710502256660) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 70926889361469)) (node (node (lf 18144022470681) (lf 878304193596047406) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 792714901700608020) (lf 8523358271) (lf 8523358271)) (node (lf 59930162274341) (lf 882790193923850266) (lf 59930162274341) (lf 59930162274341)) (lf 141304224686273))) (node (node (node (lf 2483200005) (lf 3309885) (lf 2483200005) (lf 2483200005)) (node (lf 1515689) (lf 1117018065000661092) (lf 1515689) (lf 1515689)) (node (lf 1925315) (lf 999906881429028932) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567834702) (lf 1062939679261327396) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 8855446048566051340318) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419007622332438) (lf 8707601870102859120652) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980582645) (lf 8781713136357328388164) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888187405) (lf 1134992876326379548) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543145) (lf 1144046255204073544) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701915) (lf 7231862348601457147924) (lf 69825498701915) (lf 69825498701915)) (lf 1139548161054703836)) (node (node (lf 106113677910173) (lf 1008913530995081268) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325151) (lf 98416626106394) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8191093047033168429088) (lf 1892455) (lf 1892455)) (lf 3195149))) (node (node (node (lf 1376388) (lf 3195211) (lf 1376388) (lf 1376388)) (node (lf 33538124849165) (lf 774702703623634968) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906611405) (lf 135805524607056) (lf 15906611405) (lf 15906611405)) (node (lf 62129856946225) (lf 9445615768031868780592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429708439) (lf 3539321) (lf 14429708439) (lf 14429708439)) (node (lf 483379) (lf 1008900880974020652) (lf 483379) (lf 483379)) (node (lf 16711852185) (lf 999876089398919180) (lf 16711852185) (lf 16711852185)) (node (lf 2089207) (lf 9445732885811436437596) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230805) (lf 1144021518340046878) (lf 121506572230805) (lf 121506572230805)) (node (lf 11585104751533025091634) (lf 1112470481216372748) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8265145767599913156766) (lf 7305793440084505690132) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 2105473)) (node (node (lf 1368227) (lf 1116999922454822970) (lf 1368227) (lf 1368227)) (node (lf 141300197695649) (lf 1112511164489383968) (lf 141300197695649) (lf 141300197695649)) (node (lf 16175112361) (lf 990879885126238240) (lf 16175112361) (lf 16175112361)) (lf 3490073))) (node (node (node (lf 1425566) (lf 3424599) (lf 1425566) (lf 1425566)) (node (lf 61026184060967) (lf 9371720694350722990108) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965263) (lf 8707529812508821061644) (lf 7583965263) (lf 7583965263)) (node (lf 16175177905) (lf 8707863098672456384560) (lf 16175177905) (lf 16175177905))) (node (node (lf 12416393365) (lf 878296495538143256) (lf 12416393365) (lf 12416393365)) (node (lf 1098979476296319124) (lf 8855301945472603127860) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16846135515) (lf 9445624755439914237964) (lf 16846135515) (lf 16846135515)) (lf 17114833147)) (node (node (lf 10551960982613844549654) (lf 810742495423397932) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 35738221977645) (lf 98415686582284) (lf 35738221977645) (lf 35738221977645)) (node (lf 12987084341976316379168) (lf 7305631313796454940698) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 70926889394241)) (node (node (lf 125906229502117) (lf 125357412614216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 891809487940640816) (lf 1613893) (lf 1613893)) (node (lf 1925347) (lf 999887084515360800) (lf 1925347) (lf 1925347)) (lf 3309861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333096278779019300) (lf 1135024766928781398) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 745551) (lf 135802839924796) (lf 745551) (lf 745551)) (node (lf 9298240007368016167084) (lf 90165322678308) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 9371810766343270563868) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916741) (lf 8117288045344570212364) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056518695862450) (lf 1062971565098647612) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983952621714) (lf 878307490923020316) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466519) (lf 8855464081656258527296) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 8117261028144852451348) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658288700)) (node (node (lf 4362346527) (lf 963877534318641198) (lf 4362346527) (lf 4362346527)) (node (lf 4228243487) (lf 81369229582356) (lf 4228243487) (lf 4228243487)) (node (lf 13134604253569890156580) (lf 8117450182627737239578) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 9482770506747171700928))) (node (node (node (lf 1220741) (lf 3408193) (lf 1220741) (lf 1220741)) (node (lf 12550791331) (lf 1117019164512288870) (lf 12550791331) (lf 12550791331)) (node (lf 6241787981) (lf 1112519962998456388) (lf 6241787981) (lf 6241787981)) (node (lf 110621361574202983892762670) (lf 891809487940714544) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7822230220957885309074) (lf 3482023) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607919) (lf 6862999537914772619308) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038151) (lf 7231916387398939181068) (lf 14967038151) (lf 14967038151)) (node (lf 16980549861) (lf 1071965570347958342) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129505521677) (lf 878296495940796446) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639529) (lf 9150621006130030886998) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 7305703368091958116372) (lf 69825364451415) (lf 69825364451415)) (lf 115457138711704186634747966)) (node (node (lf 106113677893785) (lf 1116999922052169780) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567457) (lf 792721498770374688) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040911075) (lf 792721499374354464) (lf 16040911075) (lf 16040911075)) (lf 3326221))) (node (node (node (lf 221195) (lf 3342667) (lf 221195) (lf 221195)) (node (lf 11879686309) (lf 1143997876692123672) (lf 11879686309) (lf 11879686309)) (node (lf 5436465223) (lf 140749501890640) (lf 5436465223) (lf 5436465223)) (node (lf 70926084186193) (lf 8707755012281399296048) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10330428900450345598996) (lf 3416479) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1532083) (lf 8412724198492798189612) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227672) (lf 7305793435686459179020) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1693423836756623476)) (node (node (lf 121506840682637) (lf 878304193193394216) (lf 121506840682637) (lf 121506840682637)) (node (lf 16845856923) (lf 1112477078286237708) (lf 16845856923) (lf 16845856923)) (node (lf 53332690051153) (lf 8781532965983954173972) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841345)) (node (node (lf 29140078370853) (lf 954870336271843392) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231119008) (lf 792723697793630244) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131956832239784) (lf 1153009474127495200) (lf 131956832239784) (lf 131956832239784)) (lf 3244315))) (node (node (node (lf 13825851550) (lf 3195229) (lf 13825851550) (lf 13825851550)) (node (lf 1450159) (lf 7084360458003596869660) (lf 1450159) (lf 1450159)) (node (lf 7584096337) (lf 6051225687487578062860) (lf 7584096337) (lf 7584096337)) (node (lf 958547) (lf 9445795912016963928112) (lf 958547) (lf 958547))) (node (node (lf 12416458905) (lf 107212584845336) (lf 12416458905) (lf 12416458905)) (node (lf 516153) (lf 8855446060660679245876) (lf 516153) (lf 516153)) (node (lf 14967070875) (lf 1071933684510752780) (lf 14967070875) (lf 14967070875)) (lf 17114816747)) (node (node (lf 10805829783) (lf 107213927022636) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311901) (lf 990890333708189708) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101321377) (lf 8707583863400931000346) (lf 15101321377) (lf 15101321377)) (lf 70926084087873)) (node (node (lf 8412526037914533249156) (lf 136352529055816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 98418102501424) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930661) (lf 8191345248612301635616) (lf 68727060930661) (lf 68727060930661)) (lf 3457321)))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 1080987063388209163) (lf 11879653543) (lf 11879653543)) (node (lf 1695949) (lf 16576544828) (lf 1695949) (lf 1695949)) (node (lf 9298240007367613317292) (lf 882795692287361060) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46732801187861) (lf 3539303) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 9298113862040845713436) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832803989) (lf 9445453618654073847820) (lf 14832803989) (lf 14832803989)) (node (lf 8121131093) (lf 8781541999571487998020) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477275) (lf 1008913529384468508) (lf 33537319477275) (lf 33537319477275)) (node (lf 1368215) (lf 9372026958916594040896) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344076) (lf 7231844334202947633172) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224719085)) (node (node (lf 4362346525) (lf 1116999921649516590) (lf 4362346525) (lf 4362346525)) (node (lf 12953575599) (lf 1112511163684077588) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 999883785980477466) (lf 130307497681061) (lf 130307497681061)) (lf 9482761497348356702400))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124066) (lf 1135039060579942512) (lf 128655344124066) (lf 128655344124066)) (node (lf 7315497029) (lf 120958292295760) (lf 7315497029) (lf 7315497029)) (node (lf 140203773452463) (lf 1062946276330930224) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (node (lf 132504104607913) (lf 9150395803058917769260) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101255893) (lf 8191147079233580695564) (lf 15101255893) (lf 15101255893)) (node (lf 16443547829) (lf 1071977664975962192) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569877) (lf 878307491057238046) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416622745) (lf 9372026976508780085344) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 8707655917696434176020) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358985919)) (node (node (lf 864779649745649816) (lf 878307492936286266) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268288241712) (lf 882803943993278496) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870067985174806694) (lf 8117360113933724549152) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227925))) (node (node (node (lf 95118293049477) (lf 3293521) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218149) (lf 6641539521041959993372) (lf 15906218149) (lf 15906218149)) (node (lf 7449731143) (lf 6051198665889813790732) (lf 7449731143) (lf 7449731143)) (node (lf 13577380161132323242064) (lf 999895880608383024) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 88520954929301) (lf 3441023) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 810743595270570030) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 8707745985290935238668) (lf 1794139) (lf 1794139)) (lf 2040053)) (node (node (lf 990879889489084564) (lf 963877533915988008) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738222026781) (lf 1112485874379390988) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 1062930883168305172) (lf 53332689952801) (lf 53332689952801)) (lf 70927023743073)) (node (node (lf 88253503491431971867082756) (lf 1035935129564659776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 882803944261713956) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 8191237162221244547104) (lf 1925227) (lf 1925227)) (lf 3490077))) (node (node (node (lf 5436219425) (lf 3342685) (lf 5436219425) (lf 5436219425)) (node (lf 12819243183) (lf 8412526031313100505116) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 7305604284502109274124) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 990899676335603772) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 1035935126880305176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417831) (lf 8265006138411358617658) (lf 417831) (lf 417831)) (node (lf 68725718605853) (lf 8781641047976964751372) (lf 68725718605853) (lf 68725718605853)) (lf 9372081034554964132026)) (node (node (lf 122608365609119) (lf 1026927928967725100) (lf 122608365609119) (lf 122608365609119)) (node (lf 95507501207548606221221916) (lf 1112511163147206668) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 17248821409) (lf 7231916395095520575514) (lf 17248821409) (lf 17248821409)) (lf 141304359002337)) (node (node (lf 3154452519) (lf 963886881576763476) (lf 3154452519) (lf 3154452519)) (node (lf 1026937276495052932) (lf 1112510066051481648) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110016824881924623630630956) (lf 9445732852826087604256) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3440943))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 90119) (lf 90119)) (node (lf 15503532199) (lf 1117009268907638868) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768159698950) (lf 1112518862144634928) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091627) (lf 8117360116132747804708) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570207763) (lf 3440993) (lf 5570207763) (lf 5570207763)) (node (lf 1958063) (lf 9297996768450533867548) (lf 1958063) (lf 1958063)) (node (lf 64327135043605) (lf 8781343810401557757964) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023651) (lf 108857020432444) (lf 2023651) (lf 2023651))) (node (node (lf 102814874558611) (lf 878288799225069596) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515699) (lf 1144019866924679232) (lf 1515699) (lf 1515699)) (node (lf 105181121531399715726983244) (lf 8781713105571002810380) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 70926889558125)) (node (node (lf 14966841503) (lf 1135014320024813612) (lf 14966841503) (lf 14966841503)) (node (lf 4362592315) (lf 1153019920293822476) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 8707655920994969059354) (lf 1876069) (lf 1876069)) (lf 141304224751857))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1409392645) (lf 1409392645)) (node (lf 1384613) (lf 1144037463741677664) (lf 1384613) (lf 1384613)) (node (lf 1794255) (lf 1112497972765573188) (lf 1794255) (lf 1794255)) (node (lf 69826572574767) (lf 891802891542118436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840616371656237060) (lf 3309933) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7583834161) (lf 8264916051025648255006) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 738667310071709708) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 1153029265336959044) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537051025421) (lf 1080971123422527516) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639465) (lf 1080981565829988424) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 8707583860102396117012) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1153060609606975724)) (node (node (lf 6510092321) (lf 107214463893556) (lf 6510092321) (lf 6510092321)) (node (lf 17114325179) (lf 806241100657721370) (lf 17114325179) (lf 17114325179)) (node (lf 15369543845) (lf 7231862355198526914592) (lf 15369543845) (lf 15369543845)) (lf 3383707))) (node (node (node (lf 1179981587828359175) (lf 3342661) (lf 1179981587828359175) (lf 1179981587828359175)) (node (lf 33538393350157) (lf 6641539518842936737816) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738501) (lf 129749620490291) (lf 14832738501) (lf 14832738501)) (node (lf 1974385) (lf 8191237171017337569328) (lf 1974385) (lf 1974385))) (node (node (lf 14429659287) (lf 3449251) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564863656) (lf 8855301941074556616748) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711868569) (lf 891789696731414540) (lf 16711868569) (lf 16711868569)) (node (lf 974951) (lf 1071986461069115472) (lf 974951) (lf 974951))) (node (node (lf 88521223397517) (lf 1080971123556745246) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 9372081032898448162936) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 81369229656084) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099733975230)) (node (node (lf 1008911880453062808) (lf 1026927929907249210) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115691323553) (lf 98417028759584) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175128745) (lf 882793492458733600) (lf 16175128745) (lf 16175128745)) (lf 3408153))) (node (node (node (lf 112161730035853) (lf 3490133) (lf 112161730035853) (lf 112161730035853)) (node (lf 130303739076749) (lf 7822194192156302082076) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 666609716033650700) (lf 16040845519) (lf 16040845519)) (node (lf 17248952559) (lf 8707854091473201627184) (lf 17248952559) (lf 17248952559))) (node (node (lf 1253527) (lf 3309953) (lf 1253527) (lf 1253527)) (node (lf 101716973625493) (lf 7822284277342989189172) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087579) (lf 8191246158425383026700) (lf 6376087579) (lf 6376087579)) (lf 8389615675)) (node (node (lf 52229017165851) (lf 1116999921246863400) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064438813) (lf 891811141905858572) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010214945) (lf 6493974574551758274586) (lf 70925010214945) (lf 70925010214945)) (lf 70926889590849)) (node (node (lf 99517413531813) (lf 116561319460936) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 135801497681968) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 8707755003485306273824) (lf 16846266603) (lf 16846266603)) (lf 3178789)))) (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 1026938375871692886) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1035945575865442498) (lf 1153057306105086000) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091565) (lf 9445525689442251440164) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 8412580074508629049372) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308434414017740820) (lf 7231844329804901122060) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056371) (lf 129749620490300) (lf 2056371) (lf 2056371))) (node (node (lf 981871590655615122) (lf 878297595318222876) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023609) (lf 9150593972437638709312) (lf 2023609) (lf 2023609)) (node (lf 105181121531399715324264476) (lf 7231817312605183361044) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 68727329366109)) (node (node (lf 35736342749213) (lf 878307492130979886) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341807) (lf 806241100255068180) (lf 4228341807) (lf 4228341807)) (node (lf 64328208785445) (lf 84667764539418) (lf 64328208785445) (lf 64328208785445)) (lf 141303956250817))) (node (node (node (lf 4630683653) (lf 3326269) (lf 4630683653) (lf 4630683653)) (node (lf 12550791341) (lf 1135032463510175844) (lf 12550791341) (lf 12550791341)) (node (lf 1925339) (lf 1112511166905303108) (lf 1925339) (lf 1925339)) (node (lf 110620845065368920025317422) (lf 1071946878650286116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136348821) (lf 3309935) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849709) (lf 9298167906335885885470) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248573974) (lf 8781388846397831544844) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114405) (lf 990900775847329862) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537319477269) (lf 1135014318951071772) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543129) (lf 1144050653250650184) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 738671708118220820) (lf 69825498701911) (lf 69825498701911)) (lf 1153060609204256988)) (node (node (lf 106113677910169) (lf 1026927929504596020) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 1112519960179884058) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 8707601881097975398432) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244301))) (node (node (node (lf 11275534468) (lf 3244363) (lf 11275534468) (lf 11275534468)) (node (lf 59927477723173) (lf 8855247886883911794712) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832738445) (lf 130853897093200) (lf 14832738445) (lf 14832738445)) (node (lf 70926084202577) (lf 891809488611885104) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 963857191877664914) (lf 3187075) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 417827) (lf 1026915279751938092) (lf 417827) (lf 417827)) (node (lf 16711950489) (lf 1062926485121630220) (lf 16711950489) (lf 16711950489)) (lf 2023655)) (node (node (lf 121506572230797) (lf 878296496611885096) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 806229005090111500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161129118) (lf 882786896194338836) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023841401)) (node (node (lf 1859747) (lf 1135014320964337722) (lf 1859747) (lf 1859747)) (node (lf 141300197630113) (lf 1062947929088426016) (lf 141300197630113) (lf 141300197630113)) (node (lf 16711983273) (lf 999887084515196960) (lf 16711983273) (lf 16711983273)) (lf 3522841))) (node (node (node (lf 1687710) (lf 3473751) (lf 1687710) (lf 1687710)) (node (lf 1360121175547961382) (lf 6641611578635998052380) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 7583965261) (lf 8781316788803793485836) (lf 7583965261) (lf 7583965261)) (node (lf 17248952497) (lf 8781650074967428808752) (lf 17248952497) (lf 17248952497))) (node (node (lf 1253525) (lf 878297595049787416) (lf 1253525) (lf 1253525)) (node (lf 9002839869819446395028) (lf 9371810779537410097204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853147) (lf 990868890010124300) (lf 14832853147) (lf 14832853147)) (lf 16980599019)) (node (node (lf 88521357615255) (lf 878300894926897196) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 76973800554508) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321437) (lf 720660608143589402) (lf 15101321437) (lf 15101321437)) (lf 70926621089889)) (node (node (lf 6641602578041397330052) (lf 126456924258376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 891811144321777712) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056427) (lf 1062937480238071840) (lf 2056427) (lf 2056427)) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 1333096279248805926) (lf 1144031966183538774) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 647179) (lf 5369200691) (lf 647179) (lf 647179)) (node (lf 8855504637150434525356) (lf 999889283538452516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29139004497941) (lf 3359079) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583703087) (lf 1080949679992668188) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785941) (lf 8191075021639542636556) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 891820483728162884) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 107212853280796) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 9371972915721065496640) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 6051252713483388846100) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768237)) (node (node (lf 6509830175) (lf 1008913530592428078) (lf 6509830175) (lf 6509830175)) (node (lf 8523341871) (lf 98416223453204) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418382180388) (lf 8781532969282489057306) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 9482770506747171569856))) (node (node (node (lf 1351813) (lf 3440961) (lf 1351813) (lf 1351813)) (node (lf 128654538801314) (lf 1135033563021803622) (lf 128654538801314) (lf 128654538801314)) (node (lf 7315529805) (lf 1112511167039520838) (lf 7315529805) (lf 7315529805)) (node (lf 140203907735783) (lf 96762392444976) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230218758660702340) (lf 3359091) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766697) (lf 7084360466799689891884) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038103) (lf 7305703363693911605260) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 8781650087062056714310) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384602653) (lf 878297595452440606) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639513) (lf 8855473106447699329120) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 792714903646765076) (lf 69825364451359) (lf 69825364451359)) (lf 115457138711704186634616894)) (node (node (lf 123705863938201) (lf 1135006070465912884) (lf 123705863938201) (lf 123705863938201)) (node (lf 70922862534705) (lf 806241101060374560) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040911047) (lf 7231916398394055458848) (lf 16040911047) (lf 16040911047)) (lf 3408145))) (node (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 9298167903037351002136) (lf 11879686285) (lf 11879686285)) (node (lf 6376005711) (lf 140754065293392) (lf 6376005711) (lf 6376005711)) (node (lf 70926084186161) (lf 8781541988576371720240) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1261038683667218452) (lf 3359103) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1466531) (lf 8855446056262632734764) (lf 1466531) (lf 1466531)) (node (lf 136353804877976) (lf 882782498147827724) (lf 136353804877976) (lf 136353804877976)) (lf 13872528070710259515448)) (node (node (lf 121506572181645) (lf 878307491728326696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126004372998078618) (lf 806234502648332300) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329693) (lf 8781541973183208931348) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808625)) (node (node (lf 55528357437477) (lf 963877535526600768) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231053472) (lf 806241101328810020) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136354878750888) (lf 7305793446681575456800) (lf 136354878750888) (lf 136354878750888)) (lf 3277083))) (node (node (node (lf 3288604685) (lf 3244381) (lf 3288604685) (lf 3288604685)) (node (lf 16040468655) (lf 810733699665920028) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487368) (lf 6493947545257412608012) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1007715) (lf 9445804919216218685488) (lf 1007715) (lf 1007715))) (node (node (lf 1515673) (lf 954870333587488792) (lf 1515673) (lf 1515673)) (node (lf 466983) (lf 9150666023434607001652) (lf 466983) (lf 466983)) (node (lf 14698569883) (lf 1152998479011381260) (lf 14698569883) (lf 14698569883)) (lf 17114816731)) (node (node (lf 122606352326807) (lf 954870334929666092) (lf 122606352326807) (lf 122606352326807)) (node (lf 33538661785629) (lf 990868891822161932) (lf 33538661785629) (lf 33538661785629)) (node (lf 17248821469) (lf 8781370839695903424538) (lf 17248821469) (lf 17248821469)) (lf 116061638510497148122693696)) (node (node (lf 8412526040113556504708) (lf 138551552344136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 135801497845808) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129722662957) (lf 8781641058972081029152) (lf 62129722662957) (lf 62129722662957)) (lf 3506473)))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 1384615) (lf 1080987068958376032) (lf 1384615) (lf 1384615)) (node (lf 1679555) (lf 135805658841148) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 8117450188125295378468) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 3178861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583703085) (lf 9298239962830412316700) (lf 7583703085) (lf 7583703085)) (node (lf 16443416773) (lf 6493992581253686394892) (lf 16443416773) (lf 16443416773)) (node (lf 8121131061) (lf 990899676335702084) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521691) (lf 1026906483658555403) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023575) (lf 9298276011418640646208) (lf 2023575) (lf 2023575)) (node (lf 8265136760400524181660) (lf 7305631310497920057364) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224719069)) (node (node (lf 6509830173) (lf 1135014320159031342) (lf 6509830173) (lf 6509830173)) (node (lf 12953575583) (lf 1071955127537877012) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 1062934181703188506) (lf 16443613413) (lf 16443613413)) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1144046259834699888) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 135804450734160) (lf 5167947789) (lf 5167947789)) (node (lf 9372026984762366017742) (lf 1153018270220517424) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080579607) (lf 3252619) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544936) (lf 9297969755648862617644) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711868629) (lf 8707655913298387664908) (lf 16711868629) (lf 16711868629)) (node (lf 16443416757) (lf 1153042459476590672) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569869) (lf 954870333990141982) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622837) (lf 9372063005305799114848) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 8781442893991406600212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358887647)) (node (node (lf 1008894837821505688) (lf 107214866546746) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228421268288241696) (lf 1112496870838009888) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175128805) (lf 8191147090228696973344) (lf 16175128805) (lf 16175128805)) (lf 3277077))) (node (node (node (lf 112711552966797) (lf 3227987) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906218125) (lf 756690504137375772) (lf 15906218125) (lf 15906218125)) (node (lf 7449862223) (lf 6493920523659648335884) (lf 7449862223) (lf 7449862223)) (node (lf 13577380161132323242032) (lf 1062946276331094064) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10268893333) (lf 3473791) (lf 10268893333) (lf 10268893333)) (node (lf 33538661720085) (lf 8855446057362144362542) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376104027) (lf 8781532961585907662860) (lf 6376104027) (lf 6376104027)) (lf 2105593)) (node (node (lf 990879889489084556) (lf 1008913530189774888) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311931) (lf 98415686418444) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 1071938082557263892) (lf 70925010329633) (lf 70925010329633)) (lf 70927023743041)) (node (node (lf 88255274414894044227608610) (lf 1080971125838446656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 98417297195044) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 8707745996286051516448) (lf 7449976939) (lf 7449976939)) (lf 3359007))) (node (node (node (lf 149536802865164) (lf 3162463) (lf 149536802865164) (lf 149536802865164)) (node (lf 16040468655) (lf 8855247889082935050268) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 693631313797922828) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 999906875724562492) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897477251082) (lf 1080971123154092056) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417815) (lf 8855301948771138011194) (lf 417815) (lf 417815)) (node (lf 68725987057749) (lf 9445723834631716569100) (lf 68725987057749) (lf 68725987057749)) (lf 2072701)) (node (node (lf 10671579287) (lf 1035935128222482476) (lf 10671579287) (lf 10671579287)) (node (lf 95509714830349899919622172) (lf 1062947927746248716) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1153045214564941984) (lf 7305703371390492999706) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358969537)) (node (node (lf 6912548903) (lf 1008922877850550356) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172895966150788) (lf 999895880608145456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110016382146554406048989228) (lf 792723698397610020) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p30252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8281ac4eb0d293ade75b845b08ba3b0a819c3cd0c05400611683209fdf3fbc09990009fdf324c0938d6e903b0c1441d881c8f331e647f7879aa0631b7c26d47d391a21f4a7f9c287201917b62f68ff2a05f176c2ec85830b7940b60c1806e9ad335a46468c79023e332a6b4cd69023604d46c84d699b9a04a46b447ad91a21eb2815c3e908613a1673e87091d093b8616a8ee0a05327644f2875913c121e643c88ad10853f560b88fd4a04f0d2c7e850258e261802811c0331f9d40861418320a03f02dc0b0501b806a01223a0c7410516190a1abc2d5074a0d5a640d01b0266047409b8c80a03b0a1c76e501ba03604fc0958c72a03732540938d70a0331c34549501785aa0d5a2f7c5ef0d29405612d9013839608ea402c831100940460e181bf201f0d0c1e94ff98ae63fe27e4c269050e17ac7e448b9917219ea806c5eb0c85402e1f2844b007e0fe2804c03b0296022c05c500784d6401610682a8a00703bc05b47e191161f827d9c6b91f65400608e8c7e90533bb44144fbf87ca3efa7ffc07719e93ff618c83d08f7b22fc3de4887918a221a3e8c7d1119e20f2436c8c710d93fee0e581f49ff3199c36f87929fef00cc02647e590621f9275bc8b71d6a117c75848b788b2115c75b4863916e218a7fac4f502213fce0e7823c9fe31cfc3214fef8d5a1cb27f6c3eb0d293fae12d8f2e882f051c20b80629fd303dc0244fe786860f427f2c5570a153f8e16d81e49f3b0f2c0e244178842043a20ac417082a3e727f0c4810a1920ae456882a8f6b20c43da4fdf850e01c23f1c8ad0fc521d646888749fbb08340244fdb850e17ac7974fd98d6e1c9a7ebc3e5089600fc2d383fa9fab022c3974fd388a601ba7e8c5eb04793f3e227815500c5154636886cd0aa13f3636886cd0a9509fe13f80708faf22b43eb4fcb839609a27e4c1cb04793f1e30083cd914e21ea1e5c3cb079a0c827e2c41f1f870b6416b80229dd73bac30045b78b6e102a401c88510053f0611680ed009d3efe021844709460fe27dec44d0bd210c27ddc17502f20c827dcc1ff1d9d3ede222802700b63bac2ff48a7910a229a7dac429085e15322a1c6f70d9a1e042a187429e8f1b341d38f468e8f1b343a34fb38de61c9a7d8c03907f93ebe16980a9067a0bb242ac85508353eb641f88589f570e841e94fa9899e012a7d3c3431ed70d0402448d79ed6235a450c8d111413e961d0878307b10d3e16680fb069d3e8e166834e9f43236446b4f9f83720f5a7cec08501f920fe468883e9f3703f47ccceed0f553e5e3da8831108d3e5643f88cf10ad3e4e077804a9017231c4054f9181360b8a40fc8d9103d3e3e0948d0e9f1b3474631811b1a1d3e2e2cc86949f13030c23c84ac9f0f025c7a6cf4d05c53e1632d86570ca23b1a7c1c0f303813e0624986949eab1b0c1958f549eff03cc0254f578d6a3d5a7bec34107420af41e94f7b815a147a7bcc6c30d3a12ac36c886b9ed621aa7bbc2090bb1204609e8c808f4b1e9440842e385960b8a7bac6cd0dda1d0a7b9c8d510c53dc66488c8f0822324a7b7cf6101ad3db616983390d720bb27b5c8d911811e863d0882106993d7619a86c31eb91fd645a87f49ed30ce41e94f678c1e1caa7b2c837118b231c4624f6381b23d863d188ca85e30b4c1784f5f8dda1c9a7aec2170db23d6e3fa88b511913d66169833905d93d5e30587269eab1b641708f539012230a7a8c49d0171343668681291a913d3e35c872890731e9441c47c9918e1f2244dc8b511353d367a480d4916f23543e347a78f4e22dc33d4f4b9e6e1f127a4c7c7101323544044f478df21d1a409c7a710260c123f9c837118e1fca44bc8d9112d3d1606a8ef5860a3bd43e248b3916a22ca7a1c68f06413d06199821701b21fd445a87ca9e7f1b341d587470e921a3c13d83208f9b03cc02747a38f461f3279ec2d50d9a1be434a42eb85a60baa177c2d305dd3cee077804e9e731b9c1a6c2cd06993cde46c886a9e6b1bb43a24f338bd23cba798c57901d6054c0e34f2f839608da796c0a11e57210c3dfc8ad0f7d1cbe277810e85d30b4c174472b8e5e19fc39543db8d6e1cb21ebc3db06120f5a794cb13167a1dc459f4f2796322d043aa8b429e4b022c0874f23807e018a790c1511e3f00ec0314f1d896a102278dc8a3108322fc4204f19862e0f4a257c6c9095d3b6e227803b02ae018a3fec03f1db509c613883050ffa231c40b440b87ce102a78bc03f0896019278ac26100c93c4e0378071009a012c06683a9068e3b8a788c33907a93c3e2858f0d8f623c2e45688789e130f7c21e858d00620fca783c5e308613c1607480b09e0700c41ef83f303c63c0642287ed910a1fb277fc3a906413bf600c8efb8456013277cc8d51171212646788489def19342ff4ef591b2204a779c22100993bc6113804c9dcb0eb43768ee49ddf038c1904eed919e1f42775c8a7110a1eca774c7af0fd322fc3f4488991162222255c47909553b9e280819f0ad13b9636685470efa1d1a771c6cf040e0c82770c3a70df20d5a76fc6a70bee164a76ec46b00e93b6e22583fa9db30e2c0cc83c28c7b1b3431e8ed7841216f276ac4bb018e136a2c9c5810b253b4e19282cb03b60db41704229845208741904b358d8e1b2459a4ed1864a0d641de4ecf8b0216ba36ac6c30da92946192832f14a1) (ReplayFast.packedGroup 6 0x18122f9c485005e11043ea8eed108221cc7ea85f30a19206e3e88fd4838740740e143ff8b0e1ff21e7c4410e12195c30041c39d1e3a441ff86490c9a3a4c71b83cf1036045c0e1481b9d223a3c1ff864d1c6e192474983cf03863a4474783ff0c9a38dc3248e93079e00446648eb71d0e0f8482c8e8b0882177c0a381511b1e351c02a84e1010a215440b8ecf0f8621cc73d881b005e12140e280d101410ffe0088cc907fe045c019883180de1c0e20e806287ff00446648e8f118e0ffc7918e7b0e06242c492825b1c2a163448f85cd0e1f03cc02847039d1e3a442ef90591d1600446648eb71d0e0f8446383ff1e4639ec38184411f711c0e27084df1b1e20ec74643ff918e00446648eb71d0e0f8474790591d16110474885df0316051c0a88d8f1a8e0154270808510aa205c3e187db113e040407e86010bfe1c3c1ff8e7b005e12142c680a1014a02fc19482e1101e12a63d180d887ff177c2208eb71d0e0f8440b889f0bfe161c300870f0e060e4442a87c31096305c60d844b1e2e00fc1ff8481069a096c41188251c2a1f840168589014220c405f847b095205b2463d0591d1600446648e8f1d22177c11f8f171cf6231c033841d00dd231e0088cc9028e05446c78d4700aa00bc46350598022408c66441c38afa070a826c8730a1140b624083f889fb110427e4f1b8bfe3c6c7ea4f2580663c927dcc817113e17fc2c680331c2a3c9612d80609e47112c7914ecf84ae3c5a463c3df1d1e11040088cc9028e05446c78d4709c2121440b883d10e63f542fd850c882b15f426c427f828a3c92008c01108a63e6c7e9801084070efc410883480233a3c46384151d16111402b8c19183a40b40b2817b02e23a346c784df025200443d588d100b6351c01280291f72385471b80e90092080c1128fba8023105474581291d1e111402b80531dda004407f85df06963a44143846b04fe3b3a816c4151d163a3c222902d1c6e092c8268ff320ae351a826ce8f082a3a2c826901d1d2141363d5844500a6177c03788d588d211947468e8709be23527dcc02500523ee470a502d84ea01b27f9c13b004e016a7eac48507e93f0600781e081c7038c114481b8aa63f0428544fd9142206c27e860080233bb4270801101f93f4626f88168023004440b4fcb810a04027e0c7090afa3a4a7dbc0371f6d3ee60748fb7844201227cdc17b1d1a117c7ef8e909f13111c02184a307fd233e27388ba882b3a3c222805718323074467904d082a05c46c788d11a8e03a480d82031f760d047984203851a081410d820300e209a47aac429046d10562bc841501e606fa78ec46500e93b5604580b29da316e41054ecf8bd63f447e582389d6f119403748d984460b1a20ac1531a8e05246c78027022e3a3c22288cf00b61eac77688d908a61054473c16500dd236608b8e8f088a054c6a38027119e016c3d581491b1e014c468806f08d211ac2328e8d1d223a1c27385df11ab0f8440b48d387ce4162468c16502f622ec2738e8c919f3a3c463c24b209922fe0298fb6917b1b4476a48bb804e3e6a45cc69f1ea91d062358740916f00d47e048b58d923e22448c6c71f7111862308f1c8e6f1b1c76745b18d8e16c22d9c6c70b6516be36385ae87e30f7c1f843f587be0fd21f9c3df07e50d46166835089571b2425546db8d861b6a36bc6c30dad1b6636186d8895b1b2425646c58d8a1cda39cc6c50e711cd63628734880f0f84203410380aa040a080c055020103fe02a80fe88070f84201440587c2101207ec05501f90b8616582e085cb0b2c172488f870e3b4202dc05300b5222e0a28fd48b6f16dc75b484d88d63fca41dc469205916de22a88b688c7118c2db48279076209a3fcc83b0ff11f3e41d87ce9063231c42647a9918e1ea2417c831105d1fbe41887ee8fb720c43ed47c390621f0a40dc8d11035011e445804690e3222c43848679116219a3eec88b0fb9221645a889090ff235445c485f91aa234a429c8d5111d208646a88208ff723643fd47df91b21f7a428c88511cd20b6442882c88f722fc23d4817919e205a00ac8cf0029213e467887e8cf722f433d484d917619ea23dc85f08f5106e428841a9097213c20d481b909a106a40cc8530835205e425841a860b206c182481590320c123d4c81706091e7e40a8304808f1ea402340158f3e005282ec03907f53ec61f28fb09e6b1b3479a4f7d8f063df2207c3e7081d1d0e366874294a30cc4528474b8d9a1d2a3a2c6cd0e890fe61f283f88e931b343a4409385b2024a176c2d305d93b5e3678ed68b7b1b3c2de4ed38d523b4a206c3e7081910261f384088b0b0fac2c243f787ca0fda1ffc3e507fd0ff61f283fc87f70f941fd44bb8da212ea81ec46b20793cce12e8f32966b1b0c59a47fd87ca1ff282dc465115b09d40384883915a220a7cdc053024202147cd805a8467007411981129e5f09547975035844607ca276c4ed2069416601b81cb0045415e07480350095415601c8efaa0a71074213851ea0a309e419048af910a22ba318c7330c61074e0e9809ea09f11ac13f504da08638da825c04103e5412678d85fea08f00cc0315045888e0f9424c803907f1410e07990418456014281fc5eb04ee08da77cc7130a1507e6182867b1df220520f8c1f9003207c281ec28900e140ee35a872ca0730cec058503782fe)) (q (ReplayFast.packedGroup 6 0x306401d8f929033091440c50ef88a2235240cc5df1032385240dc44b103543b678081e0a1d74144874c18500dd206645388189c6f00c42c683f4983b07b41754c199992306460e8033009a012c073900121ce10746648c1d183200cc026804b01ce40048738e37217a363a873c06f075201c2872c469030e01ba871c04b01ce4002119c233004543860ae80629e2711947894e8f80663a3a748c44f1d1f053c0314e8d887612144688879104d39ee19586d69c6f3324019806500aa38dc73d83df1a8e00446e5845308d211ac7468e9121ae139c3eb90e1083610f474750e19992177c74750df818a012a86ec0330095436e01990cc88c30f9c23050d7810a43021d3c6f9074e1d12468c02f11a138de664801118323074225803f208a3a2c816806302ba20ec746804d1c6e11ac037817f0302400271bccc9007e1ff422580650b0e00446e5823f1d22435c71b90db1d1f097c74750db88823a1c1e68826a1b3099403250d79992433612b8064a167169c0fa4e158b1a3a1a664ccc90022372c70a84652199385666480111b9638540968d47006a046c6c7808b026a3a2c08b90b2a1ab15bc28e50d3889a185a7f4c18700e53e6e10681dc9c2b385477bc0351f25385666480111b9638548664e878bbe3bda70ace871a8e33240088dcb085211a47468f9b1d16110c26f85591fd239ec242850910fa1ed470a8ff29fd300446e584691d1a3a2c2ac84df1992110c214841d007240b4284887d0f6a3fa27cdcd47208a39ec7cd8cc90022434c6e55001843e4002867c0f701ce0c8285ec04b009a03dc073821f20420c840c0806c9c2b3854664823f048638dc13a8efd046d3fa66648e15005200446e58c19183a016c03b823f1c6e09d411c806d046e0d4c0bf8019039a0c841148fe89f37332421f846b1d22109c20e8e1500521634128805b0f661ebc453884107ea120485e4e879a8e363c8678e87010a0f8466480111b963e6c869ce8f00ee38dc839c27520e54346068804aa19f33240088dcb219b01dc03882751c6d432e22f88169e271024789840a9c2b432c70a505180de41440384f9b999211140088dcb023611a47cd8e8d0fb64302865ccc90022372c03b8ef31c6d425684a805a8f871f0c43e50c9819e4082863c0f705d943160e5825d03e540861409020a18706140c38320a0a30ea48284f9b9992014c229846908d63a3474884e70bbe2152779c0371de5209e2ac8f9a8b37022c089449587f20fec2cd84948cf7209c33d50c182ce42fe27380fca17b11140088dcb025a177c45f86030c921bfc74985770a39074e0e98014a1770a2c0395037830240da432c88510c942e640987f1042d3b560778ed49e7700d479d50b7810a028285ac08b006a42ce24e90b181de02ca857c5a10ff9099e2288267007a01a2856c7bf0f61429e3de87d4802303cc0088c19183a4104028822d043e429a855c0b10d7e02ca854c6f306ad429e7dd806d037a06fc1ce857d07a542960bd90a388d201ba850c46b207a427e7dd806ea13b154c0df509b893a02d284cc579037d425e2bd8522a12b3e5c1f950938bce179434a5091816202cc847c6bf05d5423627686950bce10c2845c2870479422624085790a3d412e27c8355022502ee82582ec816b02ec00b80b489ef13dc34a5087889a184c815c7230e3613b48158694a10b05c413f42c38242305a008c011058641ee228906f8066235612f806491a310ec83742c3999241ec73d843f0586235460c84651d6e102c20481711e26363c01a88d11a8d420e2328070a10312f4067507384b208ac33682c091ab3f7c743907b1cf63324015843f0586045c02d87af108203cc3d88f0b0f5600442f4805318323074748845d0096014401a822b043e08b46a38fbb00de01b420e828321020fd42c388d51d1615e40e283d30cd641ca840c481090a3a2c2bc81c509b61b7c1e9507f81e641f601b804aa0f7004483cc4490b42417283bc039009541d61148048a0e71c84309507180723dfa837c48507e141b636f857d0f39235623488d51d1a106428685090dfe155c309866b1d2541ae3ce879b20d31bb43a55067874e1be43a54f8b8b3e3e2a832c7790e510b0e008823f0586418e22890618066019282fc7d7083541662c386168587004460c8c1d058600dc799828305023bbc02542c3999208fc0088e15048638dc13a806d035a19b4161449f89ce21543ed80fc892b125424f8694a06306d40254fd389c204027cdc4df0a113bbe0788eee9e37168c0f94ecf8746405a425c0af05d9206e01c84a107f1070e35b87288023004422981c2879f206c2f941c39f363f4c0084013805e3c6a008ce8f20be41647458e8f002233240098f231cf610f41ef81c302f63a340b88d8f09ce01540b2841b109620643eb8841114e17cc6a3803b00c208fc12d82571c2a38dc018858d079e3a4c1fa848101d6306e2be90308be7021409280fc8027070c0bd8e8d02e2363c2738055002233240b28e8f022e05540a88c1b1d16351c3ed84410be6363c02a87d70fb21fb478b823f04ae096c71b8e15005a417c20d8ecf054a004a82fc5df1d223f7e2358fde9f731bec1ab401380260ffc0f045f39cf60f7c2f988549d9f1f6445383ff0bfd306e08b814702a2363c6a38c17810a03f248fc0f30afa06fa485c6bb0949231e22087090cae) (ReplayFast.packedGroup 6 0x1ec9014e3f984201e46694c238066018c381841d230d308674980331846308402580f31baa462403e841d21b638fa901d0431c7d48064628822a3ff043c8fec42700dd434e2f490d2a013137c2854fed8862363e1f48fec82af113c6c781570076022c27790090166149435c833d04b60baa86bc11921ad42de08c90b6a3f70f8426f845b102d47e62a38746a3ef16841fb4fb98bd208da085c10b1f7143b687683f2a2eb00fc24c9174a197137c86551f5835e45ba7a9d1dd1ea645328c5c555228621cc8c551f3811604328f8c4b70a99445613b91149ad304840928cfa990332046b451ef8a62036a312c2010c4a1cda8f6c69b066a1b5a8f5c37903b60b828f4c61f0e69479e24e82eca38b0e4c8e251d78886475a8f2c4cd0161478e40f88069cf71a7c73d51e18d321b5a8efc6a505c5477634f82e0a3b70ce48ecc6b905d5475e27088baa3ab189c3af86eb2235474e3738fa2a3a30eac3a451cf8dca1b1273dcf651cf5473641991cb9f421cd2774cee903c5472637586c4a38f0cec35e81eb05dd471637585330d89470e19f82eca3830cfc35982ea87030e048dfc82b0f613d6635f80af1eb146f6222805aa3770d143bf8faa906305c40a38830a2770ea489d50df809a437c80051b987661c343bb51b79d02091c66e51b59d46467e8cf8e4900f601f466e913f1bbd46ce01e91b184b601921bfc3b306fd46be2328eb708120594253853ca35b0cf41744209a1063adc1d48409081612e410491ab8642433c8d4c22d00a1469e03e8ddea34b108c11d51a3885a008a8d0c24d00b5467e1158ea3233e1c3c6ef519184ae46428cfc0791fee33728cec6b31f5d466e2a981c486ff1c341bf4e8f889e3a3a8ccc37d0eda0e020b7c08f02de043a2d4c33b05d116762d4859d0d29465e19582e4a32b1c4c2ef8eeaa1ef116421988d11f5a43da8c9c333041d20761668391103916c62c085b0a0270974809519184ea464403280191eaa01c28c8c41d1159463e270811f01f9463609b85592317137c2208ef8a31301c48c3d0e72275461601583f087ef12641fb44918922357a6abc5a30c29124622a8d5708ae118424850f589d2358e22690f49833113460c467589d23ef2248cd5b08b2358a245c4910cea122a880c3292201036e06184aa81a7036c17c80d2882b1b7c20a517588960fe28b9d17522e5460e46686d8a3030b7c576517f85be0904530517d827204b46e8517b803a006405b517984223d6c36c4ffb9ff609a28bac3b522e945de1d0916ea2eb0ecc6e051739ba20ee471e5171825a04bc66741f98b0207e2547c46508112a265448a8b07de2a3a8b7c34307a945b636c916b90a6230a118c23108613e667a982e487ef111c1fb4ae18d3a1b5a532c5470f530eb43a443778d860cdc05f87a886cf0dcc1bb836715c1298e5318ab714c20d645324ab794c60d741b18ab69ea310f42198cf2958b0b4c16c8f50958710fc21c8c28957f04047cc805a94d70b4c5628a6b157e0dac5304a6394c62ad41b78ac294d72b141b2836314d545a65c782df17ad2b1616a82d3158a2ad41bd8a62a2bb386465f4ac995922b5c2398acc959311c423a8ad08c0b18145648abf06b22b12302c60515860d9455b460586be0dc455a45fd81863de2251c0ad22b909c61008270882717f420986048087054c25180430171459e37383911182207c1a6516587e63c040f251638fda1ecc02d44ed8b3213b226ac6d10d9613528b0c0cb0045073e16b81cf09d9457e0e5803703e9457635f82ee9bff094c1288dfe9c33386471e824d1c15386612382431c31456e1208caca2b313b438f849b0a41455e38f86bb0a41455624d84eca2a714bc2555151805e448a8a7c24b048a0924650514d8d3e39ea458c8c51161452e36f84d8a2931b3c366863ea28f01040585145802e033a8a1c5df08b2205a8a0c24b0c9a180289fc0f321b91fee42c883f11a1149e3fd87f08a431484210852686a70d4c1aa8744a27b1bcc1ab513b8096013410290cea27300cc86c4eeb888a3bac02d513782921cba159c2b3046d44d601c8f12a2671c4c28645f389c217ca898c5e9047544be417887ca25b1f6c43e512b8f56016a894c3f110f21422893c17100dd44962288f1ea24710cc1f8470380661c0c03850d988a24362890c46b00e1447e02784c708113d261728f4901ad44760ff82148c3b1a6c36a46158c2a108c30e47f3842e1fcc1e14eff817e064c06c46f18d1e1a141048efe8ddf1bbc3788430a2370e5c39a5119851605e40395117889e055428f51158bd63cba889c69f0db144463758fa2a21f0e6c80b510d83720f52885c6a3065e0dc47c851098ef60eac31d8f34a20f1a7406a8f610dad44161c683bea20718dc3a45101813603521abc10506ad3e5622b84771f2a14ea87fc6ed0e8d3f9626f8fe4a1fb155423b50fb8de608ea130c26100d143e61d6874aa1ef15843278476a1eb15dc60c50f3902e227c3004f15807a3c527dacfb50a960eb43a24e8b8fea20326e5c14909de147a6c7c03b02ae01a26a3c4930936424a664c7210af6148c21786128fdf1fbc4544c198e42147224fc085093d08ce2dd8320802333240198c19022e00446e5806300c2107c210844f1d1604c408f8d471b1e022c1194c1d8d7a3072845c5eb211543c622880629f271bcc80b4c199992))) (q (q (ReplayFast.packedGroup 6 0x22dc79d80ef041a087c7d688c719ee1b7c33384d70e8229fa0f1c3df103100366bf8cb919e63a4c6538e37001a193467a81d384d23ac2006c48119e632e465382450b1a00c46788c931ea20f7c008826907623ac467a85df08f6227c45188a50f7a1fa4415800d1f8e33ba006c00d2416319a006c12f05be0e0c0f181e50e16002c006800f19ee074c36f857701a2136a758c46b050e17ac76e823702fe060400c81cd200242340274e2790e64632691c21f0b72176261dc3df1c9e338c7598ff71846314c21e820d044e114c234846b1c4e3ac475a824508f6177c3f7889f001a0e0461d8d229ff3113c8d9473f8e7e3fe26bfcd7f08d2104410483ed18a642b26bfc209217600cc629841d00ca08fc235842908a63fdc1168227043e0834025841108660f7c77b80e7219e43548758e551cae36e47298d351afe458e2ef901aa1d71044875807d1bcd43ae20890eb204201b41d2823d03921fbc03e8da88fdf00c42c6847b0fde07828aac38110ad43ae03e8de8a1ab00cc85e50bb882208241f690ad9ee201f465b508d81ee433c81b90baa1130b9c0f74fe988be177c21e83df1ade3fa46d5501b80aa139c82f90d69fd311ec7e8c381113d3f1e8c687131f8d3eb644f88a31dda1fa47e0918e9f0704c47c14f978e662c727c1c485104d3cae2778110988315dc6204ecd864240847f4438180aa0e02757c4f5242d37f61d281889b9b163412285fe8413119410448d3a0020142259cdcd0c5d024e2328409096612e420585bb006e089c469804f1e76024c07b9037204201ca6e6c26b2105366601b8f129a4736640a78eae9a370e7c1e84109874a04240c44c5380664622620c52322aa148261dc5b71fa23ac25ffc13302723482163c0371f8507c60f88f6d058d2fe6099813f1bd52fce0b1921702bd2f8e21f802b02522f8c5f6cf0d00b52f8e27081290a152f560998bb4881f1b3c368840e978b05c40884bb5976a04fc09d8d1a976b373409c8d229757016c7cb83f0974b03a480d4b9591a23e5c7f94b8d8bd2096430b4b4988b211546f440e1830a12dc04480e1019d2afe2aa85611bf929a6226908c8fe704d4413472f889a184c217851c89f31074907449188ae0e06273881685ff19b46ab42fd89c2137c6ce42fb88d243aa07fc4e702ce03fa179c5e904ea08e2168c0351df50b3e16c82d502250b2622c8490808f15742b38ecc802b0b24226801500f629a45e240158e5e0bfc03c82c90e5e08fc16682cb087e00ac12e82d1059e011c12c801509f21bfc1c0805a802b0b24226872f047e0bcc17e82fb059a0b2c21f802b0bd209648528bff08ae13e402d91630f661eb400a85870fda20b442c84110c263eb41be86470fe6466423b44f98272049c5c6888b17490bfe12c8bf285a309645f142cf84b22f52023c25909f1005601583df00a60b3c16887ab002a1ecc3f6872f047e0bfc17e80470fee2afc12e8bd4957f0bcc17e82171f591cbe164844d176a1cbc03d8a6894db016c8df837c94d30b44166843f0056004412390a5188229a45d5812709ce2afa534c2d1059610fc015888b172a422409c80a5215a016a397d07317c62ed4164844d05a20b3421f802b00a62fcc8528bff0e5e2e9409384e702021f5c5f687b10e3617a402d920d14b7072c767472fa14a2ffc5f180f9029213bc0b8872f240605bc0888eb700de024409c846b0976419c5a48a5b14d214e45364b4997c638fc90642c9976a0b2403d82cd059610fc0158c3b002204fc123805b0f661eac3d7882d1dda1ef41bf837d240e435462983af17562e542be8171028a3e0a164cbb520e62fe45f98be3027e2d24164843f00563cac5d292070faa1f5c3de87b121aa016c5c6920d006a03a479981cb05020a0c80d822524252fb622b83df0faa1f5c3e98841083622042ee861b0b0e0fcc2088471235e2fb2795c1711d6e2fb407c84111e5601bc2139202976b2ed403d8bc580ee2f125dad07309f32ed403c8bf289ef13e427b4ecf84763b3c11b5203974a42145c65163887e00ac12691632405486e00d802103dd48662348074a42f022c08a5215883a10a430d52138642427c04484250045484635e82ea94ff1b44066832094df2a0c53f862714dd18c622f8630a1db00c4876519584a646527a4c3291e910f3e01783ce8027110400951418c8e2b2255bc44522810d9e1b38ab6a28710dc8a14cc9889a3322883c337220d3d4e1958f52a3d71a848f5510d8d361b626ffc24b1bfd385619c910c88f710f470a43e387c611ea7eac02f1fa922e616588b89c7f097471f51f5873e47d28eec32b23b947261c991c8a32f1a7c8cb4f51887e3d4271bc43d1c6d444e1959112a2230e4c888511988d644627f9c4431fe5412621e904907e5404e2f4901289470cf42514faf8d723eba907c4290c3102ee05d81f0a41b091c1268bd4a417053485a5209882200427cdc7ed1f35481627781490a4542260a484ef211114f626f853ca1ab12149024f2b805604ec4688f2b21a9481e09482d1059a3f4a81ac0372069481616882cb004e04ec0525203859e0b2c01481e2a1ab0b44165848501493eb616782cb0052077270ac2451c293c6e27490d49de33eb423b4e8d82623a32071c04b01c60132749c0371de138fe01b822703963c6a6eacc211d25334e867804e984330846698e3f1baa) (ReplayFast.packedGroup 6 0x3a3c72d918d002112ce0198bf50ccd0a2e24f800d09661d047ef8bcf0d2216e40198453083a11a4032823f051600422dccdf1118e36aa145c28b0c9a38bc7618bb11e123b6c747883d1abe16e46d0428b887a0a2c5d885df1b1238a47e38e2a976338bc75e8ec31e1221e48c6428b887a0f7c76d8e8f05163c246c4883d0bbe3bb46d08d5f21ae3b0a463c5df0c9a3622348c03307da314c34186911f86361c5ef4103803a020c0814741893e3a4c65384b3001a3c2442288a708f61d02333c469231112ce24f8cf3189200cc7898eb3006631247668fdf1d8e11747fb804b18a6308c10683471b9a087c20e84290ccd127e00684b301be127c46347d189c2450a381c5df1b11127e3e8803308660fb47ad90dd01ee039c0778bcf1fbe2d2424f8bb12041127e01983df0e0601c40368117083a1094214816500ca3f0c11f90d51fee437c10683a5047a07247d68dad1b62345c6b285df00aa127a7d6c58d21d92f3e86e8fad006603dc0738283179d3eb603884291fd53d6e01983ed08d243747ad8c5317631a0c3488fc31b0e2ec27adc0f708d201c487490e500662f3e1408bce9d9b089c7fb4eb586e23d4a758c58d116d2f3e190825b179d023e04780229b9b11a487290e9200136be2c68a2a9b333d6c36b4d898062163412290488fa300cc77b8ff70096089c073807d1b3240048c490e508a610742358065047e43546d7864b1cde383469f8d891e121f4486b4daf88660f7c6d78f0900621634420904910b6177c4268e6e9b5f38247068d79109a177c8aa4d9987da1a0c3488fc317ae361e2d5858d13d935fe22a84571ca5348e2b18e64979f3f140324add83ce16a2463c0df001a231c5e780331dee3fdc025822d043e089c8678daf1a4e37046e882e905060b7c0368add073e0a4c5724ce388d2314a463c0df118e01f47368ff7044e382c0188c0500663bdc0258c231a7a034408b90d51b0e38f486b808505be1f543de809e918f11a403e8c0518a5138e22791b081bf138c4634089806a037c04480b28437089410d832089c700342718e93193e00c42c68fdf1982192c2ef8c3ba092093c65944e3801a1964749807d191200c42c682452092177c7ef8c9a87c7138c1f14c178baa175c36f8670978703141904bc180460224810410980e210942148469004608f403680c981920422259c3e7096600cc7e18f128967231c2078465001a2f0464f8f0908c6102c2d684b297830034207807d0cb23224018858d048a41242ef8463193522de2ef9048846722dc119840a909b115c2ae84768f2f15243cb47e7a0423c7239fc037044a4222207c3e7058e3662206c40d1e3a0e7c1d68796881b0eac1ce879681271194207400d801a1b2c343867d06360c7c36786d107da024c5b88c4d17ee00cc7fb843d009603bc1138b9917c216ac2c685d3030a21147ea8e37187e120422784d1208e15dc2b7814f0ce2062480e4185914e11ec7ef8c5081271b44367840d08222f0c03e8bf080e70924812400d909a01cc0198ff7009608341a3821f044e00346248092801b01cc7fb884d044e00cc0068845114e06145fa8fc317be109423d8071050e313a0c2c0731fee2134113821f0066012c1a3820d0127314c3f38c2280e72134006883d1dda21144538f5119e632e40498cf11d26329c2c6824508f633d40398dcd0c06195c37f873f19ed01ce2348b6d1926106414381d300e631fc0b28187030a400479d8c670232305a049c84d0126338c5b68cb919e63d44006883d1dda21143f688a707be116c7498ca70062163423d8cf517820e040e98c7e978311ac6798cb9194e09145b68c9308320a1c039816503a631fc86b8c671e7608340f0800f0392040e813810281270f9c232809318a600cc7e14093909a003442288a719e632e45b6846319ea11ec0498ca6962b09a411b484d909a35fa463cc9900fa32fa259c845115e231c660864b08b2177c25948c7908a229c03e8c9b08f63222006c00d109a2db462486910d060b4c1f680331fee012c7e180ef044e2e5c5ef85ab0b1a1b844d7484d882221345f7807d178121361f38fc300662d6c03e8b52905f177c32690f2905720bc45448198e6221323f7c00f0149055e24e8156801b35fc00680331fee308c629804b041a087c113822d0fcf114c20e842908d211ac333c065047e034408b8ef701ce433c86a86671bde3b047168d5d1b3e00c404290d70faa1ef404f86e185be0042333c3df087a0a2c3338dbb1cba398469b91631b01199e33381c9204208f41d2806c8ccf163401887ef03c237c47618da11abe1f9c2dcceed21ad078e27381e2851738bc7158d7b1b56458c697400d841235fc61d8cf31972003440c8c7f1d26329c71b84810b72191c32b864d19ee33d436f85731a46136c867828b030e3b722dcc48119e6163402a84691972324c7a885b919ea11740f184e119de15bc33380f701ce4084038466788d232e464984db09a61b7c37084b719ee19c4766902107720c5c0e6821f04160f642e08b148b73120423482870bd63b740b28187030a199c8008cef0ade16e486781cd1da116e626d84d30dc2152453f85b90c890a261458289219d206641d800d841235fc61d8cf108b600347a88cf3197231fc02a8cf109ce3a4c65381e30e833f7c67a4667850e3b742f58481048a1634018848518ce)) (q (ReplayFast.packedGroup 6 0x2b02005c84f09ce0e043108629055214ec1d7919a80131ef422d8403080e002c00481e103ba163c2c583ef05ba028406c87c507c61e9a0c3c1170242043c6cf410380260034081846501261184204840b097237346f78bc71bda118c2dd8df1030e03dc7498fe9206e1f9a58ace2f1ad235ea0e9c5eb1629040e009800d087e00ac5f8824b1b9a37940818df1030e034407781d317ff016c144cbff0021074e6908df108ba092c21f802b0f661eac3d788a710921ef4743847b0b0e36ac1138c170b5a457c16d801117fe027c053800907de10120c3c24b087e00ac83e8dab0b1a11ec45188a90fd221043da8e3700b63bdc0288d21041a02740f241039b9a004c5e48bc708d6040c1448070820711ac6e68013001a2fc45e48bc7049610fc015810300b63bdc81e806f00a234841168121206e35ba081cdcd002600345f881871bda41f46d5858d17922f1c125843f0056015c3d987ab0f5e1fb4776884107ea0a1c2408edd03a605946b784e702060b0c69080351e7602dc1068fe2830f11ac5e48bc700de014487481872001373603b800c896f15cc25b914a9a6b3b0c23d8e2a990b2f7c5f0900097e3004c00685e180ee37ba272c5e109ca205a381c4ef0229124608d90c080271c0c006843f002611940498461081212e4248905720fe03cc037805102ca05e40b88c85180a4002248c0130e06003423284090972102c04985bb00f23adc8418bb7075246aa009cfdf0e061244208800d1caa395c5f88bef0c96177c6e6905720fe03cc69a8e0300a21634128821f045a22fc0098fbb022e42647284dcd882201e46dc4d878d6a16aa6bcc47d097534f607b8a7e979f0ce41904491801a10fc6c390a501e61c0c5e7849108ca024c82b84091d6e41fc02884b902ca05e40b88c85a0022f5c1288c0089232f3c3818d87214a003402b8d7f1b9a3f7c6ff84910caa192c73b857d04d24502248c0f300a208b410f8f7f002e3bdc852843f07da12440b2817902ea05c46008689990a400453f85790cfa1a2436584a509ad30066008ba7119e2e3a248c43f00561244784884710821ed442d805b08ee045c84e4491887e00ac02983df1c1a382469585df172a381c2bc9137037e35e408b849122552f3e6c38703001a015c6e68ef722ba34f470580f300ae38f41348bce9b9b41fc6c34d898b0e176a6c3c00d00561c0c5e98fdf00f2370c32585df1d26368c2c6825120912f4e03c8dc08e0701ec006c00d227e1c0a1e7c4e1079d1c0e381800d1ea233cc7ef8cb919ea2f4c63f864d0bbe05c47bf905720fe005c6338ca7226e1634122801319dd2f4e2ef83df20fe329c23d889f1aca4294678483197a620c26b4c5df1acb117c1c04d0982f631146218fba9a032ecc89685f2879b0f342094cfb8c963ac263ec8d110f22eca61dc1651d6d14f625381650a792f4e00b8171028e47fa40cc165103214fa5d9c4e1090a04942844b798afa3e72381c00d227e0034381841116f22ecc22b8bd316ba2d6c5928cb697a710cc208865918762ecc5e98465081212e4049843307be03cc037912720fa01440bc900116ae2e0c5a7847b0bbe3f425e9cbb307be33ac07990571efe177c83e8c65002e32942c6824508f6004c44f8ce507022ae463e4bb397661194205846101e601bc2dd8051045a2f4a61dc46316d22d9c568c0f315a12ece8528ce696f32e045bf8ce9164b03cc569c051149b3adc841822d14992b468d490a08e071c0c65f8fdf1982192c0068703197e3f7c66085df01e62b4483e8c9e95a332fc018858d18752b3e232840a959b115c87e4ab982e244da526c1752041247e77888d08e07293477b800d214a247c32c8bb315722b343814ab988662d5c5bd8ab916e92b361f6867d0d0e1a245bc8b4d16b212942d584850b1a2c92381cbb3001a03cc48f8659214a09a48a7805115a208b42e690a1159e1c0c338858d0afa32a42aa8acc95733c242aa84571de12a961ce83d2949b0034079891f0cb215e45d98269229e3bdc55c805115a22b345268329045a087c2e885cd09b22b4c56786d10d361b642c688cb16ae1e8c7dd8eff1549321610f900114fe308e36584d897a72df45bd8fba8e0732ac3818d02923f00345e9891f1dee31b248fd0a51a0233ec26f855508ae10cc24288d110862104785885b0a1211dc08b8d690cb632146848171123d2f4e5d9800d01e615e41348bd302a62e94798849d068214848ec80b497a732b4667824118da2f3e16f8ab980a216a455c4bb3a0fe00325d8d119207a3bbc83e48c7876637ca44cc5df08ba205a448c79107ad1f462bb85228e830924389882e8d230e843a44645a25e0e0a2cdc16709ce14fa24fc0550fa10d5e1dc87330eed0a2e2ef8600830b052c2cd40df90fe2264448400d801a0a2c06f8b71189a2fdc1ab8be11e12061442240df8516024c36686d1001a10cc06f80330c8a301c5dc8bf108aa127c605864b0bbe0d5c5ec8f0900621634420904910b608fc426847700ca300c2a9841d0842152a1abc0330d0a0d5a322c0330d0a191432c849f00fa2f4c2ef8d8917660d5e12d8f2500ca1074211806f06ae4052322c07d17a116e63d388c089671cb43ca449f88d61b3436782870bd61912145c00d07be127c1458cb91cbe36ec21e8fdf1cc2177c5e78e051e1220f44218f0b0966397422f83811b02) (ReplayFast.packedGroup 6 0x109c2148469079219bc8fa82bf047a0e940c48355020a1f8c11f82c10512104403c8dc90272347a3f1c427083a414c7ec8522858300ac21f805b0f66229c33784cb0a4a1bfc7ab8a89058200443f18def076a3b223f1c64717fe163420942c18f66229c21f82c0879308ac02880e71dfa0b148fa83c9047a15dc23d86df031204148ab840c830f41cc115805105a2410c779843f0056413c13a807100da10a42348bd5030e19bc8fa82bf047e016c3d987b1114e3c2c3f18d291bde357475d8f831d8134a6008864717fe16342ff84130bbe1c4c75e47e3805610fc02d87b3114e0b0620880791bce1044694858d1b51061e5ea8165045601440688efd087e00ac1f682c1058a08fc1d791f5047a11ec36f90670b0e13f43c9855300b61ecc3d888a70fc63c2c0d48d291bde00446f58ded030e3482694c4111bce14dc6f44bd585122ed45ea813508223a2224bc4ef02b1023624b808d0165349e8be8d270266352a0f8c26303e1345e16f8a7683e319b411185a303e20bfa684d0fb1d9d32163768c4b8d5a1ca2623c43f00562fb609f8bed18431c347f24c178e1a143a5f8c08b028a02c25e7c7170d290446779811088a70e843214111a08610fc01584531dee04445f8904308a63bdc088904f045610fc0158289002238bc697805b0c421ebc71888410cde1b7c6c483f2822301e477b8453208610fc015811117e22f3a423c27904fa433a088cef7209e114c821843f0056305c784858d108e04443da8dd30c0634a260bcef7209e114c1159043005636946d88d170c4204446d9858711b12ffe3378e2f00220a2c7184bf19e12211c3da8bfe979f410c6d54777a38202da229c22b047e0944129904f115a09d470d845308d20b040088e170cde1ddc61045d98d9e1b2c2ec4bc585a60b5c0f74bab87aa0b1258ac2d3179d09de13b900c954f10a479748d98cde11ea45bc70b076a0e0a259c67d0d0a1b34259485f85aa0b5c11e47e7827e049c6cd428b8e160a2a3e2c33522f11dde39986490bbe08fc015843f0ab61edc42c885d107e22bc42883f30c6217ec1358777075e0afa3dbc55b08ed1c562d585d68dc3006402546899e16143212ac1cb04aa40d231ac153020518be32390488c53095411d46218c92177c38581391dd50a2e324828a8c0704e402d45ef8d961b343cd45ed84aa23622c1c5df0c96180229bc5df0c9617fa27bc4f7022914b609f919489fb103435a85da88f71b7c2ed440d8bb617642c185aa880f1b7c2ec43e38a3a0b7624d8f8083c700ac28e85230902045c5d541e1847a17b42f741118c9622da040cd650f55004e0908d65225500362ac90088013003400980091cbe078c0f080130012020482b8d3681030784040846500260024006843f0056014c1ef811105ba016a088c4611cba118c730845f1cbe177c56785ad0f661eac45790cb1aca205c72d8d8109ba15e40b881491e3a044413586350a5a14dc1178aa683c3020400980091cbe00340f082511c0a00dc1f141e18026002404081e11a6e00d41f1cbf51e25078600980091b76020472f800d087e00ac096805b0f661ebc453884103c238142c68e371faa120472d84631cc2177c45f86030c8e192437f8e630dbe15dc3ce840d1fce136a0f0c02b087e36ec096805b0f563bb43d988af08c2397486b8d8108c239742318e6108be177c2328409159e16ec2d68bf717ea00dc113907d19a6447c26281811e3a09ac1d5839d0c5e191c324879b1cc50206004801303c2003472f808104a241fc702408183c2004c0048e5f001a0f8c70280811dee34da040c58d0316393c5fb8bf5087e00ac02983df1efe020485280f3002e1edc72e805110be116c106821f045a42847dd8e6100de177c213840700b622fc3d987ab0f5e192445387ed21961394420860303ca0fd435182df0e29101e08b8121021e36021f1d07f03c10e0609f801085bb04848938d8083c3004c0048e4f1cbe00346dd81e103c7094c00841e183c22fdc5fa843f0056014c1ef8e931c0a163402d87b30f561ebc45388411c6e120477b8d371faa396c7ef8e610bbe226430185ff09ba1bfc32386491cc61b7c2bb879d0f26136c28e83a101ce107486790011eee01c20f0c117025a046c09a8d371b0242d472d4187890a137c89941038af21274290400b829213bc5e240098026003421f83ed02064294079800908ca102482b8eb720fe014425c816502f205c40c3824b08c6002c6428c4f172e2eb42c685df0c9a048445f41879d8235747168d9f0486233a004c10301e64294009800d087e014c1f680091d263bdc7bf8051002e083410f822d1fbe16dc0c3817902ea05c4684800b190a313c0f18bac830f092c07990a5087e00ac02983df00de01b413581870bbe078402d87b30f56229c40b847b1a6a137c58a8ab91c51078632685df07be045c0df81bd0af20ebc1548801114213f423d8e28830f109c21f802b1c5e357c2c6818700b61ecc3f686e103c9061e08b8121021e3682005c22d043e03cc3444009820603cc852818b0026003421f802b00a60f7c6238c4b189231347598ec108b63a4c77b8f7f00a238b46ae8017041a087c11682431f764284037806d1d8e109c1359021017a4514253818700b61ecc3d587af10061fb442484e50012002c6cf8ab9022a3aec833822f21960044174862905be)))) (q (q (q (ReplayFast.packedGroup 6 0x33ee0a48baa99d303cc60d4ccf800e0022658c23f175132b62f4885e8d0f0b5416c8686995701140fb4c2585ae0b548454bbd8e961e4a5d4c2d705aa44c25a9cbbd175201f403d8b52977b2ea41468c2500fa2ef462e8008994b0b5416982a718eb26cc1ac89ca98db18442d54c5d8bd20b5c16a825f047530b620c850c9753001c5d44c2587ca00fc7e1470385aa0b643814bdd85be029a5eac2d705aa09648984bb785ae0b4c859410d822a04342778162844308846c84ba9976e01e45d48b5a95272a4c1b28a84975713bc1674ba990562fa45c0d07b00112d66221843f1d3d29a62cf8a68909304dc4244005800a127a56acebf0ab23b12559ce8b05c1101621e840489db167c276411188220442553c6f30e5129f6213852494df10fc68a40ff89ce417c07f48d98902402a214c4290ade12c47da48b79ad21eba1fbc5a707ed22be2bb8721089a1cbc6a386128a7f059c86b84e70a7d125e24b8520915b09345ca485b83063aba424c7130a1d19d635c82f0800f3bcc00342798b0e22fa003d055208609e40038bbf0cea46445b2467584f2001c03c8c2a8c6311a433a4279a0aa09e4003904f0c62355482b8849209e001c6f080791d4918c6827800704f218c4424d19119bd18c6827800704f23894752863104a241cc7564631a09e001c03c8de1214a3aac21c827500da05940b888cf1b2d09e60038279105618c482d8c248c6320ac31880351f86211e21288ac90570f9401c8fc28c630b4c0038bdd172630a43188b63227200cc6188fc31f8a192c212806500e20abc60882df136518c60038c29158618c461690a500f22ef2318c3e105aa0b640038631175201e45de868782e201bc21381148c630b5431882f3186118c601685df04a2004a179c25905e518b609385358052468213ccef704f11016222843719ad100e0b288ce879300e41d2d0cf00950bee4b781d912f909e68c88278851700b4097828a85a32aec55981d915a90a2e16f809e84f3410c13c823f1dfa0b4213cd055000e0e946478cd70456014407b82fb19b61574201864b086e328c63185df198a46b409782df1f8e336414580f717aa2bd4867857704f22eaa145c66f19c20a2c41588b6874b415420185df000e0e941158053088a0f246ec8e1d1a9e04b4128805b0f5622b420e842708ca11a474b8ea123f63a7c02880d100223874128844500b61ebc3de85f10c420b7c75380a70cde1b7c2bb848109fa14721e4c00720aa14d4201864b0bbe001c82a83a5080a0f2433780791b8e18846f143c9800e4154202822b00a203dc073905108520bec2f88bd5219e09e403682c5079247d423d8587117e04b45da453580f23472202c25304a23842201d04320aa001c8398ea31bbe01e466e43a584fa318c0168ca284fb00a40138d2c84170f8480d418782720b7c774805a800f3bdc77983a50416001c0c3904f232232ba105d1911de6061c5ab8b591a96420c4239040800f410c8c883a5030e001c7798ca6800f41cc7a886871df60e940c38025003200dc6448b5916ae3174003826b04fa082c655846921d20bec11480f700a1082e32585df109a216442e883f115e0fcc3188587196208ac46c4007830e2d5c5ac8c890c9611642ef83df00e2420c0368469194a32ac80d884d18ea217442b818102fe22bc424822900a2433c10585ad0c5a10142018535000e450a343d073074a061c6568b7f17023edc4238aa700e10e968c883a48c5f11a487443a5a086061c82783a5170633d43178d5d08ca3adc8418409208209e413e8d3c8c5f413c0c383a520e6341c0e88f091082216c8278187193641cc683843d17062e141f6822b00a203dc07382fb20a2340c68f8429109a191c5ea90cf04f20f2403643a5a08608ac0e89073030e0fb4317805101ee0e9423484611b1201c4208827904fa1a1c6bd43a58c5e014407b80e7009a00640e89073030e0fb482788ad04ea416c214806d1ee234d442f823d0d0e46b483383a506420624105810514fa10446798a6f002129f66748cc714df163416f812f14de16fc53e462f8c5e11a4456462fa0e6061c6368b7116da349c67985df04ea01b42c6803103a241cc1f680511dfa039c07b905108520b4411f862f079131b60e89073030e014477e80e7115a09d4168842900da08f411f91ad074a06240828cfb199e31b267dc03119f5333e64c8ccf22e2345a5a8cb51169e0c826c8c037178936265b48b6705f535ee5b690ce8a7f1f4c440853e9ad321041fa47eb8f7e1faa6aeccf5082233aa6a5cca70822329269acc6708223192694c5630aaa325a693cc9318ce33c47468cee9a3f326c6378cfd1d1a340a68ac433087633ba686c45908ae340a5ffd1ad00a12f5613e806d073e0b1254cc1211b2129de399864f0ab629c62bc8b3c94bf3434093813f1a291c56213806b0229149e8b7804885a322b413a8f5484df0afc80b4187a08609d41f68187022201c4234842900da08ac02880e701ee3bf41688ef3209e0a34839885f047a1a1c1748d2720ce0e94190818903f6041453b8a9914e2297c193839704de149c10b46878d961b3c33e86870e29011e2b180469513159475c42c1858204b408d8d108fc704d46ac42c19ada048468f4187a0b609d40c342bf8d0a3d0a0c3c1870456014407390731dfa0b448218ef307da413c038806d083a) (ReplayFast.packedGroup 6 0x8fc0f14d41827610e40138411090a44a2661c1e71c352f3e34d86d68deb1bd43a14aaf829611ee335847a83bf19ac0ef4a5785be000a524c6bf03ed18562358f0684731c8429041e58bd208e20efc1df21261c742cf861483bf185c30c859f0b322f3a001c1e50006077a0c8ca49032e064452b4a49955e068c52446898d122292607c67f0d1616aa606c0c50a8e062220bc441082d22c645886d689a7134c5eec61f1dad237e31384d38e6a198445988de87e71c6c30387231fd9052e0a58e5907e6350401a86aa882f137c44c8e2682972f747358e6307e6350420b8cc309a6052c71d8d8a97bb0fcc6a084171db6330a451d01d22764482269c3f31a8244940048f231c99105e20b8e62811b12740a985790112023425d84d28fd30e7c1e944178fd20fcc82b8d4087e70fcc7269071082d1fa603c8dc4882f3a546068c0f082e11ac62944179cc639dc1f98e4d1e46045c78b823f089600fc83c8fd720ba3fdc8058e751c1e161c025820d090200b429b80d10143228c3de87e91f8202821f9c4171cd60fcc74a844f11ab00cc46a800887e7105c73583f31b161f5e0a48171083703cc84c43f381e6398c60683f30822014472c8a8f1d6e420c1168a7e87e7429473884e71cc6115c20b8e6b0012113404290231986048407c8053086600bc1ef8bdd02ca42fc46787d50fae08fc420841b07e617742c38db30c352f762bc80f300da07146bd8050882f105c7388eab198600cc242802f1cfe37140988d5510ee1ef46ea8e930096383c0688bdc9cff3aac89f8cc2882f39fc75884169cff371474488d110863c2c7318563176620ec6c544179cc639fc759803301e637347578d8b02e6105a759d0a51d293ac609e8dd49d5f23444218f0b0f7e20f47768485087600bc27080851f96143405283651ba93aae02b8e95214a3aaa73fc4111cfd3aae7388e951d5641fc7074eab89be330c09d8485087e00bc75591290aaa398a755c4df198604ec242843f1d563fcc3d88f0b0a1211c47314eab998609346ea4e959cc6371403c8cc29d17126c78d4e8988c239642088e629b67375411f824d1b66383c38d85e914b53a0600e81149cff118472c4e3b81f213ec71d8dc500f2330c5c08e4d1c7b3c8c77b815c9c7741c47268411214a39c42aa8c7d1dee3502458c8b10cc138de0fe8291042d3896345868d09760c742de4e1b8676476253fc20514fd386619f91e69c2f0b4c19d8320878b0eac83443c183ce470217ac3c505ea0f020f0c35503c1379673d83bc968b2c7c7938b451639351e09a812d1a91340621d8d009a3710cc6f24b1f8e622c7a45bc43f116d341e2268d46976710ec5d94537886e14da2c1c4370b0531f621d8c7c959b10d45664bb7835a346a55fc563157d1fce22187f28d57341c78943cf88760f3a022c045176d0b9635582e495570e4c555427d805609f25acc82b226918a621c8b5885ff072c314426384c60bfa705c43b1fa92f1e5a98bc698930c546244dff886a462a6e8c011199e3a040038e3d00fa41c46e84de982e247f484245318a6233326e7c0511b9a42440f380b091330f8444c4ccd999a001c71d4ccd8022373c03d8ccc9b9f00cc6e790ef1d29373e0038e3b002217c46678e7f00fa41c46e747d38fa617ca534c59914d1379e1dc8dd4956f177c55b4de5882246126e6c017009536ce12982471ce936c609d8f0f1fe536a609f85349b3f18ec1d587449b2f37fc70c4d699ad246d26c8c39d075207126c4cb451e4e2d1e5a28b46963f2c7c7938b451b112c7e3ab875f0ea22c7a5a3c76b168d2d163b8875b168936263ab874f16352d163b38b4494ff0ea453f4d7b85620d0455248b7805622dc02d4d6984a2092c7004d5da36a32d41228ca29aab10ec7c14d478e42425a3e8c7210fa134d6908861282073cc40a98b6723b6040a63ccbf31fe930062ef84410c9a01ca5e0c1cb17812fbe05f881d23052cfe17181410fba203a542c7671d6908561708e8b04290b96194809b05c9037e363858101bd298e531824704863842531ce33049a38021b3ca6306ce2a14539835b14e92a161b6836115092c3e5f78c01161e1d7c59f4c018eba1dd45904bef8ee21dbc3ab8b12972b332c630812518f12aae375834c84c32ca45558533165900f601e826096a32d4c6144315905634d45a8807b08662d4c0038c05214a1a1c658831500de059482b8c00862b20ac69a8433000e2d4403d8c0516fe2f5c5a98687174e00ac8528cb117ca18b43d788410f7a049c3498315084a11947e18bef097600d42088b8f22d2448c5ca8085013e12045fd80d10af2134a5bfc2d520252dee212807096cf054c075909a96a3351c5a98b5120ae2d2a5a8cb531a8e42945bd8b5108ae1a1c5a7882b1a6a02145af812316fe11c42088b671d6e46bc0b288810fa603f25bfcd4716be35545ba800716b62d4c8528b7b16fe0b541699013184a2d5c5c182df0ca615e45788af30ab619ac5c34d55905634d40178b531a8e42945bd8b5108ae1a1c5a784330aaa04942428bb3225221cc208884f235e2d9a6a3cc5d105634d48c880089a7b00ec0a88d269a6b30c40038be900f631745b14d2785a60b647824d1f806a3c125a8c31306220c1c18a82d509be139c5ba800b16a1119e2338ff09a2f0b5c169804103e934562288f209a0f0b5c16c83e70045)) (q (ReplayFast.packedGroup 6 0x26c24744f389e6152a349c5170afd1a1e06080d88c0b1acc8e145a78d660cfc177458383b61a9c17285950a7f221440640d78182035a296c0c108f2026c2568f4b01ad0b5e37a8f750c310b26389858284a3012c026821f1ddd0886003805c80bf1ccc29f405d97ea0c542f88ee880872c7c6c48b22802706cc037400580260174021805f17ae1c44002823f05ae0b4c2d38caa80bf01740098043180a001412781e280bb001411f8ba900ba0014624824504922f6a02ec005047e00dc1138bc4808732c4002401397aa0014009823f05ae0b5402e401380263124021800480bb469486d4043808609441298bda80872d5c1278b5e8027001411f8220800b001c6128013189e001434783111de2089c3358bdf0e8a010c62e8b6c808720ac614803118aa3bc45fa807715862f1c82b90a50d0e2e5c6218bad0242016c3d880431e1600446108c3c808b183c3a789e280270c5400985f11dba3ba2009d13f16a50016002870f16a500160098095000a1a3c3418311060e1a4c778882b0cd630a462a8045187a129424283d300221ca41d9870d1611011661280051de22dfc5ef866b06221a3c3a28c4f0026010e62a8311060e0b4c1e9801107660b7c4d28aef0c621ccc621401380263cec5cb4013800a30943238b530026010c0a9815500bd010e6128647000a004c0228b5300f6408c5a5401380262e7c164804300ba017e03d8b4a80bb2e4418a85df173617c421b8b530d1e1a0c38980730e5a227c02e812b10622e2a02ec315125624b424f9143171613741674043862a177c5cd85f1086e2d4c3478683022e01ec5a5814717161cb45c8805509c21c4c039882f114a0f7c4c28f0b1726017c02e902d0a19004e009804305a301ec5af404596a60b4c16c8d1e808734f45a9401396a6004c69e8b8280272d4c0098d3d00f62dd2009c3150bbe1a3c34185f10e5a10dc5a9871300e6227c03d82d1062a17c45a98151028a2d3c24f83df130a2d8c0228268800b30943238c0917ea2d4c18a84370bbe078c0098b8f0c0a227c021815302a205145fd8b5b174e001429646058c0217fc389858717f6345c7c48bd70b1a2fa2021cbf5062a17c45a982d305b21814021871180122fa2302c3150be22d4c34786830e5a0b4653582d104d200ec69342d18082349a009c647184a2fd418a85f103c6302434786830d260b4c04a801305a22fec3968713027a2a048b4804517d212943d042d1862a177c5a9902317562e9c09183150be20b4c5ad88bf004e161c77586ff14d6457c1344013812a191c6128bf5062a17c433881e31812177c21b8b530d060c1c16b82d505a6045c4548bfb0af633ec0aa8eff174e2d6c45f80270b0e3bac05d86ff0e222f5c8b4860505a22ad44b687830f1e004c5608e39157922a604a83150be22d4c347868305a613ec389872d0b06227c45487b51fe62d6c0a38ba7093e26dc4c2825b22d13bfe08b8bf5062a177c2f88b5305a6054c0aa8b8f16b609a445f858722bd2e0e03d8b829dfb20dc46286da9df701dc5b64ef396da01dc5e34edd9dba01ec778cccf105630a2774cccf10562fa276ecccf10562d8a3a3c549075a03343a3868d09753b3e1ca80bf102539de90086d89ceb39dc73a4e4d9b7e39346de4ec787d20f9420f852309493b1637e8d8e9d670f9420f86190b553ac61ce82b507b13abe19a86d89d570e843a34ea987421dfc1ec4e9598f633640928c629cef39dc5dc807b1791018601980609d130e7c1ce806c910f1874443856c9cff01ec75146799192230c4428f730b2a19e42444e7d8012392273bc07700f22fda73acb5516ba01f45b847e38fc6348269ccc691ab201ec69c4b1580ee2c52738c41f085a186a58ac0791cb5095619e8255162a0c5c735c0f307a1398e07c9110869f0e441a743998a660e648e74e59910e15a248bc91700453166313911a962b2c541cf8c5900d938e63ac8e389c6b38d408a4e4d8ab215546dd4e3b89de1472448c1bb112138e636a88d7239129f620e8a7c9c6b007411e4e27802204f40958d12962b0cf412a8b1498b3095419e839d162b0f4462c8b14972b06bc1cf818884e709cc0e691a304790956077833d05da1af412a91ac953304cc0938d6a94bf107c215851e902320445ca8a5f02762a625cac8111729383e0fe87c49b9f39f4662813b1a8537167f780109b6b14e406d4db38d961b343c94d999b323a146e84d998e1a1c2c754420f866a36641074c598cfa03ac17648119b66204462c812b18d1204609188109b6704e452f4d91804208f2698c5050a0627fa5f3c1cd02112f9603d8010949b2934725864b1c85293632c864d1d4923568db8249049633123d0c713027a121454e440b881612ea3cfc7a10f3d078e46a8db5214a23546da870f03c623548388db483c723546da8be717ca078c5268e34996705e40ba900083c7333400888d51b6a415c6988e331b2232cc6a081e31c71350626f85551a81364646a913f1b692e060288dcd2072373a46acb811c72004446a844f00f232ca46ac0111b2238cc03c88d5196536465c090451c712e06008818b09f601e46598b811c663c8c0198be717ca206c85e815c970301e45c08cb29b17400402641e3a08a38cc2088009089a01e46da843917ce2f942bc80f300a208b410f8fbb00de01b40e284271b220f4c390866b09f2) (ReplayFast.packedGroup 6 0xecc1da8db68e8b154421680210e8a0d0478c4ea9885a107c21286650c82170c3094e71885a107c30c85cd1ce1298e216841f0ba2173c30b47459e9a1d142a8825706120d1419c896707ae298c4b287570ede25ac4af857521fd298e20f83e50036183c4a7921b14c51d162a8825712d23aa43328f4312ce1d3c3b2896b12be0e843a28a650df224cc4aa8fab0672254c1b2916722253d0e2a88345164d3aa64b4801b12ca1d8c3a8876912ce25ac4af83451e863aa27adc9650682277a7aac7670eda28827a8c9010ece23ca7a7c6f31e9d3c665528f1907a53d362a88b27964e0f4a78cc39b04790c2e1858f189e9725a43aa896a9e8706ec0244f39862a30a2798c6cd0dda363a797c1e3002201ec662478f864a1e3a696c09b1a59298e0328a63198a32d41208ca29e4f27d44fb874f13f5341e683898e986b30d44b44f258b9e07ba789c99b133a1d8c4cf4c2f985e28da61ac9570ece259a617ca350ece27725c6c9d313ea1d9c4fb45518cda095c216842b07ca10945c6830f06361b2c3668c2b229230d43278a3f14761ccc3ac875b185e287c4ef855103660f52788c42b083e1334267851c9e1f3b3c51e8a3b0ece277a784cf091442288c3b18a1e971b19b4216841f171a096430c4f099e1228f43b78a409e131da43b28a3a971b0a34110866d085a107c01083e904b208ec5c686f31f153c1e7748a3f0eb628ea782c9ad0ec226ea780c56513b13ba6774875f0ee2290a77fceff0ebe1dac5224eff947e1d5451e4ee993ca1d5c4f04ecf9d9e278c3b189e09d9f1dc43b58a409cb31dc45104e39993a33da5d9cbb3216e064c2f94ac38036012a103c2070b79095e12b8d73193a2b0a6bbc6b903e926de21289b6993b001c0a5807d00f63272561c2571ae633dc6f98077000e052a12bc41f0036019412b8ac3001235da6f1c9bd122a35c41b18cc31349377e35f82f09b1326941b289bc9aef35dc1f28ea69aef36246bb436986d20d6c1af898686d325cc1b489e286c337544b98361134937561ad835912dd36d66da897106f2273a6dac36106ca261a6c4cac3051a35cc1f2807d0012378a6c1c00f03b935de0a5841f003643326bad0e704a135ce00d8f7e8dab1a7436a4d71922a26f41b589e29adf3d4420291b4975b3ce48f18bac999733bc64a807d000e32ea549cb0d05262b7a543ca9306b20dc45434c17827214d22cec561182d0b662bc851c81230b64048859c8f6f115c3db412182423e3c6a84bb5976a332c0998137025e31a21e6cdd5048e052a142c44120161ff42408587079a14320e9c28503a535b62f486129ad7183c3c3872a9acf231436b43a9868e0ea246fc6ed0d5a1de43934397872e0a5c46f41c38a36070a559c3330d4a075455991929a8f0cac5e74d3d86820af47d24d27856a2a925dacbb51996316c09e8c949a3f1bcc3964d1798be04c465d4d07933e1d9c4ce4cfb8ef63cd2665ccfb1a8e2e546654cfb976a3232431c69d0db1123e23c80d710c6123a664c2bb07ad32c61ce82b107b132ae2fb8dd098e70ca404b86a506f63d323e5c7cb0fea4472630c8690f9e034a29fc2e10a7e164a62ec0c12201314e462914c984b067417a4b9b81822e6a611c6112075302628d83da980b1aa41704bfb85260e241e14b81806a2e025fac341056e0f4a5ebc1b51fcd2f561a082b707a10c0617b830107863d948f64bc586620f0c7b28bce8a4312642904141a3a605043ee882497871b241828871095d050e0a08b5702852f0619b8bc082d703ec0b54bc19ec61b625d6c32923bd2eae04e809911e12e8e7c68b571746323a5d3c6a903b208525d1c11918f52e7e3638b9e9743396436b4b9f84023b3a5cdc69f1f0d09568898f6101a9037606e8254972b04c409b8c60889311241fc4b91871207f419690b8971f178c332863e9717159460b4b83818a2e525bfc5d109b12dd63688c2296b729a430a43a9840a0ea25a7cd070cd62d3a5abc1390022001c5ab441b81e615e420d81c7073e09425abc13900f6078a5a7c4ed1991048609d81211b3601ec0038d8294d313ac2138a6896970f447f38f6a964f10b40108b2387362c261ce823c9587097c55e4ac18036013255ec41f0036019255ac7170e3a363a535c39b1e2128767808002839b07341408fb893e31ae41764817840218ac39b40a9815246b2205c0c7081505ae1c88fa302d61f863f088248bbb12141ef850910e621dc40b88410bba416470549b7855e01c24c2c24503c525b668486188eff1dfc3a2492d8dce0d3a495c52b193208fc1468f1710bb00246ef452b848e2f9222ecd6f08ba08fc0038d6700f631cc78b907b0a5517fe873818888bb11746ba8d6f000e359c83d892a88bb11744968c731ade00cc2f880071ace2e8c5d084370cb211c40048ff70d56228c6b5804b1ada35dc80587fd18a60f842ef85870b9a11a42ff8d73208a132c44f8d71143a432a22ec5f108ba14ae6678d6a88bb11746bb892d18e600fc5d18ba1114511764968c73089641742c3900b16b235b41f0803f000e359c5d18ba10c9a11747fb8d6f0b9a012c62984370a6e27c42608469113e229c8a18b271ae621742958476925b001c6b3807b1add24ae03d8c72917f01045e048a98ef243fa3d0c69d1b6a21ac36b43a987522f0a3c7c6a506e20b8205dc33f0d6602ec8e0471188f2))) (q (q (ReplayFast.packedGroup 6 0x2af410e80950562062c00d801f0672037484881bf11fe07441cf83d3051a088c4b282130fee1e8c069441b947e1d6451d4277957a114c13b83d2843b10ac10e8045083e1cac28f86b70e4e1a3c34282b10036106a13bc42504ed09ee2128abd08a60d1413b83d2843b0ac455e804504ae10ac20f83e50042006c78485230d960d1430280631b9e3ce475682cf02de114c19083d3043a09ec7684dcf87ca249c51e89b306f6373a763c42b0d623b1a79cc42b083e0f942918121125e1da448e452784ae006c00f80b1017206ec2668f08856310b40108f39046e0f5c00d82b1073a149a79cc3d7056e2b026bbc02100361ad46bb4ecf804240fa229c42d084a0e742294ead9d5a19543248ea49d5b3a8c3278eac92fb17d44be4e71883e006c0314abd957a33ee1eb8b27857a2b0255eccfb157a0d1415d8b2699f710b40108e71157a00841a2842d154a08da55ececf157a011412b83e516f6004c15a839d1af62a9419c921b1aba260c4bd875919f618ec4c44cfb8eb21d944c48cfb130d3b3e0228ecf0e560aec00d867116f63f3c1178fc89d9f0aec0228257085a107c010801b0ce2004c62583a11efa18ec7b48ecf00c6051c783cee104793b3e21683eb0042006c1f482691ff608f4754c5a51e793a7631d823c9d2b151c7a34e83885a008411d4ba3824215e45d14d698036007c05884cb017135766b48d5c9cff0aec738c2b5046d38ce73f8cdc9c3728ac2fd8a3c8243048474a4c75836a0122625cc4b18ea289c3a78a2298eb1d643b28a449897290452187531441004e21280128c7302fc63942fb8d6e129217bc3eb07ce18e476b421981f63632109c21905ee084a0ebc2fb03aa075c4d74be993c6095c78789df0b821da44ee8b8f93b223ae20084c313ad0116022885f841a2b022fecf3d047516464f985cb171915462798a450ec2288a279c76d0eaa289a1a9c76d0ee6290213fcf5514821dcc51140db80361f3205dc4cf009d01162a885f104ae0f9421280db008a0d4c13f86cb0d5a02ec2c884c9097e3ce46c782950dda3c1427985fd0e8b1d144af45fd87ca10942e885c9171e217c7418e33199a19443998a3e8b2302ec2fe859112b617442e48a0513ce280c3ba840113fe130c4fe40bb8d5a1b2c01082d31b1e470437685a311d602ec4b5860f0ebe2592475c3c114c5164636585fd0d5a0f9421285910ba21724531822f11d6363c3768b8f17d23a0c7198651147e27cc51987610802287c2618a1097d30f941d98e431c96193c63a48eb97d20ecc608485f86b217f44df89c90802270a2c8c3e50036007c4a9874512be133c47580b7013616441d98d328e8b1dd43b08965221225aa2c8c3e51a85160e1ac809b1a8509fe02280db07d60f9c42f827f221218f42e9427f90be0d4c02280db0e8a15442f8825707d60f9c774827f0cca183c76b859112ce28b44c18a35148616043b089f5144217f42008a13098a12f44808a070b0626d4446c2271c351646198875b146228e434d858122da164213fc42d083e185c13f8a3a90bf0d4c022874504ae182c78380450be20f941f486cd0dda3ce47c54353808a036c3a28257085a107c1f4895706a6298c42f86cd22121bb430b8ba91f15217e4f085f11dd227944ef87590c16171c4ec89db13a6277434d85810b22223442988971186217a4cdc3372219217e34d86d905ee0cdc2d888f3080213144eb43538e8a255c022825707ca10941f3860f13be0d4c77489e50b921d744e98b8f13ba276431184c31d3a10044eb43538e8a01144ab8cc3134a18444ed86a901b617c41f583e507ce1b3431e86ed13ba16042c888531186444c4f086ad1e72363a022c0db0e8a17c412b83531ce23d8478786650b9a171c5c68c2f10be278402289db13c63d8c8e886a10b021d9449e85290b22276444685451e6e275c20080c3095d217e12b874506a63d847678e7110be09fc4b1ca430eaa290242fc55101b60d4c73882570e8a3d84787866507ca474412f8f2f214a3c622fec3e507ce39041d98e7886a7036c3a285f104ae0fac1f3895712d230d47a5876b0eda18f44b2895f12c619942e58a6523a225644b089330a521514350858112ba164420080c3111a3cdc25740db8e8a036c4ab8257085a008442f8237047a0d4c307829512ca1dc44b3435384ae25a47a5876b1dc225943328352852b1b2c216841f07d61094379902b1895036e21683eb0042109442f823d01b61b2c2e885cf1ec2421c3798c4a81b710b4010823d046e3ccc3a2825707d60fa406d89e1008a3b847a38f3d06a614a43328ea913be386c35b876f134a27544ec832b1dca151449e85fd13ad01164f08ee913ca01144ef40db8e8a266c2168021046e095c06d8ee904fe290c51d87550c1e290213fc7670eb629143078a3e81b710b4010823d1e66154412b83eb07d23b847a38f3d06a614a43328ea91c361adc13f89b3147628143b98a1f22263b942a288c1128e284479b80da84ff10ac1f287710eea0a544da8a211c6638047728f1905be09fc699499b885a008411e8257084a263c7b589a11dc20d4c332899b0c821dc42e4899c9ed71d7c3ad899b0ba2267279ac3ad1e693d9612b8f550ece1d545328a429ec7095c4f189e10e9e1d944f28a6513b13d86216841f0ba2173c3094f4d931e0a9c4cd4f439e3238cc1dc8dc69e33) (ReplayFast.packedGroup 6 0x106c35a86bd13c2278c78789a50e9e1734195911313ca255c4648d9f0fea38dc4c742af84ee07cc27d822901ba011412b89db0916165c4f185190a3627644ea86a7055e255c2e385d113ba27843ac89e52212263c4098201134a444c4608679112e076c39b89730c3e169615c8670855f03744ed80dd045207cc2cb89e30a362754353851913b209dc27d8813134a076415785a513c10abe1f2827701ba165c4f1822903e614644ec8813134a0764708848b008a10b401086ad0e4e1bcc4de8361047a0abc1348e0102aa369c03e8e1c9027037402282570d72470439389e10dda1c1e3ac89e48b2f122c06e82570b2e27843a7876513ca160c4ec459781ba01141f2848b236a095c38582770b2e17444ab459787ca1c1c708448b84ee07cc11480dd008a095c1f283e713be122c4f18f0f0bea3a6c711859712ae1c1e0ec91c11349165e06e8abd04ad122e28c870713b109de06e827713b607440f984fb0452011412b83e50916278c3508597236a1c2c2fd8973102627843b289d90a2e275444981e712ae19e4757489393b60744010801b134a07d48ee85c7101a277444288658b021652409c48b0b2e09dc0f9842b083e008400d88130a3a1ac470c85d103e9204e1f283e704ae037424589e3008a165c8da870b1cf217144ee88eb13a5165e06e827713b6278c35081d103e613ec114825713be3c3c3b485f513b2130c28b89d713aa11e42cb889310ce1222245c27703e613ec11480dd008a095c28c851b13b2275424589df0e0f1d743b789e511be27822d2c6792225122e06e89db0d4e07440228257091627843ac89e50cf21bb488987270d722692245c9db0d4e0744010801b0ba217140fa89dd0c0a160404a859510ca122a13bc1f304520374022825704ee146435a872713b21bb44f2875d0eb2277c2e589e084ef037412b801b04ee3c3c2e78f11009d09de06e89e3008a095c1f583e507d20f9c8da870b0e0e39e460985a513a617342e585bf12ae27844ee874f0eca0cd40ff840113ca27644eb8f3d0e8e131440989bc83e707cc06e82770562278a55ec5d10b92277c4ee89d30ed22e3a409c93d17de23ca0f9c3e504ae01146cc81f286a70f941f38e9b0e123a6205dc01b017507ce15881f306a51fc612b8a410eb6291406e8f0f085a00843bbc777046d1f2e35e85aa8eef10b40108d9f0df208ea1a9c25714821d6c522835314460374388cf0f0b07109403780710c762992229cf0f0152114c2b2c01b0091114e0548903083e0f9456e82b904d23c840d08f191b8d07ce11482b103e60a648e0829904ae0f9400d801f07ce26e422985d10b9228f451b89f70eea288c26784c90986240c3bb8a09142a123e04d84011a99114e4dc8045083628bc35483e512d2076470f845304ae10ac1f28425099e288c26385570aca38846d381ab0a99114e1f283e91206114c25f86b1094a285404a80c11e91114e48183e50036007c50487771a59106e1f583e508350a6612b801b0532173c2e58a3d0eea0c8605d8a2285330744010801b145e0a644dc81f50d520c8451184c91412133c48182e5101e219c261871114290c8612b829d8eea174451e429983a2095c0f38605233a25a404a80af12060cb450486a70532288c3ba81a5147a171451b87cb01a50a6648184c3091e28520f9c2b1008a0f94010801b130e0c8414c8a2f03e617441118a3d053a17dc724429983a2261c12b83eb07d2173c2e086af0b9625a451b8eff147a0cb414c81ff0d8e3cf43ba8211139e288c3f882cd070e133c26188131206030450a4321808a0fac1f291c10642106e35785aa86430ac4517898707ca26e41b681db1c210ac6022872a84f7133c00f801b099209560598604845309541144277808a095c1f28d9884ab037448a8257084a095413b89290ee61d6c3b8891d1262249c8848ee500e909de06e891504aa011412b8277123a1d8446f893084ef037448a82550d5a1b2c1f2801b003e145426780b3123223a42bc8b511b1e181437989110b06244a12ac2570856107c291892f0a4a1d9c26489288453011412b83e50e56366449740dd8562004c06e421d947628fc3a78a3c81bb2af412b80dd0452087413d825504ee287c51f851b0ea628f213dc229043a2af4022825707ca1cac6cc8a3d14461d745224277856203740d6842b084a08a410e854f036a2af41f281530c0a095450f894711fe28144d98a3f013614cc6a9425584520874022825707ca09ec7564229957a0ac406e81b5035a062c02282571e121cac0a9851b1eda095413b8a21135a23e44a0822913fd09de1f2876f136a240413b8a0684ab251c47f8a3b140a26cc114c0bf0656026c12a421d883e109455e82b101ba06b4022825708560f9446f821d1d5a1a4451e854d1b3212fc28e421d856246ec1468221008a237c1a283a1083e2af406e81b5035a095c21583e50036007c10e91c1045212fc28e80b71b3228f44dc8a231206282413bc4750136353a114c6cd08560084212801f0a9a033c79f832104523b4210ed115237503761588abd008a095c1f2801b003e087420d8ead08a609dc19c80dd212244541e9427784ae011455e83e508363ab410e82b10036007c05880b90a4e0d0c35b87270dda09da20dc21d05622af402282570036007c50f8dcf016202e429384cd0d6e1c9c376841a9b9f)) (q (ReplayFast.packedGroup 6 0x107c78f83e5023603a454c8c8f023a31ea08dc3e51b1a331407d811b127a06c46e3403d85a61ae4798801f022e10ac089841f07ca006c3ad85c913a214541ae80b3067a363410c82eb007a2532111c0bb022e006c00f82230172127405d81170036007c05c86b701ba011412b87251ad21bb42e4870713b1088e06e8045044626943958257008a037405d8299022e107c1f2801b045227943ac89d90a2a275404e8d430af23474099806318c50a661f280051862277c13bc657044108a637686cd022e10ac20f83e5003e363c35b89d50a3e02747728d43021e0d8c77089bc8447095c1f583e507d21dcc3ad877104461adc25285150b92287c36686ed000a0b72111c223056104861f28117083e006c09042238176045c12b842b083e0f9428f82231a860ed41b7835d1a3a26ec4d185711e8d088e08b842b07ca007c10a8ee5021e3b841118219134602744e0421986ba0862111c939013a24fa10aca0b013a26ea0f9c0bb022e037412b83e50036007c4f081f3056214545038215136a02e41b7809d1a85085612b80bb01ba27840f98515140e01141f28fb3139a0d7410a8223120202646a142238d72431a10ac1170036007c059833d0d7207cc08b842b083e0f9400f8113139a0d741758d8d01f6252401ec1b11e86371c01e811b19890486031812083e7045c215841f07ca006c00f85c914421b3437685a5000a363c35b86b90a3e02e450389b50a0202746a840bb81ba011412b842d083e0f94010822903e609dc05d829905fe085428c851b0b921b3437684531442169400291091b1e35dc11183c088a7095c02280dd045207cc13b80bb05320bfc10a85190b921bb428d81d109f60cc43b98771143e27fc34e8f57091619e436c421583a20f94010801b1e1e09fc8da851708a630d40fa832d0b7e30bc0ff82150ece28244dc869d0f8a0ecc45c4215936a281c52086a30e160852229cf0f0b9a171c6178453112a214c3d288c3091226d43c78a4089131d9c88989b888a7114c3b38a09145e160434e859488a728b452086a110c90f067a18dcb1e0d0bfe560804507ca095c14c822903e609dc20d91b5017607ac0f387f10ece28b42fd8982853302ec010801b07820a642e581f5045202ec8ce907c853309dc0f98229008a095c14c851911be0b862ea87750ebe289a14cc3c10176074413b822904ae008400d82ff05c207d414c85c10ed628cc4d9896503fe0c941b886a504290bfe12b82771dfe02ec0f98229085a0fac1f283e90d66181479e815305fe3d0a1e0c27704ae10b41f5802107d208342e885891dfe114c1e086b30bf9114e12b85d104ee08342c485cf017607440f984fb04520b8414c876b0eda26cc50f8a2b0d521e3c28b84c3101e2814508886708f21222170c02100363c940fb40bb8176470405d827703e608a406e804504ae10b401082e10ece1d6c20d8f0f08a61ddc522441b8836095a170c0bb04ee07cc114804504ae0b8420dc5190d723d7c2e442e184ae011406e8277017607cc11480a90aca0f9478791b5148208342d4859702a617ec7a182b9130502ee13b80dd04ae02ec1708f0f04fe106c2c18962883702ec20d858705c208a40f9825704ee09fc28b86c101ba3c3c02283eb07d21d9c3ad89b9148a3cf44e7835907ca38440ec81db12d21b744c342e1817609dc0f9822904ae146417086a78b4a396450f45a58eea1dcc51d42e184ae09dc05d822903e6146428d841b008a0f942d28773136a1a9c0ec81db05c2260c36ec2b904d205547a146a78b92107c1f28e11076a0d646d389cd1b963b822d2c00504ae172436686ed1b1e1a5c88489ad1442265c2d2895f03b20a3c70745a5a212265c00286cd0dda363c34b80450b8e286c10085c714360c9436c88c11186225c40487371da6187c2d2897a8b931724513875b144117263b9876114850b864af877312cd02ee13b81f30452011412b80bb0a320b8446f85890ba2257c3b0896a8b13011446f822903e6146413b8257085a0f9421285890baa172431f8eac8bab28fc3b08a1e8b1325943ba895e85c302ec356822903e6146420d8277008a095c170868f0e4d0b8635686cb07ca363c46f86f31e0a07647088359138a0a763b089d08177106c13b80dd04ae02ec4dc83250d520a744b481d90b12171451b81ff0b02165444a87a50ff20b841d982108b130f941f3896903b2161c1f58eff147a1754151863d058a380214ec6a904ee0c940f984fb0452095c1f583e9053a145c50485d11dfe130c50a8479091221a43d286dd1e223cf448189cf06b23e4214ec257053a288a05dc41b04ee011412b83e50eda16248da870b01761a9c4d640bb841a02ea353c3e503b238422c4c41b0d4209dc12b876d0ed607cc27d82290b1226cc50f84c30a2e28445028479091221a43d2910b099e23fa2c4c41b0d4209dc12b876d03e613ec114804507ca46d438085d112a6257c16585170986256c4ae86c908f2122443088690f4e1e942c4878e891f133c561441b84ee07cc11480dd008a095c1f2801b003e0f9c157885f0b2e106c51789af12c21dac3b68a2b1432171c28b84c31452133c50089ed141e23ec05b848e8b2f3c3c61a85cd145e1d9c51642af87d60f9428c82af1b0e122e50c877314590abe20d8a190ec2237c518427781ba011412b83eb07ca09dc15785ab181e) (ReplayFast.packedGroup 6 0xb341c3830510e212b4200859080eb02b412b876b007a01d40cd84c90582027477f85cb0531027612b876b007a10b421284c31d2a299404e86e3099e037c2e085cb0c81037e30f818f13e625644f389ed13d226fc31b86a308f20b3406f89ee831f085431b828f07de26644b08a2911f6283c0c789c6851f264c4ad8a0311ee27f44e0818f851e1b1c060818e8583174410c89f2853327ec51883ef1415066e12b876d07ce154411489970e8e28342e882570452257c19681fd051e17142e58a1b143227ac20085b1113a1fe410b418f859a2e420c6c94307de24fa0b6c1b700950506212806e80eb109403a412981aa18dc31d8c2f0402341a06ac1fb04ae0fac1f385bd185e080468391d10a5205b43f0834c815b095c1d78f0f04fe160c034404584ae1db43b383af0036007c08b8375008a02540c68f0f04fe01a408d80ad120202cc770832f03362734166838701aa25241d68f65097a151c881863b142630bc59a8d07018208047a240d5817e24b441187c901a902b608b82570eda063413f8069023602541ba876701ba25240c78141071602b426089b50252284c19291df139a030c4038f470fbe14a40b64141831e02541ba8a071dc214144e6838701f605020c6c18d099a133c11189ea831b025408b825707d6006c1f4801f215602cc26484bf0aa208a447c8b7f141a3cf42e2832f0336257c36480c1138a286c0ff80d5059a0e1c77a4129812a0dd408b801b003e26d4058832523be201c40f892d129203761d681b1181902761d691f8808b02740228129022e095c13f806902361d9c1d7803d07ce063406e857909960b044808b8d03361044690418d831a12f44da84cb142624040cd80c118e504a608b825706ea1d9c215841f0a4a281c2828d48808b0274094811705fe011420f829913ce14148238c688533095c3b5801b04320132111c03d04ae08a44ff85cb07de286210cc03d0b9e174410aca2b07de2812094c09d022e01141ba82570ed60f9c10a8d310a0a04a45028a0b0b8a046c2618a0313ce344420089fc842b045c17f8d48813b0274302821481b7174406d421584ae1d9c1d7803d16ae03740c68a0701323d4486386bd145a0fbc5c6418d87ca0fa4090c6bf0949037608b825704fe0ebc215841f07ca006c1f385250af2132c4808b8d0336018c7b8409d822e095c3b680dd008a02ec26789ad013a27fa06ec767075e09fc4da8097013a3d442658a0681772eac4d4809711ed01162648ec6807b095c1f2804501ba02ec08b803d031a0864111829905fe0c848da8121148a1c246a884c90429048601e825705320d4c1f280bb022e088c17f82190856007c3aa89b906c6240c0cd80971a3a04840b8810e86c700f412b818d05320374267832086a702ec08b803d0532088c17f821901ba011412b83e513c626948da87091aa2025c04e88f3099a2752190c55113ca278c3a989d885630b844f2875d13bd0a6601e86ad044602ec08b80450856107c1f2801b003e1c9c379811300c60a645ab8cc5024631ea14ccd431a1e049c6314223843200f405d81170036007c1114219808a0864395803d0d6602ec08b842b083e006c00f86051c3202cc267851e843300f40c680bb022e095c215841f04320c8427982b105310c8612b818d043200f477f85d1003629143b08320853301141f282990433063406e825713ca278c3a9821913b1088e8f280b8831b0374111818d13c600f405d8117008a095c1f282ff1b31088e01e80bb022e011412b842b083e0f9400d86ad0dda3cc439282d30622001461888a9158a15bc1108b930a3e195c2668352831b00f405d8117008a10ac20f83e5031a133429282990176045c00d8223003e00f40c684cd0172107c215852507ca26e4504809d1aa21404511811b024106360c680bb022e00f417f804507ca0a6614c91b486a726cc04b88fe85ff10ac20f852305631324292429981760dd41f28e84831b02ec08b82230036007c05883e5120626e404b818c844700f412b801b043208a42e885c5009e02ec08b842b083e148c01e804504ae0f941f384cd098e088c50a8a0913ee288c51b84010a023a62114c229147a1dd451142298ed61db450f42238eda0d4c50689eb0802286a10cc03d0176045c13d418d86de350a08ec5c9205100f605d811701ba095c01e811d13c2278c3a7876513ca276408d8ee10176045c06e811d04ae00f44f189e10eca27643a789e5023601141f28f0f236a1c24380870b085a00840c6893d1d3a3d8a0c6c9bd022e10ac20f83e501f60d3c6ca88250a4a1f740a1818d03e7132c479411d8176045c12b803d04fe01a408d8ee10176045c12b803d04fe01a408d80dd1e1e0f9400d811d14ca19a47a181b1009504761f2811d0ece273410c8948823b0f944e782191295046e215801f02263a54087406992c61d9c3ad8a44807b02ec08b804504ae10ac1f2801f03e6088c16986b91f66044c798803d00d217245d181171ce101a616986b91e6202ec08b80dd008a095c20f801b13ca1d644ec811b00d2330c4ab872b05e20cd427d851503a207b44ea89db10c61a7433c411b81ba095c16986b91e6227943ac89d9003e02ec08b842b008a3ecc08983e5174500f60228fb30176037412b872b05a61ae4798801f022e10ac089801b007a27944de875913b2145405989d9022e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa34361818b127a02fc1c880fb0176063406a895705720da205dc391017e0b3419b86c3060a1e8c05d40fb9e1e187c31d86371a0e09c461740d9815a011407d89e48163095c0c78765008a276405689e5031606c40db811b1dc202c2009c257031e1d940568045002627944ec80d901f715d47a340d984ae063c3b280450026276405689e51e1e1b0c0c583e7137a0b3406c8f630e8e06c431d863713ae23cc6838c2f01820cdc1c7820109520c1206cc0450026095c0c7876513b2062c00d816d016102ee19b80d88163011449e89bd0dce095c3b289d9122a35c41a780fb104620943ee81430a0a27540f98391059a02b402289e504ae3c3c05f812906ed004e12b818f0eca10940588013123a06b403740b184ae063c3b2811701620e6c0b58013189626b41bd80ba82d70e6c7b440b184ae063c3b280b100262712058c11704ae063c3b2842d00420dac11e839d1ed202c462589ad017707e480840b186d6045c12b818f0ec6062c05683e500360fa400f81b3037602c414782a301f624b40b58823104a23fc478880b0fba367c19591df028619fc05d84fb09490a8e0d989470c7615d4348416b86d61b9c1f283e901f624b405f882502d61f7429481430d223aac27d85050c7619fc2528a04851f0dac4dd894d120a025c1c88bac83f30cac0c583e7035e1d1c47c8b9b1419063e056804513c2290c1d0818f0672410c1e9418f808a278412b89b50d4a063c0fc89291ce20dec1478929136a02b4521804513c2062c12b8f090a4e06cc0dd811b1292240477088110652025c4e684fb01f62cfa147c9b50042006c15d82bd1306259c0f7805903aa32820fcc28d037206d4784890105760ad415e8983133a259c1bc81fd1565063e12b804513c202b452189b505463c2400d818f1efa01220c7c04513c202b452183a1201d02b602282570e6202b4625818f043a07e43a789e1051e26d467d82a3831606cc0dd81b91292240431c8928851f02b4022825703f21d3c4f08731031e0874625842d00420ce41478eb114d608f2147c33904ae1d3c2168021031606cc0dd81b91292240449480bf051e27341cd8e7f07a50a3e372836b069e03ec0b588250a721f7450981430a0a12f450341f9851e282402289e303f20ce412b80ad0e62063c10e8005189600f479383ef145e1af413f8e15054606ec1ea42a38036007c05991c7009d0a3e3988257015a08a4625427f885a10ac18d839b1d8907e605682570e62312c0fc8a090453006c265804a83f302b44dc8229146e09fc4b481f90bad09fe12b80ad0e62063c10e803d0b9a28bc1f78f26845302b452089b90d3e095c398818f043a171c17b8969133e07f41488f5c83f302b4520869f1d5e23243fa81ff065601144f182570e62063c10e8c4b083e006c88e8f5d03a2075414689870c1a09a47cf8062831f1d5c3a88a40815b1cc412b80ad031e09fc264828f03f20a8c4dc803d0986133c50a89f712060fbc1948a2f0b8208a451b41f989920b4c0fc42a384ae1d440c7827f09920a3c01e89b30986133c50889f311fe085419485c1045228ca147ca090ea2281213fc27f0ea21d4c50f427f947a1d74511418f8b96063c517803d003627dc1f782231411063e2e582570ea6063c50c84cf04ab006c0d24229880214b20c7c2570ea6006c0c7848f13fe088e26681a58ba2013a0c7c2570ea6001405683450e6200f424083ef13d617142e889ef12b207e44d3818f098627a20c7c1d9064e07fc12b8753007a0fbc4f581a50ff2063c10888f5051a22420fcc6cb085a10ac00d801f099e1acc6c786fd0736385412a41a5913a205c6938990831f0ca401e83ef0f4a1f3c8f58c5d12ea062c66440ad8e62011401e825713c60c843a884c913be275404ec5cb13b601a61f789d2808b00f412b83af008a1cc43aa832100d23bfc26485cb13ee28241f78a2e808b01145228257013a09fc1d78a41066202b45178b8d148200f412b83ef1412443446088cd112e3cdc0c78a6512960e9c4e781a5097a28520d2c6c3018620740cdc25707d60f9c0fd85bd185e08042008d07095e14a48e8418f9e1e187c31d86371a0e30bc1008736815b0ebc04e80ad1581063678781ff03fa30bc17b8d06815b095c2e68f0e813b0114522825707d60fa404e85cf0d5e17042e589691e7a28dc1148a3d065a0a8c0ff89cf0d8e130c26782cd070e285448180c121710276022803d04ae28bc04e80ad045102760228a2f007a027451180ad93ee0fbc2648a08813b011452285c5146e28bc01e83eb07d217444b489f707de282426686b112063cf40d289cf03fe1b1c1c382cd099a240c19784bf142a030477a868680eb1ac40c6404584ae0fac1f3876d008a02b403a809d123a1544114863d1b3e172c50d867f0df228642e889c512be0d7c19681ff13d6088c5d389ad031b0cfc425409d80ea02b401e84c9013a063c17b829909860eac31d8d9f14ca1d2437186f90a52133c2e8819b031a0e2c147895b140623dc4fe81f913810a3e1f78961145223ec50789c703f30cb40ff80c108020b345e1419b92b2279c4f688f513d226fc4f7832d03fe1a8c06086c908f20b341c381f8831f027412b876b007a037e10a89f2813b095c3b583af07d60fa42e786af0b82133c2e58eff140a259447f8a3309863cf419686c703fe28444e584790182) (ReplayFast.packedGroup 6 0x63c5db893a856300141f28425056201c4037800902ea081460a83ca8563006c1b583652062107c00d80631222079c13442ad808a0d04423842d00422c241e84273948a290c4fd89d11462289c238827317aa109487342738e9a062c44380110a0613fc1b2893114163d644dd40ad808a004c0568f7d148901162e885c7000a211c216841f0042006c022866b044e09cc03282b312fe2dec11d8975108e10941d1800900de0ac4156840112f10ace1f280091ab909ce11380450cd61d342e885c7000a211c21282b3001201c403790e7045e0ac41398a3713ee0adc50a4273884a439c037800904e60ae419886d71182207c15d89c9137e0adc4e142bb8dce0e1c1af834c85731094873806f001228d44fa8a13056f100415642b59c86163472f42b1808a0fa41f382b08567274c1f385c713ba011433585d1000a211c1f48425001201bc87382ad0802275c158c0cd097615cc3cb42ad87ca006c1f38c2721bd0a8e51789db145a2a144d7428f857210b401082b2808b011400989e284ff11cc458427b84f6261c4be898084f7386c2fc85f7145d09ce1f583e50d2e1a8434c85ab145909c61b8835f134509560d080c11e8108ae34b86d882db13ac0b64143805a050a10ec5530561085e3c0858283f30cd48f041f39dba08820ebc28117cd069635f8e1882371d7c08d419b800a329206ec02701b9063e3a98398831b1a7475740138dfe004a0c3c01921dd03fe02a80fe82ef137c6ff416d8d1a10a20a1c24d030d04a62208fc682431764817411b8c8e2d1a07dc4431b61038e220884881bb094c31040bb8d9612ca03ac45f09c901ce2208072802701d412b80bb01ba312c009917700ea004c12b80bb01ba3c24625801b1a7a012206ec0bb00ea004c05682570036037407183a101f63e9c1ec40fb817603ec42f822b12cd03ee06e80750026095c05680bb01c60e8402286990ec603ec14683d507d60f9c7ad8f5d03fa07fc789863d146503ee03a801307ad038e5218763147d037605d8075002602b401e800515820d0415e8d3d0b8e32c41ec8a43147226841cf839b04fe1b0c34c8201129a27442e682990d7e26ec1958bef0996241206ac1d712c2254c0ed894e8177123c03a83450026095c05680dd01aa02ea06ec075068a004c2e580ad007a0954266829901ab0e841ea4075815a011401e825707d60fa44f28075134a037407189d90ed2277c2e585c501aa276c4ee88f3065203ec1f789d50d623cf42e889bd12ae0d940ff8ba681f701144e940e381ba011403a89a513a6011404e84c313ae13244ea803d07de276c2e78be912ae133c193852d11e5027626489d5013a00f206ec04500ea269435282cb015a279412b83e907ce3c3c4f08765065627640718f47137a0d9406e89d70e8e12ec262893d097a0c6447989d50e92440c7c8863b185e201c5cf8d0681bb095c02280ad13ca01d44d286a51e1e2784195876513b2038c7a389bd06ca1b9c07d811b1ec6037431d80f91a0e0e3c73b8fa2823703ec02289e104ae01d44d286a51e1e0cac3b289d9171a00f449e84cb13aa0fbc4ed85bf185e100445a886b0db103ee12b8045002602b44f28075134a27843b289d901c63d1c4de8365171a00f447980fb13aa15fc4d283e70a2e127448a80972412351207dc4a70902135a071c04504ae27843b289d900ea269435280ad13ca14a42a2854713ae24f407188f3171a01144f082cb065603ec4de811b10e2232c889411b808a278406186c304ae3c3c05689e5095e10044ee8bef0c6e066a07dc0c3008a278436182571e1e02b44f283eb07d21be479e83a71b3e187c31b8d07185e0e541008815060a226c43887370956276c35d89d481c7011405689e504ae27843b289d90a8a275c2a3893d018614a403a89a50656132c7bc89d480eb011405689e500ea278412b87650e222762067c3e507d202bc28b812080eb011401e8257019e01d44ef876913b2132426184cf13aa275c47989d307de11e406089db0b9e17045f4895713ba12b419981ff10de226c3fa85b30ca2085a03ac03d0b9601d406dc06913b503661f789d4819f011412b827b13b21da44ef80450133006c06a81a48027011412b8013019e02644ec876901b6277a06ac5cb13b600f4266806980d2275204cc045019e004c26189d701323bdc26489d5036e23cc23c86a30316095c06c89a50652317404d87c701aa20243868f9081b306dc06c4099819e011400984c913aa1a8c26189d70316245428284cf122a275423c88f301320356630848c819f004c056842b083e035426481b90a4a033a06cd07d0b4d033e0dc801f003606ec059841f00c610ac0d9810f0d96204449883a12376130c14680cf044241d206ac013015a10ac1f4842507ce035418c831107420e7c1cd827f144e27444a6854f0d6612ec4dd8a1706ca14c206ac0d500260d141e940d581aa095c0568b2701760f1c00983450036007c06c877f0e92038c13982be81c710ac212817723e103662168ecf055a364406ac257015a2c9c05d842b0042006c00f8ee11e8e0e9c0b9903f021e0adc63a40bb947e1da451340b190222432009c257002602c41468221031e1d8c1e3801b164e087436680e28163004c12b80451e1e02c43348f62816301140c782570eca276405888f301b226f437382cd066e02b44f28f0f0026)) (q (ReplayFast.packedGroup 6 0xaf417181d106c209a42f887170c1e17bc4ef869508ea3bec3314307802609c40568faf13b226b40ca914d1282230c466913d101220e44e2888f06b20a6c15391dd12f6287c0e8860f04d108de8848236860b09cc00986b90036007c35b82ffa006058a172c42b084a1b447e68bcd0a5e246a139c27315850b3e13889d9002604745108f310ee2001450f42bb800a277a15cc0f3178d0ab636586cd02390a56117897684e703cc139801f002610ac82582cf04e20fac00d83e9052a39d434a86b70d7202e45da8915123a249c109c1a7054e084a14ac01f085609cc08982cf002609c42168021055a095c3958f67052a08dc884811c855b007c2158273022609c4009874d0ef61e1c07780f7176a27c448a891d126224a448881a7071a0cc48a688cd10720efc5fd836d121e08bc48642a58012335a151c9d70a5e279213dc2a1053607b466189790a5e26220f6c1ed12d509ce13880210036109400f80f31902245448e89171cea069c2388bc71b760a4c8c3890e84e310b40108b23108e006c6b98b4a844b1ab4798421388ea36ea055c0ab0d6e07520f7c5d1158107561f283e90a36129206ac20d0042006c0f783eb07ca035435a85ab0c1626cc0ea8980840b0b9440687f50425080e1f583e70dc61bcc1cb89cd133a0e4c26941ed83da14cc49941ed8a5214bc15b895c83cf07b411241b393aa067448c41af91ee06844ea401380262b020cfc0091969063e3258cc0816300ac84a4045808a259415089de808b0a9415389568027211c1f2804516f6067c0c785f1035e079c00981e90162002412d8f2e816302c42fa89b306ca043e11789ca816326bc1b2822f138d004e5bd8203073a0d040f381d1035e063c0cf80130e9a0114423841f0036019413d85cf04e21e4c10280130856007c13983d10bf206e40dd81b30af6451c08780b084e309ec0e883eb07d209c413985f91d520ae2139c98106f226ca138c0130e9a081610285f913663d4c51d420592de3d4c4c1420383ce07440d7818f033e004c3a68045040609ec2e782050bf2277c4d98eb514750816009874d12de260c1028f52840706bc0c7819f16f60114423822f0405079e0f3818f0be22dec0228847085a0fac00d842504e209a413d8eb30cfa0a8c02542718036107c0328b7b031e211c11781af033e01141018341073a09ca101c0130e9a09c40f180110cb201f44ef89b313960c941c382030575079e0d7818f0be2067c022884707d60f9416a8683044216ac13d826903ce09c40088bdb182219646d741e786220c1c13941af808a063c0d781e6844b0fac1f287ca83cf10b41f5827b03d61af475941af9dee2b720c7c19f008a10b420f818f0c26173c11281af16f6004c3ca83290756006c21290df00dd06be16982d5062a09c4008418f83ce3744112818f033e2dec423841f00360cec138822f00ca06bc102c97306e225ba0f3cb7b040a211c0f3427184e23622139d13f07a108965bd884706820e7400d8272835f37446cb915b22b9063e5bd8205008a211c216841f031e07a430c8305035d079e1f282fe835f107c022842d031e07a430c819f00262dec102884706520894156418f808a067c00983210652063c216841f0c2607445bd8205108e0c9c0f381af06920ab20d7c01307d60f9c3ca863d035d0ca636586cd0f290c9e010801b03ee0cec1564321885a011420f861316f60814423830587ca0d0417fc00918660ab662483e5084a01bc0048fbb1c92469c751418f885a011420f861316f6211c21282ff00de0e740c78c4905590bfe212842d008a107c3098c4916f60bfc36582a285ff10b4022841f0c2631240cf801316f610943ca86cd05470ea403741af85461a84009874d035e27744f089a50b2645ac6a341af8d4229440d78a35136a0dc429f41af8d42004c3a686d7150a23244d888850b25067e5bd8045147a0bfc15389e3073a1094216819f2292081442389f708e6006c212804b031e0c145b6806f00ee06ba182c01b07490bfe0cf8045147a211c216841f07ca109417f863f0b8627dc3098a2f08e60ad47498e0485ff08840228425085a067c8a48b7b00360eac87142cb80123a8a0cfc425108e2dec1f583e71dae28dc0228a3d0596188c52283ab00de1b3400d82ff0ca20a9c12b89e306822edc3c2892f1446067c86f804b035f06bc5e342ff884a2dec1f583e71dae28dc0228a3d0596188c52283ab00de1b34110801b21bd0b2e0228a3d108e0b2c4fb84731cc10b2e0228a3d16f60814423842b0036109400f829f054e261c4f1822f068201bc5db89f70096044c2398b8318a2313c86142c191ae453215fc2c1057e287a160c47308ea27aa15fc47113e5081e1f583e7040d0a5e7a68293052e277a15ec32b1f32453215ccdb512dd0ade1f483e7019a12ea159ca430a5e2882158c337065e2782156c1af1cea0ea2139ce6b0095063e20f801b17ae018a056c0ad0342068c4ec40ad91e6069c47c4045808a02b41cd8341000a211c212807100de08141e8909f02e21a1488740ad9d0601141a085cd0ba2171c00280ad0e9a1e443c18273031e28dc5208a2f139e288c30e88c1112e3e8440b91c9238a267c297894b14fe28520c7c5d10b9a01141a08e83015a1e443c182730cd61d3442382ad03160ac44df89c7139a2714238861d110e23042818fa11226) (ReplayFast.packedGroup 6 0x6c05780630026302439686ad09b507b612b82a103da08da150c0130036107c05780650be2183c1398221062a066c00841ed8026107c00d80af00c602ac12b81a700ca09c41f583e70dc61bcc16781ed0f360afc19282a1021e272c4e883c310663e8462c8735131a187c3118ed713910afe0d389b3135226ec153829511ba238c436883907860be48a984c713550a861ac82bf002107b60d380130036107c057806500c635ac0f682a1042626d2150c6f3059e1a3c34281a706620c1446088cd1f4220e45fd83c3077e0a841a441ed8026006c20f80af00ca35ac37982cf0dc6069c1f48425139a268c4e88331229a23040f68fa10b8e1b14294852f0816270a11bc257034e004c00d841f015e01940318271084a1cb461187990d5a08dc4da8213139a0ace89e806e84270c945218359220a20cc7d091c9238a14a41598213129108de00986970d0619f420f801b015e018c05581a706621b5c46088cd1f4220e45fd8237059e0f0c1df82a106a60c0c4e043538d0619f41a4c35912a626ec4c591c5075224e2181c42b07ca10944c68955138e27441d489bf1276153c23883ef0a663a8211bc331034e004c20f801b015e018c05586d7119a20e45fd8065227a08bc11b89370b8e3b64150895082e71b8c0b942f586de0bd205cc27113b20c94002828d00260fac1f48f31144e0e3418186950de627141ac83bb106e202c3378257023a17442e5895f1432076460240af817202bc33680b9002602bc337872a86070ab43378256817302bc05c828d0442089412b827106910bfe4dd829587d60f9c62c87351316187c3118ed7136105ce1ac888f00223744419864b239502e6057828d0442089412b8013084a1de479886b50d720d4c05c8a21135a28646a388c3119a202441c8ed3111e25ec4e28141845e01c205cc353002602bc14682211e621ae435a822504ae09cc37683db0ef2069c0a080b9140e28144d48a0108ea2f140088389070e0db44c98295138102e61a981a7002602bc37683ad0172413c3a540b986a6004c057828d04423cc435c86b5044a095c13986ed07b61de400d801f0a9202e417f801b003e06ac0b9901e817314a400d801f01720c0c5da817310210c0e494892112360cc45e283031ef10d4e00980af051a088479886b90d6a1a5c112825704e209cc37683db0ef227644ef89e113aa276c4d284750656351c45888c11196187c79b8889069e14a42b5818b015a0d4c773891486a703bc0b1434f87d20f9c3a590f9063224f425d91ef13ad08961388013043a08940f3427384e2004c2f78ab4815f109413980af00de05c40b0cef702c10d2636f879a867f00440f183e500f62d7c6628ab50011043e1388297054e043a199c0130d6a1ab435c89af136a26cc1538bc486531b7c12b432792e244f449a4307936a0db44c1430581560c068a686d705c31a744d442cf871a0e1c4e842bd87d60f9430585aa83db0e3446088cd1f4220e436283c3054207b211bc42507d210ac2a7840b06621b5c46088cd1f4220e415e823717f6268211bc331071a14bc11b8739140618ac4c942bd97f6265211bc52f0f421ce44a2862b126d07be2168021002609c408e823703cf1a9c4ec89e10ede277a057c27100260c1405781e7000a3cc40f7811c84f70a4c150874512a1079e138801303ce3cc410ec21d05c227620f3c22116a62f1c61e83b91e0102be182801307d60fa405782d504f502be139815f01f2095c0578271002610ac5f981e70f0e1dec4f089cd14860e1c37583511042236c36285290566084e15b8a1283cf084c0f3429b85360a9c4c0421384422d4c77941e784e2095c2f7842b04e62fcc18280af03ce057c07c8013085a0fac01083e91e621a54371823d0426277c4e58a3f070e0d4441088db0d8a14a429782b71421084e13883eb07ce084c4f289bd07260d4441088db0e6a083e30f86231dae27720f3c27100260fac00d83e913b228843658787143e0a9c11081e30d2a1bcc4e2835906b626b44bd8faf19860122057c30504e609c400986d30576095c15e8bc71e621e6c0af8163059e02bc07c809512f62764513860f06620e3468f872d04d2271437181d106a2208c40588c5232e2f3c4d681e7143102be13983050576095c15e8bc704e21b4c0098f310f360c1c1f583e9059e083c057897104f71bcc73a8694815f26241c68163012a057c07c8331002610ac1a586eb17e609ec41091111baa3ebc05788ed12ee441c57080c1118225e47d082b70a521b12107c27302c602540af80f9060a0aec12b82bd178e09c436980131e621e6c183842b0c1e347c396826917e61b8c0e8827b101220848cb820f070e0d42107c013134602bc66181e7138225544e3869d05420c04107427b8662236c4618ae104f627441c686c50a5214bc190c2b7138509ee41a88db00260e1c1df83c306b20c8419391c90a5e09ec4d54327937602bc505432183060ada183c0131e62095c138842b13ca057c07c82cf12e6183c68f872d17e626f4371839306a2208446d91c905c714a415b82a2859f0b3c5dc8c8b03c62ad41298dc0859f14ac5aa8c8d156a092449542bb8da609c4009811d059e3cc43b7877305750af6009827304e202b40558faf060a0fac1f4874d060e069c4ea89a5032e1a74195914d127a2324461913d116620244de8163012a))) (q (q (ReplayFast.packedGroup 6 0xfac1f283e913be17bc23a869518520884146800881b309c4056809904ae004c05587190e3e276421583eb07d210941f380050ef61a5436886cf1f9a275c15189dd186e02e620089d2813309c405680130e9a00f405c8005013204743768f311eae1adc06d409981721d3404c40b9815e02b413889df044a09dc624409984e202b404c40af815a02ac1388013085a107c1f584250be21c84391871b04ae00f415d82ad13c240ac16a800504420c5402280110b9e298c4ed89d31bc6070c06c40ad815609c4009842d0856107c1f5801b07d2109405682ad015e0ecc110822520560444031851f0d6e3cc434a811d0de606942e885cb06ce02e47fd411187d610b40558271015a0ab4212841f002602bc1d982212056089400d811100ca3f3c4db83b507661d3401e917304b60abc2c68da2822309c40568425002602bc1d98221044a04440b9811d221201c20b9c0130042006c2e885cb03ea3ebc025411182e60fac21680ab04e202b41568425083e004c05783b3044240ac3a683e904d204440f783610d5a237c34a8f050de60db44b8417387d610b40558271015a0ab4212841f002602bc1d98221205608943a68e93022202e408e8013221210b4010823d0cd20e9a05cc3eb085a02ac13880ad055a109420f8013015e0ed41d98221205608941f486ad11be1a5478286f306b20a7405c4111a382106a057c0ad015e0ee40d38221044a078c42f828f12bd02be05780ad0e9a00f413882ad0156004c216841f07d610941f38173044a40ac6e8818903c6410c6e48111191a3c546d2858d055d04460888010831302b4138801304f60a4c2e8811d2212265c3b9899c82e702ac009851b085608845e3911705a20042057c271031202bc5e382b9038d02be00980ab0856107c28f86b704e202b400d8f31044a088c08e40ad8156004c20f83eb00360fa412b871f0e3202bc0b98f310d2a02b428d80630312079c0cd8b6120862f940f1419b885610947e686cb0da213ec0cd81ed06de07545be849d02722e720f6c929122224c448d83310d3e14bc5d041e7885610947e686d1179a2eec0cd81d506de0b9449841d5937614bc4d5419b935a0dbc48e4189833a069c48e41738156004c390801b0442066c0f980111f9e2d4a056c0ab14be095c05680af002610ac21286d1063e0c6c36586cd1f9a05cc4d689ff144e28345108325229a1e844608941103e44f40d589c503120d64731417384ae1b3436880ad015e02ac27d8013034e05cc1988305119622242b4856d08e227a429789fa82e710ac2128fcd0d9a1b2c18d86d1003e290c50982130a5e44f47c99137179902b6056817309a902b60b98271015a004c05587190e3e10ac1f583e90d2a08845e3828d0336445c19f417384e202b405580130e320fac28d81c7178e2dd416e40af802602ac38c871f07d60fa41698695061e27c4057849d09a902be215841f1f5e3dea055c0130156107c00d80af00c63ebc0328cc30ac902ae00d80af21de079c294827102e6004c00d841f015e018c05589e503aa278437689a513b21cac604874d0ef645344ef88cb08ea22242b58197127a152426841e784e205cc009801b083e02bc03180ab13ca075437683e907ce079c60488bd04e205cc00d841f015e004c03180ab13ca1bb40f3872b0ef6277c4ec84750e5a1a0c60489d50e9a1b344d289d7056e230446488cb1e6e22cc3d1834f23de187c49e8661008a0a5c1d480ad18ba23ca0f3c27102e62694009801b083e02bc03280ab13ca07544f0832b0dda308c4ed89d90be2183c4ef847503ce095c5e7827311920c44459874b0c3e19720eac6ed0d5a4192055c27102e60acc4de89d90036107c0578065002610ac2128731046e183c10e825703da1c743cd88dd11c2231444481d50a960a8c05542378e6209c40b982b3137a26944ec801308561094395874d03da237447088c5111207542a582a3056e19fc055823683ab1d341388173134a006c8a689e1098e012a055c27113b2004c00d841f015e01940318d6b13be11d475c82e303aa02ac79080ad1bd90b8e1f28ea10e9a09c44ec89d5090a15ac6ad80ef01590ade009872b0e9a09c439686ad046f45344f041ed8dd60e4c39891c50d8a0b8c49e41738026006c20f80af00ca018c0f689ad064a08dc12b81731ad61dec5108a270d3e1b5c46088cd103e20e415089c5227a08bc4a08997032a2fea150c359155505ce11b825705420c940098a1f054e0acc4e2838706b2379451086ad0ef21cb40b98a26846f004c00d841f015e01943a68f67044a287c153822083db004c00d841f015e01940f6874d0ec21dcc3ba8f67147e321451d41ed834e004c00d841f015e018c12b82a103da1bb43bc877b18121cb411b832505660adc1c38359077e004441b8475118a0c0451d42b78026006c20f80af00ca018c12b82a10dda1cb434b8c2318121dec3bc81a7021e27344e589c1138e11d45708bc5119622c41c488890c3e26342b5852907890ace009801b083e02bc0318425056508de009833307160e1c49c913d134507b60d3801303da08dc37186f3059e0ca452882130db623044668fa110720efc17f835913761b148e285290a5e24e415b89aa85ff274436285290a6614bc190893a85f30bfc4d942bf87862fec1c689a0842726d410989cc846f07b412b82a1083e) (ReplayFast.packedGroup 6 0x1941988425085a1df42d6863f0e9a0fac1ee801b07d201641c68063078606740d080af015a1a7436b88c111923e8445980b90c461cd439c88b10cbe1b8c37586e908da11bc03c869501fe2e142f8872d1d222eba05cc3c301720472031c837118a018a055c0d9003e004c04c878b04e2033a02cc0d9003e0194198809900261df43c5874d147e0a9c02c8063119a20e41e1819d034224c47d7890480c702ac03240598026036435c82d3003e02643be841f07d6006c1f4838b07120b3c4a689a10de644f4117869500c624c44c4805906e62d8206cc065003e0264009877d0f161d3406c8a3f13760a9c8a688cd1072223c4e8810f0716253489e8931033a0bd2087d14d119a20e444789d1066237941e1836f032a24c489e894c81b3004c04c878b003e036414d810f0dd60e34032874d054e26cc1ac834d18a6208a06cc01f071a01943a6811301b20b04088411d823a272a088c01f071a0194198809900261e2c3a681111396047473d83c2823b06740ca8927227a251a088c0650d3e007c1c68331002602643c58425085a1df401085ad0c7e1d3420f801b0c4622c439a914d1bca19dc46088cd06de088444b88390b5e0f0c0ff82010342065403c811100c623a44848907121e2e141d44111803e0db4032874d00260c9c088913d045e24da06cc01f00ca0cc404c80130efa1e2c3a689a301b20be433986d7119a20e41e1819d032a244489e893881b30cc446e88e3118a20e406c4113803e0e34032809900261e2c3a686eb023a26cc0898294823b0cc41ac8de482270cc446e88e3118a20e444780d98786068447886d709960b82032c021003e0264009877d0f121e2c3a68a3b14860a9c311838d00ca26d406c89cd0dd6473444740d9803e0264009878900ca1df452180210f1628ec31182a7084a10b42d6863f02821bcc16a89b5064a0e343a683eb07d20c1c4c183bd106e202c7698a2d0d6a307c34a40658132004c3be8789148600843c58a3b0c46007c1538425085a16b431f874d04e20fac1f482d30d7201944e686f30d2a0c3c60585ed23b101961c686eb0e6a238c41c80d9065a0cbc4b3890119863ebc4c1892906b63092010c01f0132004c3be87890f161d340108a3b148628d41538065040611cc4fa40d9877a0f0c1ae81a112523ebc48040658132004c3c48021146a1b3c1f583e900ca26d416986b90d29019604c80130f12008451a86cf003e1e2c51d82a70efa290c3a683eb07d20b6c03289cd05aa2ad434a86b5145a036411783071956260a06cc0210132004c3c486b5145a007c3c58a3b054e28d43be8a4304e210b42128643133a081c3138d77058a259c0ec8e0c80cb0e341f583e7111e1bac4198fa123aa1cd45ee899c8043007c04c80130efa1e2c3a683eb07ce0cc40328a33147e0e3406c89b3229a230446488c3119a207c7d087f5101220e4089802105aa0c4c4e585bd0dd647a2010c01301321e2c4d9877d0d9e28fc00f842d07d60fa421286950d6a28ac76989810542272c087822f0c86081c0104113803e0264009877d0f1628fc1c6874d04e21b8c37987351396187c44782070089036600980990f161df400f8a3f071a1b3c198874d04e20fac1f483e705a61ae434a86e30de6272c36d88c1119a3e8441c87350172187c76b829681730ef41e1835d0342249c7d788fe80cb019405c8ac08043008400d86cf003e0264009877d0f161d34138842d083e0fac21283e70c860b1415f85bd044206540fd8ab51ff608f4031913d1266250c0ec8210817302e406c801f0132004c3be878b0e9a10b421282070b86187c321811d0662044c34f914d1162230c239880913da3b4c4ba411d803e0cc43a6822f0556078c0888113935e269c34d827e82230cc434f8359116211cc4df40d9854e007a05cc01f002602643c582710172033e0228cc3053502e604c80130efa007c36786b907d60fa416986950de60b3c198874d015623044668fa110720f0c36786b907d60fa416986950de60b3c37183e7033a06840ca80b91f5e241462c873517ba23ba05cc6e3126223a44838c59067a0314378890e815f033c26588e8815b09c400981b31f5e06ba055c01f066202aa032c01f06620264009877d0e9a28e4153838d00ca26c40568efd078502b60ce81a112463ebc47e40ab8e9a1b6a032c331229a3794466836f06b220e449189c9078644f40ca8944803f09c43a6801301321e2c4ef877d13ca02ac3c489e1015e0fac1f480650d2a1bcc4de80ad11ba231438c842b083e006c00f914d134a1b544ea80cf00c62454089857d19010196138809900261df44f2878913c21e2c4ef874d0d6e1ad435c89d513b626946a388c11192225c7d08885015a26f403289dd0c4a263c117897303b63b7a032c74d04e20264009878913c21e2c4ef80ab0efa27940578ab507ca01946bb84fc80cb004c04c878b0efa09c43a689df13ca1e244f086b9134a1ad44ed8d4711823e8405689bd06561adc4ea8697015602bc55a842d083e0f9400d8425040e187c32189d3045e11cc1f7806512e6235445840af85a60b544d289bd06561a7c0568d6711b902b6375839307d60f9c62c8735041e263a055c2710132004c3be89e50f16277c216842507ce1b44367914913ae277431180b91871026606c80130156026412b87190e3e02bc13880ad13b2)) (q (ReplayFast.packedGroup 6 0x1b2039c8a110ea1c4c039813d185907be09f8c2083db17ac2334107820e008a0becc1b16f210540be8d7883d712ec20a41e98ac6006a0f3c03308a243820edc1cb01a907661d1825083ab1c846d98b4e830f097c2f4818712d90086234802082db19ac0ea40218ade13a47e6844d028211340d3802102d9075645784ed1ac5073e3908db3115d035e06b814b076a078a0e1c4e908d205020d9c2df15c906be7448bd4834f1c8c745416d82da424a010c56f0e4243d433586df1b661e4c2498021115d063e32c818e834b0ce417441a1800e3802071c713007e112c80583fb0902161c81980e2833b00f416481e2822704dc5c540d78762379a006c1370c8a0032060c24105be1c341c1401b800e006a047c039011d02a640c901c8037035c00d8c9100f636e200dc0070035023e25080ef1f6201446e681eb016d006e00d846b01522d4c0478bb900724622047c07b0181006e06080a907c2035c0898e7500f6370c2ef80390872014c5a990451dee36f48c48d19083a11a409d83f91b7e3934240801a8027004c047419b802645820c6c013058d06260098fc282e7004c377414580263ef20a0c0130861008e009802282270304054807b20f23702060c0d70226322c32c80a90072013410f804b19162d545a99045219e3a24873841d08d241741fc80c1099617341418a928227035c64c9079015302a408980070be20192089c0d7015217c402c4111957e37e2058c0351da902a674980a8815f004c0e5825d1e661cfc45f40a9800e035c0888ef701ae044c0a08ccf028a09f4208843308aa2d4c73a807b03c63464126813905be016c05887af0f5a161c420885922a202bc2408dc302e622bc64e864f08ee2a5c5798553015105ce73a844d16a6191c3358c9d0f6e36fc274846907e63c6a0a2c41100f6078c68c88ad1b79050603d8da2822732647ef8c8b022611346468c8918b60b7c2088c9b0ca60504390866b0bd2184c2cf82f115e505066468c8918b60b7c6458c9d07ae0ecc572811d8b522ffa057c0130cca178c2268615015e29a434085b5039e1612089cc8d1912316c16f8031048210442198bb5192a1214468884510861fb43df8f0b014a16740078e391e0607742c3820d08f50446647807b1b6d043e62091590e320b7428f40a985e24704054849b09b503fe2088c7c81b71f0c05240d9890a142206bd1911fbe036482280d701b203fc01f8e3d01b620ec3258f171e46045c11f803f16a6043c389828509be2f3485e410f977642f206dcbcb01b503fe79181171e2e08fc6e18df71ba619643898e3d107637ec26f828481b3035c2f88009086e2d246eb8db7149a37841f085df006603646ed844f1db63a4483090471a3a371c22e823f04b6045c04280551b4e00b416f80df1bba139c6b28855105e1ffc3dd87db013e3f2c85f80d106be0594024900700d9037e009844f20c211a4274823100e1036601983e1177e2d4c06c90bd08b903662ef849f113e01cc6e340d781ae411406b803f21de03645e880db96a642f206cce3d01af41ec42e40d58bd225b2067c0130c6103066948c94817304fc77c40af8026178c235844d16b6421a056c165030617cc22e40ab828a47ca053c5e90479028e35f833b05dd02763de87ee8133078c38981370896418472e823f07fe158c04c8fdf1cdd02662208537114a3c2c46c850e80d300247234001814e0004051406580ca01a403d80091bb101a603280091b6d019603c807700c7333c7214059999e323a022c03d1c020924708403d849e2612010c73b1f15007e1868ffc8037137c865904c8027026400d8fa900260114010801f04ae026401e8a070eb6085c505403d84520262009c481008a007c01e825701322b0c267801300b20a643ad806480b3026410b80208027008400986b51d260af2022c01f007a09c400980450d6e1ad406d404584e2008400f8099013a278401e801307ca0fa44e9804512ae17344ed83ef13aa145425284bd099602544eb88f301820ac47b7899a808b09c402289dd0042007c04c809d13c2004c1f283e9041a0cd42eb82bd03a244743fb87f90f4623340c689d50a2a129425e84cb012a275c06b88f2808b09c4010801f013202744f082f70b8e16fc4c7895713b60a440fe869b1eb9008600f803d013209c4022806313b600842648068804309c4031804513b6008400f803d04ae004c77486ed00b201a2031c0450042007c01e825700261dc4153822100c61bb479880590d5a281c032ca2d07de27d2031c01f04ae1d7c01e809904e23ba42648298808b008400f8257013209c4009801b0d6a01141108f311dd2133c2e78048808b004c35a827107d60f9402282a7053e01944b94021803e095c138801307d60f944ef802114761d6c51f80630d6a3cc41108045053601960f48c6c80c709c44ef8013003e095c0108a3b0eb628fc376803d01be016600f809900261adc28a87288043007c01e80990992037c0098099099e23fc2648a050d5a1b2c01089b304e20fac1f283e90b9e01144b28221040a1a540e880d50c22303a010c01f007a095c04c827100260b4c35c8f310042277c51f875b1476132426784c311fe28444f98215043217044b28a3303fe011412a402180261ae41698f31003e095c04c827100363ea4774401f802602643c5802101b21ae405582d3003e) (ReplayFast.packedGroup 6 0x3ac05a83a702d62c72115c6510e6608ac0a38cee845700442ab91b911ca21d461082311a2a389a0b0c0310186194403f87330e9a3f7c02b822b00220ecc13d8247188e058413b874920ce1a443a18f75061202ac33f82ed053d09de0b88c3f0022091c1468b1d15b60c2c893806d1d1208bc6bd8eef0e2a005c024416180221944399874d1fbe05843a490670d221d0c7ba8309202609b633f82eb053d058602b823102c22a82115c0310186194403f87331d3e0ab400891b903de21d447242178206319a061c07f01861d340038bf7044206862bc870f01e608b465982d3038905e60aa80d4818701fc0bc807f0022030c3a681ff04ee093471f8e0482f307fc0a38cb8818701fc0ff8e4280ff00c4399874d1fbe156c327807f0342085c3a490670e86474418c838502f21a343718f1d097615e40614217842e06863a68fdf03ea0682061c74d059e2c0456f8aad16660ecc1db82cd04da1b24061879e8343068403f80310be20c54148913f04550a46327873308222cb2115c64f0e6601ec2ad8b3d045633945b480f320ae01446e68c65045a32cc242806d16624204810422b88be119456780710b5a09ac3198eb7081222ac0b284a71106150210bca77006106863a68fdf03ea01fc018873300f644fc327828d0e9a33141d98b1d1d120f4c069c3410e1d01fe018874d1fbe085c3a68fdf03ea001c0d0829103a200c43278733031603cc52c81e3058e01fc3dc88c50f92034c04a82df15f6470417482f116860c8c11542c783c6015c0a182b115b63bdc3878add058e34e2148c0310c9e156c399874d1fbe0a440fa8a70852306840ff8e45086a0a4489f8cb485230b640f1829103dd0b6609d90571a6506860d08e93000e41ec64f41a18062156c399874d1fbe06840fa864f14e10b2616b8ada842f07d453b41a1834217c418a8e9303fe381c10b90571a5507d63a491d103e9085e0798bd91a822b4c70141a19d260682018cfdf042e0b247528e931c5e00c40a38cf4858320a41be4031802209041d98fdf05821134008803120ae357a018c43f006204e460b82df0f661ebc536882d0f7a0d2c1c1800b0dfe3684467808502ca02940378481084e0b62168c13b1fe63c3406c42c9842e3f7c2f8831505a201ec16e82c9028e196c2ad807b051a1d345c282e319a2074463782df0af21c3c2d48af485933f7c0a3843300f60a3477b82c885bb051c66f42d39d120f4a168c07b20fe051c65742179fbe085c0ff8e60842f1d347ef855b05a6085c16880071816088416e82e105c72e940a980e9045a32cc0368aa503790b860f181d11a7e0b7c2bc870f0b522bc216ecc0b044210445928e5685ab15e4564421785a63f7c0038e0d1fbe302c226803704ba072c80981cf21a6085c01142d39fbe0b4c16a81ff1cd2078c158814719810b560ff8e4a85a73f7c0038e3f1c190b460038e4a84f730f413d8b6c859f2cf43488b0c8593330467e8c6f04ae3342163c2df15f5079683391d103c90b16014824d17d90b061608ebc856309346234111961e044415887730ec22d0a158c111161e2c743ac8b18830f136c0c382b083ef054c2bc8b6701d60b9c14c4041808207da160cc471d85046e3148a6f0236335a11cc5e904ba18620edc2470471036621d80d8839f09740ed417b8aee073a05cc441017102be0c680ae815b05ec05641e18d1a0782150c42f054107be22181ee857f039c25b42bd889a1f4215dc18d1761069e22681a6857310ec2ee42b7805e2eca159c03122c9078634281e083ef404c7a781f6856303cc26c429f87660a7a0cdc19b09750abe18d8685202e404a023c047055e0ac45448dec808f011c56a8df28563157c2ab8dea855f159c55f855b1be90ab674f85571d410aae2aa8d04854f0a9c2ab85611cb90a9e732855b1cb50a8e726855d1a450a8637d8a5a84a7094c008429f95fe2bb41b28b1a853b391409f8cb485372a1c5398a8106be29d214cc1bf0fd2071a14bc3b316190a5614a837106ca2bf214acae306be2ba2149caf716820d9458141f7839609740fb423184620042129c25319de04f46334253827e04e46ac42318fce094c677421599de08c4678411b88720852088cb0f1e522ce43ad8b0c80872c7c0218b4502361d8c5904047808e0442148cf0d0a690a3e2ff806e84ff01f403c8cb684fb10ec13e4225806a089206dc13700620b7c6aa848501b509f6705887901b109ee1238c4684ef052c72d8c471cb9090e0a18e03048e384a0a1c24d0486078a04ec2df182e050c04e87ae84eb1fac0524273890a0b7c6c180a484e301dc66b425b88ba01dc63f425980fa006a0c3c47d0949051e228825f030e051c033418788a2061a12bc13d07661c347f2912f018109561268e0484a704ac63f424f889a0bc435f87230a490356226825f21e2006406a412796ae049c68940ab82e202aa11cc13f06fd08de241848710fd08d68008cd28463155c67b42298d1a19fc25242258116008a111d0a70be5087600880d7118e36ea10cc2530496078a10bc355012103260038037039640747ed802301923f2210ac433086a3362109d0a519b5084616f8af0841f32ec8228cb4840f216c11a9218840b15dc11c4203810a048c05241ff84b207fa100c481089107fe179827500e201b427c8171215107f616f8139000107ee14181f582f2)))) (q (q (q (ReplayFast.packedGroup 6 0x45d41fb8e2b19e21114014844700723efc82e83f91ab6161c2408b57013a333201fcec100ce3ae472e803f089611046228c431fae4174715900b0b0e09142408f23022e228c7fb804b10363b0c10680d11ab63a1c01680a080cf3ae40338fdf1d863b042ef8e5d0c9a33c41258c45188600e482b8d751ab6107409d827907f503560048ea08157110c162409ba0f200c2020cb59003601e403e8cc080631d347ef800b0062001c020809b1d8637b472e8651077202ac66683d701aa053c5488edb025e356a06acccd08a2097c0e78ac7048238aa055cded008e15fc07f409b8082001c018800b0e9a026c06a8ccd07ae035c075864f0156053c0ab8a91025e01f469d40ab808203543a6800b000e026c2b380eb0c9e02ac07f40eb8136001c0188fdf00fa39ba06ac09b0ace001c018800b0e9a3f7c2bf80d50c9e03fa06ac5670e9a39bc32d80fe81370104003803100161d347ef8dfb1b7e193c04d8ccd07ae0ecc06a84ef029e099c6d68edb1a4a093c8c040d5999a114412f81cf158e09046d640ab88a217a412f80ab01a9026e003800b006236fc3a680470afe33341eb82968083001c018800b0082019e6f68cf100ee3972020c00700620104021c07900fa32f2020c00b000e00c464b807b1b7d00c60aa8127000e055422680410abe00c4005874d1fbe019c39980eb00220f5c06b81230136010c65c409b8e9a194458e874920ce1bd410a4043802204cc3a680d707ae13bc7ef81610086419c37a91d114ca38d2021c74d07ae2a540a685190d2634dc0218b0b099e181404d8a5282c33f7c589874923a20eb40364123889a1d347ef82d716262b2c58e8651197204cc1268a9502c23812075c00b0062010400380670e66157c3a68fdf07ae035c0758cb918fe19440b382cf02462c72075c031001601040aa800701d6019c0b98dc5047e117c399855f087e00ac02d87ab109e166c12d8d8082e7019c399844d0abe1d347ef82d700220f5c06b8dc515962c745898a950ca214646ab82551971019e7ef80668137026c57740eb800e055422680410062002c3a68fdf1d4a390c3998651077205cc1eb80ea82e709c472141618a3208e20aac0410abe00c4005874d1fbe15fc008800701fe0f5c0b0907b02a9058675e86511cb505561da855f0e9a1c345888f7516261ccc033cfff1cc10106018800b0e9a3f7c6f88dd90e66010422680071b76194400883d7043a2c743a490670dea3dd4184829f202634d2020cfdf1be21ccc3a680470afe01046dd8651043a0b3a020cdeb09be1d342bf80471fbe37c422f87330082114413282d7144a099422890d900ce00ec08b82b91a4101066f5874d192600441588dab04c607c42d1804081d703ac58e41538036030e01986aa8157146430c40318062002c03e807f96a6006c04982088063002c03f80310156001c0618127889a41ba061c74d1fbe3304645873301860f5c06b8b1d23a2299403640c38ab61d34061412394ca2aa2055c031089a01fc7ef864f000e41bc66040318ab6002c3a6857f0156001c01880ff87ae035c58640eb84be0b5a061cb3d059e1d241d68195155902fe27b801d03c102ae005874d0afe01fc2ad8fdf0c9e02ac0038e691982370c22881e307ae035c3868b111eea0444356872902e6119472b8411160902ae3278cdf2272392a03fc00b000e01e4018cb5300362ee4104400b801600c403f8007188a310c3a681a080ff00c43eb85f1062a00c4005874d00fe02ac146817916fa0682055c00b00fe001c0a38cbc80ff00c4005807b0be20c543a6800718060682018c00b017e20c408d80311d423ae4678802b199a04fc0ff8e5d0766091c02d87b3105a076c1a580ab1ab6030483f8e2a806302fc418800b1fbe01fc0188cf91a06030c87b8de918d5030e0b8883108223adc6734031801602fc03f8031000e030a018c07b02e200c475b81ff1ca6449c208842721ee421469d40c380f6399203fc83119b601ec03f40bf801602fc7508eb91b3a0bf4061814719e1030e75c8ccd02561c3421d8fdf1d8600ac0ff85e91cba0ecc123865100b61ecc3d88803105a3c2c0ed83830a1a0d2c16d8481090a356c075917b047a09ac8028ba4817f002c06180bf028e33e205fc0c301fe051c2b08c83017e415c63540ff828e336a061c07b199a01fc07f80c303fe399207fc1ff1b09030e386856117c6093471f8096817f03fc6808c3b19cd025e0038e0880ff001c72340319fbe001c737400b817e0584226803101861944146807f0e661d347ef8149106205c4445800b074e2a8400883b3163a05ac1cd83d315f60d0c0918a59012e319a091c0111fbe091c164822f00d902fe0b0844d0062030c328807f0e9a3f7c05f8011039e049c0b0844d00621ccc03f80c30ca200441d981cf163a054c06a8aa118fe048c10b4153802205540a98ca718ce0b7c0d28afa817f058422680310186194403f87330e9a3f7c00882470592073c05f81278e92419c34887431eea0c2413640bf80220ecc32887330e9a2c7405f81271d122fd45d240bf83162a840da81ad14b22ac405f8e89051a0f4c7b4834515f62d0c34f8bc0842b3dd4184829f183a184a0b0c161028e046a0b0c0c300fe00441d981610062194414687330e9a3f7c115883119de085426f91b90e1a239443a8c210a0e045c12984810156) (ReplayFast.packedGroup 6 0x41f41344003a14a00a40a38002804b024c5924003805241e40018025029601045c48b871649010603d8c5718aa2c92012c00300523f7c04c802520ae0102012c6df01e615f45ba87210f2605843a5868f11a5000e0148fdf0be216dc0018315004a052c0308ce11a0a342c5c48ced0866194c208870f1dee07d46598c7104c2154c2bc84770ff633fa030c025029601ec0014025805217c400183151fbe16dc079818b0afa1b7c20a8c1b20fe2dd4253847d0976120407a80bd06320c7406580cd211e41ac09083af041a415c020844d0e4205ec0ea913703be1e4c2c38609022e08fc39890670dc2094411e802504d601840328cb503c6380469984390139019603d8cdf198a318c651865305be0a4c57c8a4f0d322f02030c433116e0fd4422883d1006213c03081e3196e317c64f841105be0aca030c2a90ca611d46818c8709ce14ea001c0290006315c67b8c5503423a9c01480439d7e00ac21f8011079a04fc02d87b30f5e38fc3f687bd1c623bdc6b0870f041a09ca001c0f31fbe15f4021844d0e4236cc31a920500221b7c83f8415183605843c98d6d08fa12043a585870b321a3c712809f03be101c08b804b047e08340128061116e364c6a780031c39018663f8c670006329a021cfdf008601062be80f30dbe306c0c3867f0d6e00fe0b08bbc805300fc014814b008201848228029007e39f2030c0611cf90106014803f1cbe32fc0208bd280c705240b8816f01e206fa020c029007e41c473e403f807e411401f80410052052c030c22101ca402c83b86850d961b3426583db0f2500fe01f80290082018403280c300c6115c21b801b0012390472283e11db634cc7478d7d2036177c054cfdf1c95019602080c3007e01840148065003600242aa845709be078c8c6887b10e6229c42780a91c9606747498e0080cb00a40314061a27e010202cc15101d22e0403040418052052c01f8009008201648228065196901660209045196a08640208059008241147214067804e180a020c0670176032465a8c8b03c632ec8c68873109e21ec45384df026e0a8c22b8b59196e02a4020818f082e06744928c9f011e058a064c07900ca2d6400d40bb83c6390c72d8cb902aa36ec8c6813f00a621f45ac87b51c9e14d420b8e0501923982033c0bb196a2d7403340bb8432043c0f18221017200e47499057009609a408e8ac9037606dc0d880bb06ce076403640b9886e0a7472284df0e26155405c80fb10fa34cc3da80e90a6a41f4700410f9c862fdc033c2210072094418b831901e6048c0be4059a0fe0652021c035008500a60338029001201647198ea32046469a075c07b19b9027e2bb810e80b300a4075803709c603ac04f806700fa01ec83f805882df0524277817102de408403640eb813e00a40759023036903ae04f80090052019c075807d00f601640cac26905a903ae122824b1945027e014809f1ff2065204fc067001200fc0148ea701d6376470e8195089e00cc7478edb208e364c6a78117005a435c04280110faa0b7c3de90d1013d06560338009007e00a475380eb00ca335a075ce93185205e40758e9682f3408c66b8e1d00a6101400881951b26139c31681790f55065670e902319ae05244458ab9032a353a075c4630af603cc67480990dbe2dd424d840d043e40041e581610a3603aa0cac017002209a409c917f0b521f32014c067005200248da4029832a00a40d681b5806601f4355801a835b44fc014419b84921c4c56b8ad90afa1caa0cac02900ce00fc0048e931c3a44fc74f8dd90022091422087130762003416f8ef71a9d05863ce83a10f25010e2be80f319d2452c370847d033500a6014804300ce00fc004807b19c233642aa807d003603cc83e8ca3048a19642be826915ad00a6004804300ce101401f8cd71d3e3a5c029824b09be116c03281611c3a00a40ca87ab070246f20cac4df02f322640b9cfdf1d49058674b83e100a630ac15d8ea50e820042021c067007e010c004807b00fa016422b8cd90aaa11948938c7b1d6e059426f91af20ae22043e98c628087019c01f840f008600240f9840519ae30ac03284651d6e449c873816502ea364c46782331a9d03ae3cd906b075a0702033c0eb20e2019a0abca8f0a7a3c72075c0eb1d92055c6248c4d01c9048e079857d22961b7c091415781d633cc83885e082ab11142208cee803f007c147414f9d122f5a0a6c41d024f39d48c4400385be021413a800281eb0c3407a81ea81d703ac093864d1de23f7c7658c5101c9049e075803f024e137c2258f2320c2045c11f82850e260042093d1751d7e30f461f80e5889600e424a86df20163fdc83b821f219e132c74480e4813b04e404e41238afa33a401c87cd043e411436884b9046a0f2c83680e507b503ae83880ea81ff1eac7f940a38946028c02740eb807207cc73a91890096013420e80e720ba12541fc8d8b0b9e132c74480e519ee01dc6f940e58e7a1e6a021c2450496329a01fc043007e41c403440d592162924252409981ca12e420a403f807e44fc021403f807e026403d80a18012336a04cc03f008600e403d81f316fa07ec12840438086028404c917500d102667328dbf1cda026403440a1801200fc050807d1bb9028601f806796b20962021c067007e00240218ddc80cf00fc5ac8043003500fe06a803f1d82)) (q (ReplayFast.packedGroup 6 0x19603a80070102018c0348065086e177c667806301863b6c7478e411a66082c6be40918016054a03acccf00c6019c647800700e90236146800b04b1020600380090016118400d807d00162d4c0318cb517d6338a029c48500a501d6031807d033d000e821800280c73f7c8228b59000e002c00d806300ea01f47344075a0f2018c5ac80070016006c0408b1500fa332c5fe8e670c96001c005801b00fa20ac03a8ce3054502060318b59000e002c00d807d1ca1018e83c806316b2001c005801b105600e403e8e731816020433380608103018c0038b590016006c040807d00f20244660408180c62d64003800b003601f472b4063a0f22d64003800b003601f44158081011a192c0318c0719c50236003800b011a02045ac809183d201d6225803920ba01340258075201502065ac80070016006c046807900fa07a465f864b0101023683c8b59000e002c00d827f16b2001c00581e9086a006c78b823f00fa078c72a85df01c501ce0398cbc8103001c005882b007201340258127083a41741fc80758996170c2e684c116662ca42008b3680e720ec63b4067a086002a02cc14509de0162032c45700d1018e323864f005101863238655005101762658a7a80b3119425c84b5051d014e042802f09c2047c13e8e0b079e064c7964049835e053c02440438306081c11240418306010411792188027072c809803706aa004c048821b2189010627a8c78807b104c300858708323f841fe400ba0e2000e021907b0082002c65a81e3214a391c021800301e619ac83e814b007a38040558e448083010c83d805300b2010c7ef800b0006415c335814b00ba330465b8c5f008200f465d405d8016000c021866b029642946bf81e30866001432380f320fa1c3c01e822d0ba20a9c169805d082211dc42c87ad10ea20fc68d848109ae1b4465981bd022e14d470381ef012d01760f18e511ca6090c6234059801632e400581e301e6002c8528e5d0086000c83e866b1c0a052c01e80ab1cb5010e667800b00a639041f08e43214a01a472481e30086408c4188e451afa015409581770151010e667800b1c820f84667800b1c9232d410c81e31c8610dc5f590a500d2000c00280f320fa415c05c8ad11c0234cc2bc80631c96305c6be85df0101002e83f800a807b0164001400b8006001401290a51fbe16dc01e800b2046000c002864701e615e4021870f16ea018c335820d196635bc66791b51aba028403681c519be335463d826b075e177c1f0805509ce0aa44028854807b000c01e866b00160166002804381e615e45ba81a0807b000c002802500f6002c66791b5214a3a840bc8e96801744fc005803d008601ec66c4043807a046c005800320ae01ec1098c63008619ac6708e3f1946095c6624043800600140218671236a415c6318b65000a191c079907d0e1e15f46748d5d041a32cc240806d038a09ac1d782a9198a01cc400404396ca2b4201ec05300123f7c852800b007a046c00190570cd607d41ef864701e641f438785d10b9a01ec6728b7716e631a467c8cfd19fe32a420887330f6e27e45958b2f14aa216442b858f0b160cdc41f80750db2454411b88c2807b014c004800b0086046c00190a520ae19ac3238fdf00b2017400280f320fa1c3c6e6803c80bb3414635804119cd00f6116821f214a3f7c02c803d1a1a137c02e891f0822352c6768257198d01766388b4d18ca1ccc7dd84111f2a01b425390c880b333ac6818c6f08221fec566404380f6002a01ec5610555002e89f80030016010c66b90571a9e009c01e80030e9a30ac0028ad10ce1010e001800b0236002485290570086319c6778cf11c7e329c12b8010808700ac01ec11b0c8e03cc3878ef70dc2083410f822d03f6004412983b3048e016c3d98803055209ac03680a702ea05c4137400b8006002c01e866b1d4d00f60058003008600f2029c003000a0092021c00b000619ac021403d8cd633da005c11b000600147ef8ccf1d463a9474f8cd70496177c02990a5004a3bdc7508e971a9e47ec07f4003807a41e401e8003214a002a020c41121ed00f6838913f007a39f401e8ccf196a2fac001805d1dee2b446998e4b01ba078a01ec041007a00240754041807a000c32d874d199e0104109855b16ca2d8c66280f320fa0684134819b19b1010603d803d8082018472f907f00b200f470240598022408c72d8e4320fe1c3c02c8e05041a34dc15a82df143a382a020c061008234dc72f8e43087a32e410c801100ce1ecc3f680f300a241f41068e05056a295a020c00300c2397c074803517ee017402086491cc241f437081d304a1010600180611cbe004438580e90e9a01040fb8102808332e472f8219008101860308ccf1d4501860018061199e01946a790231d3e1c2432b874d00221cac1d9813d16362a7c0dc8b3b214a0ab2032c0612046333c74f80030e1203cc32b80331e4210840a88e9f0e9a004439583b3153e2c6c0958d9317e205ac0c2406185960a9400180110e16092432b840500c21184046809900ca002475b8d4f1b26100c75040999e7618d44468b66811b03cc001874d00831cac0208ad880c3000c00882490cae02340308ccf1a9e03740b94061a14a0182046c00300221c2c3a6872b15b241fc13440658af203cc001874d0292071c069829880c300d4079808c8083) (ReplayFast.packedGroup 6 0xb047e940b7809e03cc0088041048e0214096811b005605bc02d80890162017c00e80830f563bb403b8ccf006a0624003800b025611747e980b386960534053404f999e017c041801d016200d40c48089010a001c00580cf016604ac0a780e908ba02bc21f84e700fa00440b9862d0f563bb4080834b014e0a0c140902101da02d470b804e8167333c003800b010a0104058805f0106033c044808b02ae03ac0a480b30fb221441478a7d0dfe1c840ca8146816705cc860408b80ee010202fc0352161010e08f80d68083001c00d8085008a0104055812d024210fc0088103199e02bc03f80c90f563bb402180a100be1ecc3f6814301de00d401181c9000e01fc0428045025a048401580b705b63f740ee405f8106022c2488090808702140038045025a048421f801b0022040c6678041015602bc03f80c90f563bb401a81330442002c067804301e602440af80ef01c21384059808301fa05940a692188083001c0968121199e017c06780f3008238fc03f4041825a001c0908485010a02540058ccf019e058c022801b002204cc21f81430192299c3d587af0f62010477687bd1e16064c048405f800e0214022812d0242006c050805f01e6137c2ac82d102860476749807e80bf001c050812d0242333c0428045023a040c110800b00be02442778d63029605e41eb80310e6638fc03f8143017f06e430681bb23a21ea405f874283772c5c58383ef161506e60f28aca80bf001c08e845f012a04b40908ccf0036021400580f900be0564102814a82df001c005816f002106de03b80d6810b02140dad07b199d02167498033025a001c00580d7011a06dc0da8edb1d22034c04c8011010a037c06e90d70faa1ef402580d1051506de0038121047e091483191b4836b04b47ef80cd025341ec8da40cd8152001c07180cd0016035c0198189149a177c67180dd025200420bac077017104ee09d81748307055c03b811c82db001c0508183012105361418281046904b64158039000e002c805814d07f104660968b94821f068403f40f5808a0ee40a340c9826614d204bc0970126046406440f381e6001c08740f3851a03cc07a800b013a2c5483d80fe81e717c414680f302da333c00580e3013a00e483b8b152312013407f846920163c8c78b87fd01e2132c2e6804900520ee40da4059845a087c15f8058836b157c32b8b0c836710bc2f285e70c0e0f8a0d8c3d714e906be3288f96835b088c101405f8abe017a0d3c1a72125043611d801d021906ae74080a6817f19fc3458355017d03160d58105018a37f204bc131012d068603b8074823f01dc0314097823e025a0cfc6470cae00a20cec4ef028104d608f8135029104b609681748337110460087130d1100f6220803c805f04f401740c1876603020cac55f0329026e294809a805f00bc13940c1827a03020cac65106ad064e24282b6831f3dd43a186f70a39061e2218da8830b19ec1a8417d800614d4008402180421532001c00304a505e6001821c82ef000c17e417580061f8a0b9c0031b8905c6001828882df000c5fc416d800630fa008c003002105ae0018b6a82af000c67a415580062dba0a9c0031be105460018b96829f000c6494149800631fa0a3c00319ed04fe0018c568257000c5e44127800638b2091c0031bdd04860018e42823b000c730410f8006396a081c00317ed03fe0018cee81eb000c75d40f3800630f2078c0031d7103ae0018cf081d3000c6f640e580063a5a071c0031d3d03760018ea081af000c6ec40d38006353a066c0031855032e0018d5a8193000c6ac40c38006319a05ec0031ac102ee0018b988173000c69040ab800634da054c0031d4902860018e5c813f000c6f9409d800637aa04cc0031b25025e0018d128127000c6cd409180063602046c0031c3902060018e2a80ff000c702407d800636aa03dc0031c5101e60018d2e80eb000c6534073800638ba034c00317bd01960018be080c7000c66b4045800632e2012c00316e1008679a854a8037000c0058dba8007000c03d80030042006a001c00300f2008400380448007000c0108fdf000e01a2010c02100f2009202cd0c320424862012c007001601fa010c00320f600840498465159e2a3c2dd84b9000617c418a90e72355008604680030be20c5402c800708ca009403a802100b2001c65d8461197a137c0318cb5151e12e425380030be20c5401282a31916024c22c8d1718be036413e88730b0e213c0ab853b05061ccc8008aae80b300840318007001632d46458cbb196e158c2088ef718be3a3463e80728043016404680070042016465b40218042001c7498c9f1dee317c0328411197a002c645855d086601f442c884d0c9e052c0f1811d0aee084203ecc5f005e327c5ae800b191610cc00185f1062a20fc1f8848102da0f5c0f180d7023a06ca010c0030be20c547ef802080eb00d4093401b80fa001c0058fdf0036030c64d4069a0f6330202cca8f08ca001c00580590005019627d8003000e41ec10740459fbe002c6e14003999e018c8cf8ccf000601ec022406182ca0b0c22e4003808a018c03c800300c6001c6db4045808a3b3403a4045800e002c03a81b500ca0204003806100ea018c0348ccf0122018c72280a900c6177c0f18045025101960038075012201f403a80070122019466780630151))) (q (q (ReplayFast.packedGroup 6 0x2a2004c067008d000600880010012002c71f80130316333c24c803a8017001c087818b20f6333c8ba803a8013004c000818b0012002c006807520f6333c250803a801b001c03b807e8017062c00481cb044a023c01d8ccf055e02ba004c0070002062c004818d006e072c0eb81090506002c1e48fd71ce9002e0e58037002600ec011825d199d0026003807f034201ec03c8131000e01fc0348065002612040c580330012010401d815d1076228c857808100e6049c26f819a80030004005849d0025002e0c58001208a00ec667907b001604cc09780c28017062c000800d00160562006c18b208a00ec66781d10026377c00380cf001a00bc213851309de144453d800f14ea0a6c0cc810b14b9003e0c5801e801b001c00b400181e63bdc0c58001002a003a000c0070026062c019802d1076010400480010ffa41dc78b8ff70b9e41e42e684cb009200a47ef800d20d61d24088400983160fb4667845100110106791904700761144667402d83ce05746678f230001003e00984810316003c061883b21460b7c016814902ca06b200ac0071dee2c5422180130902061c3d88f0b02261fcc3d787bd000e005402080430076002466788b7083a161c037804b008a032a025c0130902061c3d88f0b0fe61ebc3de87ab1dda064c03b816c808b054405d80bd00b211ea021c013090200e4415907701a207f405d86670195003e020801303a203fc07585591dee030c0b182df001e000401c907701460172007c02d05be03fc2ac84df000e01140208015199e29bc13e8d5501b6095c2c3887b001e051c7cd847a808304cc09b80fe8017002c099812f2416030a005c0072416411401d8ccf0016005e16f804280170744905801309360bc4003801509de00bc00b800a802b050c12080448017004c73a80150015005e277814500d6005a017c2bd02f206c200bccad02fe39d40068105014e00646c54015801a13bc381806d050208bc8678f2b022a145c28d80170322012414a81a3032e291a006c181050601b2005cba9039a298428b8abb0346065c5258aa30302433a004c03b036a00ec21d84fb000e010c0058009009e355443e80770f6a05f408e4009807600240038043001603ac6aa887d0fca21dc3de887b0fda13ec08c8559008a333c0098011076200340d480d10096014401b820d00ea0904017400d8022355443d882d09f6046426f855904fa161c0aa816b01f210ec0b28169002a08fc12e807505be036c2c7858b001a0df404386e7030900560b185e90c2e186c08686b7154e1e2c3c68a8c801720ec004c03b001213ec0038ccf1fbe079c0c14009801600240a4800700ee0242004c03b232213ec0f38008801713ec30f80970076002c0038ccf0902079c020843b0ab2209c0b3887d1a021ed405580150185010627d803b199e079c0038041008702ac03b80c2808313ec003803b0c3e002c0218077020608840298587199e018423484610bd2050427884a50c5e439c03886810d6240040204061800e013e03b80a0808700ec029858709f6333c0f3815b0c3e002c003809701d611a427d85e9028213c417d86130cd603d40a383d720320042011c02308fe035201dc0011d260232000c001000e0482000c00101a6010c01d8edb01c500ee008824100860004069803b09f643bc8da8fdf0199000606b80130902000406890dd023d000600882df025e09041d880010f821eec4168eed070601dc03181290e26038c747809921ae037c06e40419dae175a00ec5f1033d004e7ef800b810a004c003800b003a3bdc0b1401d8082004404280830026001c005804f012a05640968063199e007403a8241019e13bc6b1806123a23d1c3d481aa80c3020c042812d00c6333c06780eb02ae004402080610762001c0058013009e02540ac84ef1ac6051c1eb8733006206e430681ba8107022c030c085000e002c009804f012a05642778041025a04ac5e380d702a6053c2958ccf019e03a46b1817907ae027c39980bf0061013e003800b009e017e77b80b8809f02140208077006b3bdc061401d806e072c0839012802b00ac21f852b00b5004e00e80850026030c003800b029e04b40318041002204bc1d8801501e61214545803500ea0b7c0d28a78806b0214009812d00c638fc6674015800e002c0428013029e010400883b1025a018c667801d019e081400a8e3f00e9005600880c305be0744075814f025e055c0a383d70abe1ccc0188a75151a2a542a1824e8027004c0e880410022091c01a802b003a001c0058171087e016c3d788410f7a1ecc41687ed199e005402780f300be0b7c060802f090a382c0528a790b1e162c043867523822a7454d87050d8616e40fc405f80820074003800b02e9013e01a8ccf0bd2004c0208011048e00ac00e8007001605c421f805b0f563bb43d9882d089a00441238007001605c403b80b905be013c37f872102f20e0a027ca7d0a4a067403784dd00c1004e01a8ccf00820044123801d000e002c0b880851cea01dc5e380b900fa17a401b81cb20263ccc12e80230746299c0098485054234240798a7d028900d6003800b008204b40db40259132039200ec041010a04b4003800b0086017c041801d016200d40c4808900820214003800b199e013c07980ef016a0b6c05b814f004a052409a80af00ea004412083b10166) (ReplayFast.packedGroup 5 0x11c07190a51062110438480dd002e02642ab8055024a018c4398eed0be6059475b8fdf00150036002801b0e9a005483d8fdf00221cac025802301e60ecc3868067001900560028001047e1d3400a801f0031005611f8ef7003a045c00a8067001300143a68009000203a401b805f013a3fcc22184df0f6203ec1688f0b0e12012428480410072080200ec005000208fc00e801fa14a20ec851803700be027422e816523ad0076002801b0e9a0024008800307662a34033801e801300140044019800a019c2bf4015800a42940b140138b9a0132002c005199e41140244005802615e4000812b003a033c002801500a2013407380f70996006481080a71f7201c4036860f018a29f200ac0130aee003c2bc80cf000203a400e8fdf02a61ccc02f91f700763bdc83d8031044e08b42e6807d002200b400f82e905be00545758ae50a2e0fbc57340138026019c000812a80273bdc01084ef20f6019c0ac801320f600c4033800100be00cc277845d09ba109c2908049087e239c45d4013819e3f7c390801280430074002805d019e3f7c226802100560af429180139eea004a015d07b006212642268049087e00ac03381410002017c01980cf01d200747ef81530936120477b81170a3622dc2c392150cd6003c00f873304ba0044016815905e201f416f8a6d15de0d2c3d491d1035500860678fdf089a358c28e818f0027006c83d80310022091c00e860f1fbe019c000800f004200b400f801302a500c60338036803b000400e8067019e03a200ec01d0a52011401885770af2027a022c069089a16846b6401da0f60074033814e803b007477b907b00d2113429084991c76019c0ac401d81363bdc83d8069008a161c007804f00ce0072027c01b0022091c2408049116e019c027404581361134309872f0bce1794249849b008a1a540bd813e80d31c840078069013600867ef8721089a00040338bc7025603a40e184e9004212c40d340698e361c847ef856f0e8615e4000801b003e00b40748153035e027a032cccf0091018e220850a80c3333c01d405d884606ca010c4690041016627d813a806700cc00d4053850e07b2001cef70005013e77b817080973e1400d4007800e006a024c0670075011e77b80d2808b019c5e3404389b6176c1a385d309a2031c77140418002048a00dc001003500de000814e806714ac0a7402f999e46d200ecc190e42125a003c00700390036003800c8037001c00d4029800e00a2016c00702f100960038b148047001c338401f800e0f5a00bc17701e2139c049401582720b7c541869114e9004e3998aca801f0004033809e801b0f5c58d400b804a)) (q (ReplayFast.packedGroup 3 0x121470580d90006161c2a9803f02c208a40214007801200a400380650072019c01b80130ff9001e004805700360004007806500ce00cc02080070021000e002907b0dfe000c2864007800a00e404e871300be04f47f987b30f62229c7858ab702a600f43238053000d002e83d814e8013019c005907b001a005477b800b20f6000401b805f00b23fcc00480178f56428c77680ac802b0014079400b80ce001400a800b01fe009404e4015802a019c02040158016006c00a803500ee019c02f40158e12006c32b800b1dee019c0008033029e009c02c8eeb0bbe3f7c0a9400d800200ca005c005199e003478b8061005e) (ReplayFast.packedGroup 2 0x2001c00190a50016053c0308f23000a000c8528ef710760572003c0050006429477b80570002027402f803308860164013801700b5000e0048005000e3f7c77b907b002a00040078067178e017c074866b0dbe00dc02c80331fe6137c22187af0f62210478590790092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30252 : (runProg 6 (evenMask 217) (s30252,get4 s30252 0) p30252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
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
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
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
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h68 h71 h85 h94 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u4 := (R u68 Z141 68)
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s30252 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z4600,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1773,Z6474,Z1773,Z1773⟩,⟨Z2777,Z7502,Z2777,Z2777⟩⟩,⟨⟨(R u8 (R (R Z378 u4 4) u7 7) 8),Z3752,(R u8 (R (R Z378 u4 4) u7 7) 8),(R u8 (R (R Z378 u4 4) u7 7) 8)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5125,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z2117,Z6926,Z2117,Z2117⟩,⟨(R u121 Z2932 121),(R Z7694 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z643,Z4112,Z643,Z643⟩,⟨(R u27 Z1371 27),Z5689,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2342,Z7028,Z2342,Z2342⟩,Z3160⟩,⟨⟨(R u71 Z764 71),Z4356,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1525,Z6092,Z1525,Z1525⟩,⟨(R u57 Z2490 57),(R Z7335 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1027 68),Z4664,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1891 101),(R Z6530 u94 94),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2807,Z7526,Z2807,Z2807⟩⟩,⟨⟨Z481,Z3811,Z481,Z481⟩,⟨(R u8 Z1218 8),Z5189,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2158 108),(R Z6948 u94 94),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2951 57),(R Z7743 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z676,Z4168,Z676,Z676⟩,⟨(R u91 Z1393 91),Z5751,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,(R Z7194 u104 104),Z2378,Z2378⟩,Z3198⟩,⟨⟨(R u8 Z794 8),Z4420,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1586 91),Z6234,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2579 116),(R Z7375 u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,Z4724,Z1106,Z1106⟩,⟨(R u37 Z1913 37),(R Z6609 u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2855,Z7643,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z522 27),Z3858,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1250 u72 72),Z5442,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2253 108),Z6980,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2998,(R Z7809 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z694,Z4228,Z694,Z694⟩,⟨(R u91 Z1425 91),Z5869,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2407,Z7237,Z2407,Z2407⟩,Z3246⟩,⟨⟨Z826,Z4480,Z826,Z826⟩,⟨Z1630,Z6314,Z1630,Z1630⟩,⟨(R u116 Z2675 116),Z7431,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3418⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3707,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1133,Z5089,Z1133,Z1133⟩,⟨(R u101 Z1995 101),(R Z6906 u94 94),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2884 u52 52),(R Z7665 u104 104),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u108 Z595 108),Z3885,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1329,Z5587,Z1329,Z1329⟩,⟨(R u37 Z2285 37),Z7000,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R Z722 u94 94),Z4292,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1505,(R Z6060 u94 94),Z1505,Z1505⟩,⟨Z2449,(R Z7271 u104 104),Z2449,Z2449⟩,Z3274⟩,⟨⟨Z906,Z4544,Z906,Z906⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6372 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2714 37),Z7451,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),Z4616,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1813 u67 67) u100 100),Z6486,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2786,Z7507,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z434 65),Z3762,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u71 Z1193 71),(R Z5138 u100 100),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2138 u44 44),Z6932,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2937 121),(R Z7699 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z656,Z4128,Z656,Z656⟩,⟨(R u91 Z1379 91),Z5723,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2351,Z7035,Z2351,Z2351⟩,Z3172⟩,⟨⟨Z773,Z4368,Z773,Z773⟩,⟨(R u27 Z1558 27),Z6100,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2548,Z7341,Z2548,Z2548⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1033 116),Z4676,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1896 101),(R Z6538 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2817,(R Z7540 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z497,Z3817,Z497,Z497⟩,⟨Z1223,Z5264,Z1223,Z1223⟩,⟨Z2181,Z6953,Z2181,Z2181⟩,⟨(R u57 Z2955 57),Z7756,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z680,Z4180,Z680,Z680⟩,⟨(R u27 Z1397 27),(R Z5770 u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,Z7200,Z2382,Z2382⟩,(R Z3207 u94 94)⟩,⟨⟨Z800,Z4436,Z800,Z800⟩,⟨(R u91 Z1596 91),Z6254,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,Z7402,Z2585,Z2585⟩,Z3347⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u72 72),Z3642,(R (R u68 (R Z188 u67 67) 68) u72 72),(R (R u68 (R Z188 u67 67) 68) u72 72)⟩,⟨Z1110,Z4935,Z1110,Z1110⟩,⟨(R u101 Z1937 101),(R Z6618 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2861,Z7649,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z550 91),Z3862,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1254,Z5462,Z1254,Z1254⟩,⟨(R u108 Z2261 108),(R (R Z6984 u94 94) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7816 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z701,Z4244,Z701,Z701⟩,⟨(R u91 Z1429 91),Z5906,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,(R Z7242 u94 94),Z2427,Z2427⟩,Z3262⟩,⟨⟨Z830,Z4496,Z830,Z830⟩,⟨Z1641,(R Z6320 u104 104),Z1641,Z1641⟩,⟨(R u116 Z2682 116),(R Z7435 u94 94),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3434⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3715,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1147 u94 94),Z5094,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6911,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u116 Z2892 116),Z7676,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u68 Z602 68),Z4052,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1354 u94 94),Z5601,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u101 Z2304 101),Z7006,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3116 57)⟩,⟨⟨Z734,Z4308,Z734,Z734⟩,⟨Z1509,Z6068,Z1509,Z1509⟩,⟨(R Z2458 u44 44),(R Z7296 u94 94),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3278⟩,⟨⟨Z922,(R Z4560 u100 100),Z922,Z922⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6454,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7459,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1011 u52 52),Z4636,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1819,(R Z6494 u94 94),Z1819,Z1819⟩,⟨Z2797,(R Z7512 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),Z3780,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u8 Z1207 8),Z5144,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2143 u44 44),Z6937,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2943 121),(R (R Z7710 u94 94) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4140,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1383 91),Z5736,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2356,Z7179,Z2356,Z2356⟩,Z3176⟩,⟨⟨(R u8 Z782 8),(R Z4384 u100 100),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u27 Z1565 27),(R Z6190 u94 94),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2562 u52 52),(R Z7347 u94 94),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1072 85),Z4692,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6558,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2830,(R Z7545 u104 104),Z2830,Z2830⟩⟩,⟨⟨Z506,Z3828,Z506,Z506⟩,⟨Z1232,Z5309,Z1232,Z1232⟩,⟨(R u108 Z2197 108),Z6958,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2975 121),(R Z7771 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z684,Z4188,Z684,Z684⟩,⟨(R u27 Z1401 27),Z5813,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R Z7227 u94 94),Z2389,Z2389⟩,Z3211⟩,⟨⟨Z810,Z4452,Z810,Z810⟩,⟨Z1620,Z6294,Z1620,Z1620⟩,⟨(R Z2618 u52 52),Z7409,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3376⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u72 72) u100 100),Z3666,(R (R (R u68 (R Z192 u67 67) 68) u72 72) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u100 100)⟩,⟨Z1114,Z4988,Z1114,Z1114⟩,⟨(R u101 Z1941 101),(R Z6624 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2868,Z7654,Z2868,Z2868⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5469 u100 100),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z6990 u94 94),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z708,Z4260,Z708,Z708⟩,⟨(R Z1473 u21 21),Z6040,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2434,Z7251,Z2434,Z2434⟩,Z3266⟩,⟨⟨Z883,Z4512,Z883,Z883⟩,⟨(R Z1653 u94 94),Z6340,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2691 116),(R Z7441 u94 94),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3441⟩⟩,⟨⟨⟨(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72),Z3722,(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1173 u7 7),(R Z5105 u100 100),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u8 Z2029 8),Z6916,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2909 u104 104),Z7681,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z608 68),Z4072,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1358 u94 94),(R Z5610 u100 100),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u101 Z2313 101),(R Z7011 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z752 71),Z4324,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1513,(R Z6072 u104 104),Z1513,Z1513⟩,⟨Z2465,Z7301,Z2465,Z2465⟩,Z3282⟩,⟨⟨Z931,(R Z4573 u100 100),Z931,Z931⟩,⟨Z1734,Z6460,Z1734,Z1734⟩,⟨Z2753,(R Z7466 u104 104),Z2753,Z2753⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4652,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u37 Z1885 37),(R (R Z6502 u94 94) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2803,(R Z7519 u94 94),Z2803,Z2803⟩⟩,⟨⟨Z472,Z3786,Z472,Z472⟩,⟨Z1212,(R Z5156 u100 100),Z1212,Z1212⟩,⟨(R u108 Z2154 108),Z6943,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2947 57),Z7735,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z672,Z4156,Z672,Z672⟩,⟨(R u91 Z1388 91),Z5747,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,Z7190,Z2371,Z2371⟩,Z3187⟩,⟨⟨Z787,Z4400,Z787,Z787⟩,⟨(R u27 Z1572 27),(R Z6204 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2568 116),(R Z7362 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3314⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3619,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4708,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1909 37),Z6596,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2839,(R Z7637 u94 94),Z2839,Z2839⟩⟩,⟨⟨Z510,Z3835,Z510,Z510⟩,⟨Z1240,(R Z5433 u100 100),Z1240,Z1240⟩,⟨(R u108 Z2205 108),(R Z6974 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2979 121),(R Z7803 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z688,Z4204,Z688,Z688⟩,⟨(R u91 Z1421 91),Z5847,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z7232,Z2401,Z2401⟩,Z3236⟩,⟨⟨Z819,Z4464,Z819,Z819⟩,⟨Z1626,Z6304,Z1626,Z1626⟩,⟨(R u116 Z2627 116),Z7425,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3394⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3690,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 Z1125 85),Z5053,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1961 37),Z6901,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2875,Z7659,Z2875,Z2875⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3881,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5504,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6995,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z718 u94 94),(R Z4276 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1501,Z6048,Z1501,Z1501⟩,⟨Z2439,(R Z7266 u104 104),Z2439,Z2439⟩,Z3270⟩,⟨⟨Z898,Z4528,Z898,Z898⟩,⟨Z1657,Z6356,Z1657,Z1657⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z7445 u104 104),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3447⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3746,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u71 Z1180 71),Z5118,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u57 Z2067 57),(R Z6921 u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2926 57),(R Z7688 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,⟨(R u27 Z1365 27),Z5648,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2322 101),Z7022,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z758 71),Z4340,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1518,Z6080,Z1518,Z1518⟩,⟨(R u108 Z2474 108),Z7308,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3291⟩,⟨⟨Z935,(R Z4585 u100 100),Z935,Z935⟩,⟨(R Z1760 u100 100),Z6469,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2768,Z7478,Z2768,Z2768⟩,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z964 91),Z4604,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1786,Z6476,Z1786,Z1786⟩,⟨Z2778,Z7503,Z2778,Z2778⟩⟩,⟨⟨Z406,Z3754,Z406,Z406⟩,⟨(R u85 (R u71 Z1188 71) 85),Z5126,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨Z2126,Z6927,Z2126,Z2126⟩,⟨(R u121 Z2934 121),(R Z7695 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z644,Z4116,Z644,Z644⟩,⟨(R u27 Z1372 27),Z5702,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2345,Z7029,Z2345,Z2345⟩,Z3166⟩,⟨⟨(R u71 Z765 71),Z4360,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1526,Z6094,Z1526,Z1526⟩,⟨(R u121 Z2516 121),Z7337,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3299⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3593,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u116 Z1028 116),Z4668,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1892 101),(R Z6532 u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2811,Z7528,Z2811,Z2811⟩⟩,⟨⟨Z482,Z3813,Z482,Z482⟩,⟨Z1219,Z5209,Z1219,Z1219⟩,⟨Z2161,Z6949,Z2161,Z2161⟩,⟨(R u57 Z2952 57),(R Z7745 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z677,Z4172,Z677,Z677⟩,⟨Z1394,Z5752,Z1394,Z1394⟩,⟨Z2379,Z7196,Z2379,Z2379⟩,Z3201⟩,⟨⟨(R u8 Z795 8),Z4424,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1590 91),Z6236,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2580 116),Z7399,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,Z4728,Z1107,Z1107⟩,⟨(R u37 Z1914 37),(R Z6610 u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2856,(R Z7644 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u27 Z531 27),Z3859,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1251 u72 72),Z5443,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2255 108),Z6981,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7810 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z695,Z4232,Z695,Z695⟩,⟨(R u91 Z1426 91),Z5870,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,(R Z7238 u94 94),Z2411,Z2411⟩,Z3258⟩,⟨⟨(R Z827 u72 72),Z4484,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1631,Z6316,Z1631,Z1631⟩,⟨(R u116 Z2677 116),Z7432,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3420⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3708,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1134,Z5090,Z1134,Z1134⟩,⟨(R u101 Z1996 101),Z6907,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2885 u52 52),(R Z7666 u104 104),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u68 Z596 68),Z3886,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1330,Z5591,Z1330,Z1330⟩,⟨(R u37 Z2287 37),(R Z7001 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3105⟩,⟨⟨(R Z723 u94 94),Z4296,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1506,Z6062,Z1506,Z1506⟩,⟨Z2450,Z7285,Z2450,Z2450⟩,Z3275⟩,⟨⟨Z908,Z4548,Z908,Z908⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6449 u94 94),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2729 101),Z7452,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z985 u67 67),Z4620,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R (R Z1814 u67 67) u100 100),Z6488,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2790,Z7509,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z437 65),Z3763,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u71 Z1194 71),Z5139,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2139 u44 44),Z6934,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2939 121),(R (R Z7706 u94 94) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z660,Z4129,Z660,Z660⟩,⟨(R u91 Z1380 91),Z5724,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2353,Z7036,Z2353,Z2353⟩,Z3173⟩,⟨⟨Z777,Z4372,Z777,Z777⟩,⟨(R u27 Z1559 27),Z6170,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2551,Z7342,Z2551,Z2551⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z4680,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u101 Z1898 101),(R Z6540 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,(R Z7541 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z498,Z3822,Z498,Z498⟩,⟨Z1228,(R Z5273 u100 100),Z1228,Z1228⟩,⟨(R Z2193 u44 44),Z6954,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2956 57),Z7761,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z681,Z4181,Z681,Z681⟩,⟨(R u27 Z1398 27),(R Z5778 u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2383,Z7203,Z2383,Z2383⟩,(R Z3208 u94 94)⟩,⟨⟨Z804,Z4440,Z804,Z804⟩,⟨(R u91 Z1597 91),(R Z6261 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,(R Z7403 u104 104),Z2592,Z2592⟩,Z3372⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u72 72) u100 100),Z3661,(R (R (R u68 (R Z189 u67 67) 68) u72 72) u100 100),(R (R (R u68 (R Z189 u67 67) 68) u72 72) u100 100)⟩,⟨Z1111,Z4953,Z1111,Z1111⟩,⟨(R u101 Z1938 101),(R Z6619 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2862,Z7650,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z554 91),Z3863,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5463,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),(R Z6986 u94 94),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7817 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z702,Z4248,Z702,Z702⟩,⟨Z1447,Z6034,Z1447,Z1447⟩,⟨Z2429,(R Z7245 u94 94),Z2429,Z2429⟩,Z3263⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4500,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1642,Z6328,Z1642,Z1642⟩,⟨(R u116 Z2684 116),(R (R Z7436 u94 94) u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3436⟩⟩,⟨⟨⟨(R u71 Z346 71),Z3716,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1148,Z5100,Z1148,Z1148⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6912,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R u116 Z2896 116),Z7677,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u108 Z604 108),Z4060,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1355 u94 94),Z5602,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u101 Z2307 101),Z7007,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z747,Z4312,Z747,Z747⟩,⟨Z1510,(R Z6069 u104 104),Z1510,Z1510⟩,⟨(R Z2460 u44 44),Z7297,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3279⟩,⟨⟨Z924,(R Z4564 u100 100),Z924,Z924⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6456,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7462 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1012 u4 4) u52 52),Z4640,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u37 Z1876 37),(R Z6495 u94 94),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2800,(R Z7513 u94 94),Z2800,Z2800⟩⟩,⟨⟨Z455,Z3782,Z455,Z455⟩,⟨(R u8 Z1209 8),Z5146,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2144 108),(R Z6938 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2944 121),(R (R Z7711 u94 94) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4144,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1384 91),Z5737,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2361,(R Z7180 u104 104),Z2361,Z2361⟩,Z3178⟩,⟨⟨Z784,Z4388,Z784,Z784⟩,⟨(R u27 Z1566 27),Z6194,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2563 u52 52),(R Z7354 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3311⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3614,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u85 Z1073 85),Z4696,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1906 37),Z6560,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2831,(R Z7633 u94 94),Z2831,Z2831⟩⟩,⟨⟨Z507,Z3829,Z507,Z507⟩,⟨Z1234,Z5320,Z1234,Z1234⟩,⟨(R u108 Z2198 108),(R Z6971 u94 94),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2976 121),(R Z7773 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z685,Z4192,Z685,Z685⟩,⟨(R u27 Z1402 27),Z5819,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,Z7228,Z2392,Z2392⟩,Z3219⟩,⟨⟨Z813,Z4456,Z813,Z813⟩,⟨Z1621,Z6296,Z1621,Z1621⟩,⟨(R Z2619 u52 52),Z7410,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3378⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3668,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1115,Z5011,Z1115,Z1115⟩,⟨Z1958,(R Z6625 u104 104),Z1958,Z1958⟩,⟨Z2869,Z7655,Z2869,Z2869⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3874,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5470 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z6991 u94 94),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3052⟩,⟨⟨Z710,Z4264,Z710,Z710⟩,⟨(R u85 Z1487 85),Z6042,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2435,Z7252,Z2435,Z2435⟩,Z3267⟩,⟨⟨Z885,(R Z4516 u100 100),Z885,Z885⟩,⟨(R Z1654 u94 94),Z6344,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7442 u94 94),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3443⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),Z3742,(R (R u71 (R Z350 u69 69) 71) u72 72),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨(R u85 Z1175 85),Z5115,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u8 Z2030 8),Z6917,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u57 Z2915 57),Z7685,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4080,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u27 Z1362 27),(R Z5613 u100 100),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2316 101),(R Z7013 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z754,Z4328,Z754,Z754⟩,⟨Z1514,Z6077,Z1514,Z1514⟩,⟨(R u108 Z2467 108),Z7302,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3283⟩,⟨⟨Z932,(R Z4576 u100 100),Z932,Z932⟩,⟨Z1735,(R Z6461 u104 104),Z1735,Z1735⟩,⟨Z2758,(R Z7467 u104 104),Z2758,Z2758⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1018 68),Z4656,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1888 37),(R (R Z6503 u94 94) u104 104),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2804,(R Z7520 u94 94),Z2804,Z2804⟩⟩,⟨⟨Z475,Z3789,Z475,Z475⟩,⟨(R u8 Z1215 8),Z5162,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2155 108),Z6944,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2948 57),Z7738,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z673,Z4160,Z673,Z673⟩,⟨(R u91 Z1389 91),Z5748,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,(R Z7191 u94 94),Z2374,Z2374⟩,Z3192⟩,⟨⟨Z789,Z4408,Z789,Z789⟩,⟨(R u91 Z1580 91),Z6210,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2570 116),(R Z7371 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4712,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1910 37),(R Z6605 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2841,(R Z7638 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z511,Z3837,Z511,Z511⟩,⟨Z1242,Z5436,Z1242,Z1242⟩,⟨Z2222,Z6976,Z2222,Z2222⟩,⟨(R u121 Z2980 121),(R Z7805 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z689,Z4208,Z689,Z689⟩,⟨(R u91 Z1422 91),Z5848,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,Z7233,Z2403,Z2403⟩,Z3240⟩,⟨⟨Z822,Z4468,Z822,Z822⟩,⟨Z1627,(R Z6308 u94 94),Z1627,Z1627⟩,⟨(R u116 Z2630 116),(R Z7426 u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3412⟩⟩,⟨⟨⟨Z272,Z3691,Z272,Z272⟩,⟨(R u85 Z1127 85),Z5058,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1969 37),Z6902,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2879,(R Z7661 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3882,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1307,Z5505,Z1307,Z1307⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6996,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z719,Z4280,Z719,Z719⟩,⟨Z1502,Z6054,Z1502,Z1502⟩,⟨Z2443,(R Z7267 u104 104),Z2443,Z2443⟩,Z3271⟩,⟨⟨Z901,Z4532,Z901,Z901⟩,⟨(R Z1658 u94 94),(R Z6358 u94 94),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z7447,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3449⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3747,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1181,Z5120,Z1181,Z1181⟩,⟨Z2086,Z6922,Z2086,Z2086⟩,⟨(R u57 Z2929 57),(R (R Z7689 u94 94) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,⟨(R u27 Z1367 27),Z5649,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2329,Z7024,Z2329,Z2329⟩,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z759 71),Z4344,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1519,Z6082,Z1519,Z1519⟩,⟨Z2477,(R Z7312 u104 104),Z2477,Z2477⟩,Z3292⟩,⟨⟨Z936,(R Z4588 u100 100),Z936,Z936⟩,⟨(R Z1761 u100 100),Z6470,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2771,Z7481,Z2771,Z2771⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3551,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z967 91),Z4608,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1788,Z6482,Z1788,Z1788⟩,⟨Z2779,(R Z7504 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z411 1),Z3756,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1189 85),Z5127,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2135,Z6929,Z2135,Z2135⟩,⟨(R u121 Z2935 121),(R Z7696 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z647,Z4120,Z647,Z647⟩,⟨(R u27 Z1377 27),(R Z5710 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,Z7030,Z2348,Z2348⟩,Z3168⟩,⟨⟨(R u71 Z768 71),Z4363,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1553,Z6096,Z1553,Z1553⟩,⟨Z2537,Z7338,Z2537,Z2537⟩,Z3300⟩⟩,⟨⟨⟨Z35,Z3595,Z35,Z35⟩,⟨(R u68 Z1029 68),Z4669,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1894 101),Z6534,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2813,Z7529,Z2813,Z2813⟩⟩,⟨⟨Z484,Z3814,Z484,Z484⟩,⟨(R u8 Z1220 8),(R Z5212 u100 100),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2168,Z6950,Z2168,Z2168⟩,⟨(R u57 Z2953 57),(R Z7746 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z678,Z4173,Z678,Z678⟩,⟨(R u27 Z1395 27),(R Z5755 u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,Z7197,Z2380,Z2380⟩,Z3205⟩,⟨⟨Z796,Z4428,Z796,Z796⟩,⟨(R u91 Z1591 91),Z6245,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2582 116),(R Z7400 u94 94),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z4732,Z1108,Z1108⟩,⟨(R u37 Z1915 37),(R Z6612 u104 104),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2858,Z7646,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z544 91),Z3860,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1252 u72 72),Z5452,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2256 108),(R Z6982 u94 94),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7811 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z698,Z4236,Z698,Z698⟩,⟨(R u91 Z1427 91),Z5871,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,(R Z7239 u94 94),Z2414,Z2414⟩,Z3259⟩,⟨⟨(R Z828 u72 72),Z4488,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1632,(R Z6317 u104 104),Z1632,Z1632⟩,⟨(R u116 Z2678 116),Z7433,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3432⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3712,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1137,Z5091,Z1137,Z1137⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6908,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u116 Z2886 116),Z7673,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u108 Z598 108),Z3888,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1331,(R Z5598 u100 100),Z1331,Z1331⟩,⟨(R u37 Z2290 37),Z7003,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z724,Z4300,Z724,Z724⟩,⟨Z1507,Z6064,Z1507,Z1507⟩,⟨Z2451,Z7293,Z2451,Z2451⟩,Z3276⟩,⟨⟨Z909,Z4552,Z909,Z909⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6450 u94 94),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2732 101),(R Z7453 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,Z4624,Z989,Z989⟩,⟨(R (R Z1815 u67 67) u100 100),Z6490,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2792,Z7510,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z441 65),Z3775,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1201,Z5141,Z1201,Z1201⟩,⟨(R Z2140 u44 44),(R Z6935 u94 94),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2940 121),(R (R Z7707 u94 94) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4132,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1381 91),Z5734,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2354,(R Z7177 u94 94),Z2354,Z2354⟩,Z3174⟩,⟨⟨Z778,Z4376,Z778,Z778⟩,⟨(R u27 Z1560 27),Z6185,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2560,(R Z7343 u94 94),Z2560,Z2560⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3603,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u68 Z1035 68) 116),Z4684,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u101 Z1899 101),Z6550,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2827,(R Z7543 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,⟨Z1229,Z5294,Z1229,Z1229⟩,⟨(R Z2194 u44 44),Z6956,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2973 121),Z7766,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z682,Z4183,Z682,Z682⟩,⟨(R u27 Z1399 27),(R Z5785 u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2385,Z7205,Z2385,Z2385⟩,(R Z3209 u94 94)⟩,⟨⟨Z806,Z4444,Z806,Z806⟩,⟨(R u91 Z1598 91),(R Z6262 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z7406,Z2594,Z2594⟩,Z3373⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u72 72) u100 100),Z3663,(R (R (R u68 (R Z190 u67 67) 68) u72 72) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u72 72) u100 100)⟩,⟨Z1112,(R Z4956 u100 100),Z1112,Z1112⟩,⟨(R u101 Z1939 101),(R Z6620 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2863,Z7651,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z557 91),Z3864,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5466 u100 100),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2265 108),(R Z6987 u94 94),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7836,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z704,Z4252,Z704,Z704⟩,⟨(R Z1469 u21 21),Z6036,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2430,Z7248,Z2430,Z2430⟩,Z3264⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4504,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1651,Z6332,Z1651,Z1651⟩,⟨(R u116 Z2686 116),(R Z7438 u94 94),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3437⟩⟩,⟨⟨⟨(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72),Z3719,(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72)⟩,⟨Z1155,Z5101,Z1155,Z1155⟩,⟨(R u8 Z2021 8),Z6914,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨(R u116 Z2898 116),Z7679,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u68 Z605 68),Z4064,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1356 u94 94),Z5604,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u101 Z2310 101),Z7008,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z749 u7 7),Z4319,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1511,(R Z6070 u104 104),Z1511,Z1511⟩,⟨(R Z2461 u44 44),Z7298,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3280⟩,⟨⟨Z927,(R Z4568 u100 100),Z927,Z927⟩,⟨Z1712,Z6457,Z1712,Z1712⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7463 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4644,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u37 Z1879 37),(R Z6496 u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2801,(R (R Z7514 u94 94) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,⟨Z1210,Z5147,Z1210,Z1210⟩,⟨(R u108 Z2145 108),Z6940,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2945 121),(R Z7724 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4148,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1385 91),Z5739,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,Z7182,Z2367,Z2367⟩,Z3181⟩,⟨⟨(R u8 Z785 8),Z4392,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1570 27),(R Z6201 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2565 u52 52),Z7356,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3312⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3615,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u85 Z1079 85),Z4700,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1907 37),Z6564,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2832,(R Z7634 u94 94),Z2832,Z2832⟩⟩,⟨⟨Z508,Z3830,Z508,Z508⟩,⟨Z1236,Z5431,Z1236,Z1236⟩,⟨(R u108 Z2201 108),Z6972,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2977 121),(R Z7774 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z686,Z4196,Z686,Z686⟩,⟨(R u27 Z1403 27),Z5829,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2394,Z7229,Z2394,Z2394⟩,Z3233⟩,⟨⟨Z815,Z4460,Z815,Z815⟩,⟨Z1622,Z6301,Z1622,Z1622⟩,⟨(R u116 Z2621 116),(R Z7423 u94 94),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3670,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1122 85),(R Z5020 u100 100),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1959 37),(R Z6626 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2873,Z7657,Z2873,Z2873⟩⟩,⟨⟨(R Z588 u44 44),Z3875,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5488,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2272 108),Z6992,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z712,Z4268,Z712,Z712⟩,⟨(R u85 Z1493 85),Z6044,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2437,Z7255,Z2437,Z2437⟩,Z3268⟩,⟨⟨Z894,Z4520,Z894,Z894⟩,⟨(R Z1655 u94 94),Z6353,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7443 u94 94),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),Z3743,(R u71 (R (R Z352 u67 67) u69 69) 71),(R u71 (R (R Z352 u67 67) u69 69) 71)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z5116,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u8 Z2031 8),Z6918,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R u57 Z2917 57),Z7686,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4084 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1363 27),Z5634,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2317 101),(R Z7014 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z755 71),(R Z4332 u100 100),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1516,Z6078,Z1516,Z1516⟩,⟨(R u108 Z2468 108),Z7304,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3284⟩,⟨⟨Z933,(R Z4580 u100 100),Z933,Z933⟩,⟨Z1737,(R Z6462 u104 104),Z1737,Z1737⟩,⟨Z2764,Z7474,Z2764,Z2764⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1022 116),Z4657,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1889 101),(R (R Z6504 u94 94) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2805,(R Z7523 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z478,Z3792,Z478,Z478⟩,⟨Z1216,Z5163,Z1216,Z1216⟩,⟨(R u108 Z2156 108),Z6945,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2949 57),Z7739,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z674,Z4164,Z674,Z674⟩,⟨(R u91 Z1390 91),Z5749,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2376,Z7192,Z2376,Z2376⟩,Z3195⟩,⟨⟨(R u8 Z791 8),Z4412,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1584 91),Z6216,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2574,(R Z7372 u104 104),Z2574,Z2574⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4716,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1911 37),(R Z6606 u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2850,(R Z7640 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z512,Z3841,Z512,Z512⟩,⟨Z1245,Z5440,Z1245,Z1245⟩,⟨(R u108 Z2250 108),Z6977,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2981 121),(R Z7806 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z690,Z4212,Z690,Z690⟩,⟨(R u91 Z1423 91),Z5849,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z7235,Z2404,Z2404⟩,Z3241⟩,⟨⟨(R Z824 u72 72),Z4472,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1628,Z6310,Z1628,Z1628⟩,⟨Z2646,Z7428,Z2646,Z2646⟩,Z3415⟩⟩,⟨⟨⟨Z290,Z3694,Z290,Z290⟩,⟨(R u85 Z1128 85),Z5060,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1970 37),Z6903,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2880 u52 52),(R Z7662 u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z592,Z3883,Z592,Z592⟩,⟨Z1321,(R Z5511 u100 100),Z1321,Z1321⟩,⟨Z2276,Z6998,Z2276,Z2276⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R Z720 u94 94),Z4284,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1503,Z6056,Z1503,Z1503⟩,⟨Z2444,(R Z7269 u104 104),Z2444,Z2444⟩,Z3272⟩,⟨⟨Z904,Z4536,Z904,Z904⟩,⟨Z1659,Z6362,Z1659,Z1659⟩,⟨Z2700,Z7448,Z2700,Z2700⟩,Z3456⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3749,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u71 Z1182 71),Z5121,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u121 Z2093 121),Z6923,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),(R Z7691 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z640,Z4104,Z640,Z640⟩,⟨(R u27 Z1368 27),Z5656,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2339,Z7025,Z2339,Z2339⟩,Z3155⟩,⟨⟨Z760,Z4348,Z760,Z760⟩,⟨Z1521,Z6084,Z1521,Z1521⟩,⟨(R u108 Z2480 108),Z7333,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3293⟩,⟨⟨(R u27 Z941 27),Z4592,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1762 u100 100),Z6472,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2775,Z7482,Z2775,Z2775⟩,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z971 91),Z4612,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1791,Z6484,Z1791,Z1791⟩,⟨Z2781,Z7506,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z415 1),Z3760,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z5136,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨Z2137,Z6930,Z2137,Z2137⟩,⟨(R u121 Z2936 121),(R (R Z7697 u94 94) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z650,Z4124,Z650,Z650⟩,⟨(R u91 Z1378 91),(R Z5716 u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2350,Z7034,Z2350,Z2350⟩,Z3169⟩,⟨⟨(R u71 Z770 71),Z4364,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1554 27),Z6098,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,Z7340,Z2541,Z2541⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z4672,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u101 Z1895 101),Z6536,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2815,(R Z7531 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z485,Z3816,Z485,Z485⟩,⟨(R u8 Z1221 8),Z5215,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2170,(R Z6951 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2954 57),(R Z7747 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z679,Z4176,Z679,Z679⟩,⟨(R u27 Z1396 27),(R Z5764 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2381,Z7199,Z2381,Z2381⟩,(R Z3206 u94 94)⟩,⟨⟨(R u8 Z797 8),(R Z4432 u100 100),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1592 91),Z6246,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2583 116),Z7401,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z113 u4 4) u7 7),Z3641,(R (R Z113 u4 4) u7 7),(R (R Z113 u4 4) u7 7)⟩,⟨Z1109,Z4924,Z1109,Z1109⟩,⟨(R u101 Z1936 101),(R Z6617 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2859,Z7647,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z548 91),Z3861,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1253 u72 72),Z5460,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2259 108),(R Z6983 u94 94),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7815 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z699,Z4240,Z699,Z699⟩,⟨(R u91 Z1428 91),Z5872,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R (R Z7240 u94 94) u104 104),Z2418,Z2418⟩,Z3260⟩,⟨⟨(R Z829 u72 72),Z4492,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1640,(R Z6318 u104 104),Z1640,Z1640⟩,⟨(R u116 Z2680 116),(R Z7434 u94 94),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3713,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1140,Z5093,Z1140,Z1140⟩,⟨(R u101 Z1998 101),(R Z6909 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u116 Z2890 116),Z7675,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3891,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1347,Z5599,Z1347,Z1347⟩,⟨(R u37 Z2291 37),Z7004,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z728,Z4304,Z728,Z728⟩,⟨Z1508,Z6066,Z1508,Z1508⟩,⟨Z2455,Z7295,Z2455,Z2455⟩,Z3277⟩,⟨⟨Z920,(R Z4556 u100 100),Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6452 u94 94),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2734 101),Z7458,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1010 u4 4),Z4628,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R Z1817 u67 67),Z6492,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2794,Z7511,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z443 65),Z3776,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1206,Z5142,Z1206,Z1206⟩,⟨(R Z2141 u44 44),Z6936,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2941 121),(R (R Z7709 u94 94) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4136,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1382 91),Z5735,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2355,Z7178,Z2355,Z2355⟩,Z3175⟩,⟨⟨Z780,Z4380,Z780,Z780⟩,⟨(R u27 Z1564 27),Z6186,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2561,(R (R Z7345 u94 94) u104 104),Z2561,Z2561⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3604,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1070 85),Z4688,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1901 101),Z6552,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2829,(R Z7544 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z504,Z3824,Z504,Z504⟩,⟨Z1231,Z5296,Z1231,Z1231⟩,⟨(R Z2195 u44 44),Z6957,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2974 121),(R Z7770 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z683,Z4184,Z683,Z683⟩,⟨(R u27 Z1400 27),(R Z5787 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R Z7207 u104 104),Z2388,Z2388⟩,(R Z3210 u94 94)⟩,⟨⟨Z809,Z4448,Z809,Z809⟩,⟨Z1606,Z6288,Z1606,Z1606⟩,⟨(R Z2616 u52 52),Z7408,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3375⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u100 100),Z3665,(R (R u68 (R Z191 u67 67) 68) u100 100),(R (R u68 (R Z191 u67 67) 68) u100 100)⟩,⟨Z1113,Z4987,Z1113,Z1113⟩,⟨(R u101 Z1940 101),(R Z6622 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2867,(R Z7652 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z560 u67 67),Z3866,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5467 u100 100),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2268 108),(R Z6989 u94 94),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z706,Z4256,Z706,Z706⟩,⟨Z1470,Z6038,Z1470,Z1470⟩,⟨Z2432,(R Z7249 u104 104),Z2432,Z2432⟩,Z3265⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4508,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1652,Z6338,Z1652,Z1652⟩,⟨(R u116 Z2688 116),(R Z7439 u94 94),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3439⟩⟩,⟨⟨⟨(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72),Z3721,(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72)⟩,⟨(R (R Z1169 u7 7) u21 21),Z5102,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u8 Z2027 8),Z6915,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨(R u116 Z2903 116),Z7680,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4068,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1357,Z5607,Z1357,Z1357⟩,⟨(R u101 Z2311 101),(R Z7010 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z751,Z4320,Z751,Z751⟩,⟨Z1512,(R Z6071 u104 104),Z1512,Z1512⟩,⟨(R u108 Z2462 108),(R Z7299 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3281⟩,⟨⟨Z930,(R Z4572 u100 100),Z930,Z930⟩,⟨Z1726,Z6458,Z1726,Z1726⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7465 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4648,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u37 Z1881 37),(R (R Z6501 u94 94) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2802,(R Z7517 u94 94),Z2802,Z2802⟩⟩,⟨⟨Z471,Z3784,Z471,Z471⟩,⟨(R u8 Z1211 8),(R Z5153 u100 100),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2150,Z6941,Z2150,Z2150⟩,⟨Z2946,(R Z7733 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z671,(R Z4152 u100 100),Z671,Z671⟩,⟨(R u91 Z1387 91),Z5742,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,Z7188,Z2368,Z2368⟩,Z3186⟩,⟨⟨(R u8 Z786 8),Z4396,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1571 27),(R Z6202 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2567 u52 52),Z7360,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3313⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3616,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4704,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1908 37),Z6584,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2837,(R (R Z7635 u94 94) u104 104),Z2837,Z2837⟩⟩,⟨⟨Z509,Z3833,Z509,Z509⟩,⟨Z1238,Z5432,Z1238,Z1238⟩,⟨(R u108 Z2203 108),Z6973,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),Z7789,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z687,Z4200,Z687,Z687⟩,⟨(R u27 Z1404 27),Z5843,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,(R Z7230 u104 104),Z2398,Z2398⟩,Z3234⟩,⟨⟨Z816,Z4463,Z816,Z816⟩,⟨Z1624,Z6302,Z1624,Z1624⟩,⟨(R u116 Z2626 116),Z7424,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3393⟩⟩,⟨⟨⟨Z247,Z3689,Z247,Z247⟩,⟨(R u85 Z1124 85),Z5040,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1960 37),(R Z6628 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2874,Z7658,Z2874,Z2874⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3880,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5490,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6993 u104 104),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z715,Z4272,Z715,Z715⟩,⟨(R Z1496 u94 94),Z6046,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2438,Z7263,Z2438,Z2438⟩,Z3269⟩,⟨⟨Z896,Z4524,Z896,Z896⟩,⟨(R Z1656 u94 94),Z6354,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z7444,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3446⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3745,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u85 Z1178 85),(R Z5117 u100 100),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2032,Z6920,Z2032,Z2032⟩,⟨(R u57 Z2923 57),Z7687,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4088,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1364 27),Z5647,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2320 101),(R Z7015 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z757,Z4336,Z757,Z757⟩,⟨Z1517,Z6079,Z1517,Z1517⟩,⟨(R u108 Z2473 108),Z7305,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3288⟩,⟨⟨Z934,(R Z4584 u100 100),Z934,Z934⟩,⟨(R Z1759 u100 100),(R Z6464 u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2766,Z7477,Z2766,Z2766⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z4660,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u101 Z1890 101),(R Z6528 u94 94),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,Z7525,Z2806,Z2806⟩⟩,⟨⟨Z480,Z3810,Z480,Z480⟩,⟨(R u8 Z1217 8),Z5188,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2157 108),Z6947,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2950 57),(R Z7742 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z675,Z4165,Z675,Z675⟩,⟨(R u91 Z1392 91),Z5750,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2377,Z7193,Z2377,Z2377⟩,Z3196⟩,⟨⟨(R u8 Z792 8),Z4416,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1585 91),Z6226,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2578 116),(R Z7374 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z4720,Z1095,Z1095⟩,⟨(R u37 Z1912 37),(R Z6608 u104 104),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2853,(R Z7642 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u27 Z518 27),Z3854,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1248 u72 72),Z5441,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2252 108),Z6979,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2982 121),(R Z7807 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z691,Z4220,Z691,Z691⟩,⟨(R u91 Z1424 91),Z5851,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,Z7236,Z2406,Z2406⟩,Z3245⟩,⟨⟨(R Z825 u72 72),(R Z4476 u100 100),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1629,Z6312,Z1629,Z1629⟩,⟨(R u116 Z2674 116),Z7429,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3417⟩⟩,⟨⟨⟨Z293,Z3701,Z293,Z293⟩,⟨(R u85 Z1131 85),(R Z5078 u100 100),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1972 37),Z6905,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2881 u52 52),(R Z7664 u104 104),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u68 Z593 68),Z3884,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1324,Z5568,Z1324,Z1324⟩,⟨(R u37 Z2278 37),Z6999,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u116 (R u108 Z3095 108) 116)⟩,⟨⟨(R Z721 u94 94),Z4288,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1504,(R Z6058 u94 94),Z1504,Z1504⟩,⟨Z2445,(R Z7270 u104 104),Z2445,Z2445⟩,Z3273⟩,⟨⟨Z905,Z4540,Z905,Z905⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6370 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2703 37),Z7450,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3460⟩⟩,⟨⟨⟨(R u8 (R (R Z374 u4 4) u7 7) 8),Z3750,(R u8 (R (R Z374 u4 4) u7 7) 8),(R u8 (R (R Z374 u4 4) u7 7) 8)⟩,⟨(R u71 Z1184 71),Z5123,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u121 Z2100 121),(R Z6924 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),(R Z7692 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z642,Z4108,Z642,Z642⟩,⟨(R u27 Z1369 27),Z5659,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2341,Z7026,Z2341,Z2341⟩,Z3158⟩,⟨⟨(R u71 Z761 71),Z4352,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1524,Z6090,Z1524,Z1524⟩,⟨(R Z2485 u104 104),Z7334,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3297⟩,⟨⟨(R u27 Z945 27),Z4596,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1763,Z6473,Z1763,Z1763⟩,⟨Z2776,(R Z7501 u94 94),Z2776,Z2776⟩,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30252 ok30252)
