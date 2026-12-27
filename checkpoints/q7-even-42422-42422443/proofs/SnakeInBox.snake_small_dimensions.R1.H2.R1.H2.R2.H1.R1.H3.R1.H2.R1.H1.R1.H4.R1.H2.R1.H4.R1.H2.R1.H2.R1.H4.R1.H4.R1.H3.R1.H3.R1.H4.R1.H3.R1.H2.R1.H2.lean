import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s29319 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 8191327247407931654200) (lf 90117)) (node (lf 8707709976289488437388) (lf 981901275925528660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 981883680853590068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056363) (lf 1022413883442593828) (lf 2056363) (lf 2056363))) (node (node (lf 1812045835) (lf 3482023) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796951) (lf 15301640238) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530437) (lf 9150512904345811009594) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023651) (lf 972880880249536572) (lf 2023651) (lf 2023651))) (node (node (lf 100065692762246) (lf 927836090298646572) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738222026805) (lf 139651802185806) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029609626) (lf 9371927886321861476428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 7231916388498450808846) (lf 2056315) (lf 2056315))) (node (node (lf 56628540203047) (lf 1144014369836744758) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311491) (lf 9150503889449974857772) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 1022424876948422668) (lf 1859779) (lf 1859779)) (node (lf 3260687) (lf 6936768495413189017636) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3244369) (lf 8191345268403510935620) (lf 1204359)) (node (lf 132503030833321) (lf 1035947770123173978) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858267791) (lf 8412670159695316156468) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177933) (lf 1130507971215212582) (lf 16175177933) (lf 16175177933))) (node (node (lf 11610988683) (lf 3391869) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669463) (lf 136351522422836) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587159) (lf 9372080998813587701818) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566549) (lf 1022431477910601798) (lf 8389566549) (lf 8389566549))) (node (node (lf 14698111115) (lf 8926003246) (lf 14698111115) (lf 14698111115)) (node (lf 139100905971885) (lf 136354072559706) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832853205) (lf 8043744303011894837332) (lf 14832853205) (lf 14832853205)) (node (lf 1139548161054703804) (lf 8191345238716696985614) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825541157) (lf 112159112134720) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 9372026947921477763116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 1130506870092955662) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 8117360117232259432486) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1351813) (lf 3440987) (lf 1351813) (lf 1351813)) (node (lf 12282388643) (lf 1144040758250029158) (lf 12282388643) (lf 12282388643)) (node (lf 16174948559) (lf 9298194940028278063156) (lf 16174948559) (lf 16174948559)) (node (lf 8523735119) (lf 882802292242808880) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 11543830572) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 125356808634426) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 1117009263874179136) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523817079) (lf 7969633027961332547596) (lf 8523817079) (lf 8523817079))) (node (node (lf 1810573) (lf 138547525812270) (lf 1810573) (lf 1810573)) (node (lf 12819316918) (lf 810742494416715820) (lf 12819316918) (lf 12819316918)) (node (lf 69825364451415) (lf 9372081014206750490710) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849793) (lf 7231970434992514236436) (lf 8523849793) (lf 8523849793))) (node (node (lf 3959808043) (lf 136348368306240) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 125351036977198) (lf 14564270277) (lf 14564270277)) (node (lf 16712081609) (lf 1022420479438716948) (lf 16712081609) (lf 16712081609)) (node (lf 3522863) (lf 7969840213335401267248) (lf 3522863) (lf 3522863)))) (node (node (node (lf 204817) (lf 3506533) (lf 204817) (lf 204817)) (node (lf 101716973740197) (lf 11543248940) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 9150566945342316298294) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 1130512370469748792) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182836929063844724740) (lf 16107217008) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 17046683712) (lf 1531963) (lf 1531963)) (node (lf 136903762043093) (lf 1144039658134208576) (lf 136903762043093) (lf 136903762043093)) (node (lf 17114783927) (lf 8191237151226128269324) (lf 17114783927) (lf 17114783927))) (node (node (lf 88255274414891845003001860) (lf 1135006071204577332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97322144410151951708749891) (lf 7822257251347178405932) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1827037) (lf 9372063008604333998182) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 7305757412386998288406) (lf 3547567) (lf 3547567))) (node (node (lf 90673421238059478307651596) (lf 1080976069681348684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504331) (lf 1117012562409111598) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 1022421579084578838) (lf 811083) (lf 811083)) (node (lf 3391803) (lf 7010609525898806263864) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 7969885255928744820796) (lf 548871)) (node (lf 25841409253391) (lf 1080980467862077524) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 1135006070465888308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 1022424878559035428) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403029131) (lf 3473779) (lf 10403029131) (lf 10403029131)) (node (lf 30239992635415) (lf 17046683694) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 9371900854828492554298) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056403) (lf 1022438074309378108) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 1035922481221517356) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860085) (lf 136353669906516) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 9371972922318135263308) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007675) (lf 8117360104038119899150) (lf 1007675) (lf 1007675))) (node (node (lf 100616656707747) (lf 918836587491065914) (lf 100616656707747) (lf 100616656707747)) (node (lf 7822338331541218279556) (lf 7896161321232462676012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604257418382426148) (lf 1022435872064864268) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277077) (lf 7231952429390097743908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3473749) (lf 8117540284307098763344) (lf 1335435)) (node (lf 16107577512) (lf 1144034161180262490) (lf 16107577512) (lf 16107577512)) (node (lf 8191291231262545068174) (lf 9371900851529957670964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676909) (lf 1130517866820010022) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891447050372) (lf 3506557) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642742935) (lf 12214337590) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 1035940071326974016) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 1022438074980466758) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269901) (lf 113258757996590) (lf 1269901) (lf 1269901)) (node (lf 1564735) (lf 136354743648356) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 9298185950421209350228) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 6789149498030877360148) (lf 2089087) (lf 2089087))) (node (node (lf 12416524455) (lf 116557158711360) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 981883680853491758) (lf 1646665) (lf 1646665)) (node (lf 16175128805) (lf 1130512367651176462) (lf 16175128805) (lf 16175128805)) (node (lf 3326245) (lf 7305766428382346068006) (lf 3326245) (lf 3326245)))) (node (node (node (lf 319495) (lf 3178845) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 1144046255808168048) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118984) (lf 9372062981116543303732) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114734831) (lf 1022435874480783408) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (node (lf 94298575369917379513745432) (lf 138550948364346) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8191327264458147414166) (lf 1080981565829988416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 6493992581253686394892) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832607373) (lf 98960341893127) (lf 14832607373) (lf 14832607373)) (node (lf 17047216310) (lf 1135001672419229740) (lf 17047216310) (lf 17047216310)) (node (lf 1576329145188302926) (lf 9298239996915272777818) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 8389599345) (lf 8117423157731438084116) (lf 8389599345) (lf 8389599345))) (node (node (lf 11611234443) (lf 139646903238720) (lf 11611234443) (lf 11611234443)) (node (lf 1777865) (lf 954875276826345518) (lf 1777865) (lf 1777865)) (node (lf 1080990369708572840) (lf 1022425976996937748) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3473717) (lf 7305793455477668479024) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598041) (lf 3424615) (lf 598041) (lf 598041)) (node (lf 101716973625493) (lf 125355869110316) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 9372062982216054931510) (lf 48933972369429) (lf 48933972369429)) (node (lf 974947) (lf 1022439173552586808) (lf 974947) (lf 974947))) (node (node (lf 12147925139) (lf 16912523388) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550665770) (lf 119860458373196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885001) (lf 1135039055815114816) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 8191345237617185357836) (lf 2039929) (lf 2039929))) (node (node (lf 99517413531813) (lf 100064618348598) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 9150422824656682041388) (lf 13624729795) (lf 13624729795)) (node (lf 14832836817) (lf 138001326563388) (lf 14832836817) (lf 14832836817)) (node (lf 3227913) (lf 7674728322658879438870) (lf 3227913) (lf 3227913))) (node (node (lf 95119232770189) (lf 1144026464464650316) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688525) (lf 1144046255204073518) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 1022431474689376278) (lf 1958125) (lf 1958125)) (node (lf 3350935) (lf 7305766438277950718008) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3375437) (lf 8191327249606954909756) (lf 548883)) (node (lf 35737416622125) (lf 1144030862511161428) (lf 35737416622125) (lf 35737416622125)) (node (lf 61029271347279) (lf 8412634130898297126964) (lf 61029271347279) (lf 61029271347279)) (node (lf 8389501029) (lf 1022438072698765348) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 105015777091763) (lf 112162266251316) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406084) (lf 8855419042361449857082) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1728691) (lf 1022431477373730878) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 1135001673023848492) (lf 5973155865) (lf 5973155865)) (node (lf 68723839311917) (lf 125358687682646) (lf 68723839311917) (lf 68723839311917)) (node (lf 1567303803656110156) (lf 9372081008709192351820) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 2056379) (lf 7674674275065304383502) (lf 2056379) (lf 2056379))) (node (node (lf 8486322021408760414342) (lf 1080966174076698682) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172896167501956) (lf 9371900847131911159852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369543845) (lf 1022399588314824718) (lf 15369543845) (lf 15369543845)) (node (lf 3211543) (lf 8117414159328276348964) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3178841) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 1117018060839911524) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 8855419039062914973748) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999))) (node (node (lf 113259295359110) (lf 3441023) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 1144026463994478656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114357) (lf 1022438075651555408) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684845205) (lf 125353251864622) (lf 12684845205) (lf 12684845205)) (node (lf 35738356211759) (lf 136354877866086) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810637) (lf 9372062998708729348180) (lf 1810637) (lf 1810637)) (node (lf 140204310257855) (lf 6936768486617095995412) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1384613) (lf 119855827861568) (lf 1384613) (lf 1384613)) (node (lf 5436416069) (lf 837769590141796398) (lf 5436416069) (lf 5436416069)) (node (lf 16175128777) (lf 1130524462279262222) (lf 16175128777) (lf 16175128777)) (node (lf 3326247) (lf 6936804530807277813808) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (node (lf 33538930286629) (lf 1144050653250650119) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 954863182198341686) (lf 6107619411) (lf 6107619411)) (node (lf 17114718415) (lf 1022439173015715888) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 13691314252) (lf 10403111059) (lf 10403111059)) (node (lf 136901614297269) (lf 14227767360) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798001593970114710) (lf 1026940568519524416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 7305703363693911605260) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476967587) (lf 954862085975212084) (lf 11476967587) (lf 11476967587)) (node (lf 4362592313) (lf 7527082324569524437036) (lf 4362592313) (lf 4362592313)) (node (lf 17114587355) (lf 9372081016405773746266) (lf 17114587355) (lf 17114587355)) (node (lf 1729451534465302640) (lf 7674539171474529533974) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 1417261) (lf 927853682484691020) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 1144026463994478638) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 1022439171136667668) (lf 893027) (lf 893027)) (node (lf 3473719) (lf 7674737344151785357360) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384583) (lf 3391851) (lf 1384583) (lf 1384583)) (node (lf 134702322458773) (lf 139649520484396) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 1116994970222854202) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 882808887701962812) (lf 811059) (lf 811059))) (node (node (lf 954862087049461892) (lf 94566925844524) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 138552156323916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909905995) (lf 1144052852273938496) (lf 52232909905995) (lf 52232909905995)) (node (lf 16712130777) (lf 7969660050658608447502) (lf 16712130777) (lf 16712130777))) (node (node (lf 8412490009117514285188) (lf 963870384875814966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1035922479140831276) (lf 1613893) (lf 1613893)) (node (lf 122060556402896) (lf 1022399588180606988) (lf 122060556402896) (lf 122060556402896)) (node (lf 3178765) (lf 8191345243114743496726) (lf 3178765) (lf 3178765))) (node (node (lf 103915728511117) (lf 981897977524863054) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140365) (lf 8043600170231632674868) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 1022439171270885398) (lf 1941675) (lf 1941675)) (node (lf 3522881) (lf 7969876246530466807864) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 8117459212916736180292) (lf 1204357)) (node (lf 62126769446959) (lf 1135024762768031830) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644899552838074382) (lf 8043708256622689763380) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389500973) (lf 846767996055027750) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887652990688889487364) (lf 3473785) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091735) (lf 119858847760436) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 9298239979323086733370) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131109) (lf 1022431477776384068) (lf 8121131109) (lf 8121131109))) (node (node (lf 1270064574753816586) (lf 98964972404782) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 139100906021045) (lf 139652339056726) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853197) (lf 9150611994532729618510) (lf 14832853197) (lf 14832853197)) (node (lf 8389500989) (lf 7969876223440722624526) (lf 8389500989) (lf 8389500989))) (node (node (lf 2751782949) (lf 1135009369739460666) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 9371972904725949218860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400242012121219110) (lf 1022413881966198798) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162395) (lf 8117450188125295378468) (lf 3162395) (lf 3162395)))) (node (node (node (lf 303109) (lf 3293529) (lf 303109) (lf 303109)) (node (lf 12550840499) (lf 1080990363332509798) (lf 12550840499) (lf 12550840499)) (node (lf 12396716465226540187664) (lf 8855464075059188760628) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584210991) (lf 846773495223779376) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 3244417) (lf 5435957263) (lf 5435957263)) (node (lf 9076653868811560468630) (lf 113262180548666) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 963886874261880896) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 1022439175968505948) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220749) (lf 131950455947310) (lf 1220749) (lf 1220749)) (node (lf 69823216705591) (lf 139654083887216) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353237) (lf 9371927891819419615318) (lf 16980353237) (lf 16980353237)) (node (lf 1148555359906676926) (lf 7231952420594004721684) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1400875) (lf 126452897726528) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 1135009369000722478) (lf 14027399367) (lf 14027399367)) (node (lf 16175112393) (lf 1022408384810631188) (lf 16175112393) (lf 16175112393)) (node (lf 3522861) (lf 8191183127821809025072) (lf 3522861) (lf 3522861)))) (node (node (node (lf 139269) (lf 3375461) (lf 139269) (lf 139269)) (node (lf 93091568025198314593337380) (lf 1144052852877934716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 1144014369366474806) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510795824) (lf 1130506872911527992) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 14630838362) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475188) (lf 15435874368) (lf 136351858475188) (lf 136351858475188)) (node (lf 103972048106303450790821912) (lf 1144034160575987776) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712130775) (lf 7674674273965792755724) (lf 16712130775) (lf 16712130775))) (node (node (lf 55528894308389) (lf 1026919680013271092) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362575921) (lf 9297969755648862617644) (lf 4362575921) (lf 4362575921)) (node (lf 140202699612375) (lf 9298276031209849946212) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227907) (lf 7305739397988488773654) (lf 3227907) (lf 3227907))) (node (node (lf 33538393350157) (lf 981896877879017548) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 1144030862041055278) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 1130500273559961622) (lf 909411) (lf 909411)) (node (lf 3277113) (lf 7969930285327948841008) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646761) (lf 3539307) (lf 1646761) (lf 1646761)) (node (lf 9002839869819446395028) (lf 524334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 8855355991966666555450) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007267) (lf 1130512370738184252) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546404981246148614) (lf 837764097616855084) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150619963546) (lf 119860592590926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825607806998102042) (lf 9150539935839179931724) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712114361) (lf 7010510423617259749390) (lf 16712114361) (lf 16712114361))) (node (node (lf 1368103) (lf 1080963975053443126) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1144008871808335916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811075) (lf 1022413881831981068) (lf 811075) (lf 811075)) (node (lf 3326221) (lf 8191345245313766752282) (lf 3326221) (lf 3326221))) (node (node (lf 8707709976289488486564) (lf 1135020364721520718) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 8043618184630142189620) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 1022424877887946778) (lf 1958059) (lf 1958059)) (node (lf 3178821) (lf 8191246182614638837816) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 8191345261806441168952) (lf 155653)) (node (lf 34637904994343) (lf 981901276059746388) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 1035926877187342388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 1022418281489170468) (lf 1663147) (lf 1663147))) (node (node (lf 5033271307) (lf 3359091) (lf 5033271307) (lf 5033271307)) (node (lf 34638441930791) (lf 16107044910) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530389) (lf 8855392020763685584954) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023635) (lf 1022435875286089788) (lf 2023635) (lf 2023635))) (node (node (lf 117657878806662) (lf 954857687928700972) (lf 117657878806662) (lf 117657878806662)) (node (lf 35738222026797) (lf 117661971955796) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224362949183415074970) (lf 8855464088253328293964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024123) (lf 7305703364793423233038) (lf 1024123) (lf 1024123))) (node (node (lf 88858040197222780681601030) (lf 1144014369970962486) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 9298077842039919706156) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859747) (lf 1130511268005314572) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 7231916400593078714404) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3260753) (lf 8117504250012521594950) (lf 1335431)) (node (lf 11879678120) (lf 1135026961791287386) (lf 11879678120) (lf 11879678120)) (node (lf 122609573945487) (lf 8855392017465150701620) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177901) (lf 1022424878693253158) (lf 16175177901) (lf 16175177901))) (node (node (lf 13758472331) (lf 3416479) (lf 13758472331) (lf 13758472331)) (node (lf 105015642841255) (lf 138550545711156) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775721031) (lf 954875276826345536) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566517) (lf 1130517868967493702) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698373275) (lf 9060220974) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 138553095848026) (lf 16980091061) (lf 16980091061)) (node (lf 139103053766861) (lf 9298122900026426048596) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548161054572732) (lf 7674539170375017906196) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3825606697) (lf 112159246352448) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 9372062976718496792620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1022421578547707918) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 7010591501604692099110) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1613957) (lf 3473755) (lf 1613957) (lf 1613957)) (node (lf 12282388627) (lf 1135039056553410672) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 9371981916323250487348) (lf 14027432137) (lf 14027432137)) (node (lf 8523735087) (lf 1022425978875985968) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 1089582) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 126456320278586) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068439) (lf 1135023662652096576) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 1810621) (lf 139646903238702) (lf 1810621) (lf 1810621)) (node (lf 139650796044470) (lf 94562295332908) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364451407) (lf 8855464095949909688410) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523817073) (lf 7674692292762348781588) (lf 8523817073) (lf 8523817073))) (node (node (lf 3959775267) (lf 136348502523968) (lf 3959775267) (lf 3959775267)) (node (lf 1646789) (lf 131948912050222) (lf 1646789) (lf 1646789)) (node (lf 16712081577) (lf 1022421578950361108) (lf 16712081577) (lf 16712081577)) (node (lf 3211569) (lf 8117414165925346115632) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335889) (lf 3539301) (lf 335889) (lf 335889)) (node (lf 101716973740181) (lf 112161729380396) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 9298239977124063477814) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 1130517868027969592) (lf 958563) (lf 958563))) (node (node (lf 10182981044251920580612) (lf 16107233392) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064422427) (lf 113263388508236) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885015) (lf 1080990361923141696) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 8117459182130410602508) (lf 16577781975) (lf 16577781975))) (node (node (lf 99517413499043) (lf 1144013270325116980) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 7896044227642150830124) (lf 13356277955) (lf 13356277955)) (node (lf 14967054545) (lf 9372081023002843512934) (lf 14967054545) (lf 14967054545)) (node (lf 3383707) (lf 7969840199041750106134) (lf 3383707) (lf 3383707))) (node (node (lf 90673421238057828838834188) (lf 1117004866700378188) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8043708269824413548682) (lf 1080989262411497518) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811051) (lf 1022424877619511318) (lf 811051) (lf 811051)) (node (lf 3440955) (lf 7674692312553558081592) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 8117459208518689669180) (lf 155659)) (node (lf 34637770711055) (lf 1117009264881107028) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 1144013269854847028) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 1130511269615927332) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403045515) (lf 3506547) (lf 10403045515) (lf 10403045515)) (node (lf 34638307581975) (lf 100067638165556) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 8043744288718243676218) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056371) (lf 999902478013808700) (lf 2056371) (lf 2056371))) (node (node (lf 5972893719) (lf 1080958477495304236) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 138552693194836) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605909) (lf 9298239989218691383372) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072827) (lf 8191147080333092323342) (lf 2072827) (lf 2072827))) (node (node (lf 127005875298467) (lf 927843786880041018) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412634141899923931268) (lf 8855392013067104190508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 1022438071088152588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 7674674287159932289060) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3490133) (lf 8191345275000580702288) (lf 1597579)) (node (lf 131953275011240) (lf 1035953267681312868) (lf 131953275011240) (lf 131953275011240)) (node (lf 8781587041621250719886) (lf 8043744285419708792884) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 1022435873809694758) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802505322647) (lf 119858981978166) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 1080976068271767616) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980582645) (lf 1022439174492110918) (lf 16980582645) (lf 16980582645))) (node (node (lf 1548443) (lf 116557158711342) (lf 1548443) (lf 1548443)) (node (lf 35738356244535) (lf 138553766936676) (lf 35738356244535) (lf 35738356244535)) (node (lf 16980353237) (lf 9371972926716181774420) (lf 16980353237) (lf 16980353237)) (node (lf 8523604031) (lf 7010510426915794632724) (lf 8523604031) (lf 8523604031))) (node (node (lf 1384615) (lf 116557292929088) (lf 1384615) (lf 1384615)) (node (lf 4899528773) (lf 1026919677798285358) (lf 4899528773) (lf 4899528773)) (node (lf 16711999717) (lf 1022431474152505358) (lf 16711999717) (lf 16711999717)) (node (lf 3162407) (lf 7674701309857208188966) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3244381) (lf 581639) (lf 581639)) (node (lf 33538661834789) (lf 1135043454465704056) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 9372080995515052818484) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 990888681689284656) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (node (lf 94300641405253634983526424) (lf 139650460008506) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076798002144061571222) (lf 1117010363385823296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 7231862344203410636812) (lf 8523800663) (lf 8523800663))) (node (node (lf 990895282450497676) (lf 98965106720820) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 139650796044470) (lf 1144008871808188460) (lf 139650796044470) (lf 139650796044470)) (node (lf 1576329145188270158) (lf 9372026973210245202010) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 8389599297) (lf 7674728321559367811092) (lf 8389599297) (lf 8389599297))) (node (node (lf 12550758563) (lf 139646432968711) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 963882476215304238) (lf 1663051) (lf 1663051)) (node (lf 1117019166727536808) (lf 1022431474555158548) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3522869) (lf 7674728336952530599984) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598057) (lf 3457383) (lf 598057) (lf 598057)) (node (lf 134702591025317) (lf 131952938975276) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 9372080996614564446262) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 1130525564609478712) (lf 974899) (lf 974899))) (node (node (lf 14295408787) (lf 16912539772) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550665754) (lf 125358016593996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962530504) (lf 1144046255204073536) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 66528440164409) (lf 5534689832924518449166) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 125905692598437) (lf 918834388467810358) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161600707) (lf 9297996777246626889772) (lf 14161600707) (lf 14161600707)) (node (lf 1810649) (lf 124807858315334) (lf 1810649) (lf 1810649)) (node (lf 3260681) (lf 8117459187627968741398) (lf 3260681) (lf 3260681))) (node (node (lf 103915728511141) (lf 1144026464598868044) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140421) (lf 1144050653250650158) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 1130517865746268182) (lf 1941731) (lf 1941731)) (node (lf 3375425) (lf 7674701319752812838968) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3457357) (lf 8117459209618201296958) (lf 548899)) (node (lf 62125695688749) (lf 1144030862645379156) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232238784527) (lf 8855355988668131672116) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693645) (lf 1022439172210409508) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624369291) (lf 3408249) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 113261777895476) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 9150566947541339553850) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056518695862450) (lf 1022435875420307518) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 1144008872278605868) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 131955757547606) (lf 68723570810925) (lf 68723570810925)) (node (lf 1567320846287716436) (lf 9150539936938691559502) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2072701) (lf 8191183109130111352846) (lf 2072701) (lf 2072701))) (node (node (lf 1035927981128999046) (lf 1080966174210916410) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1630279) (lf 8043744281021662281772) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 1130485979371716622) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227927) (lf 8117423166527531106340) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187619) (lf 1135032459349426276) (lf 3557187619) (lf 3557187619)) (node (lf 62127843434573) (lf 9150566944242804670516) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 1022418282294476848) (lf 7584211047) (lf 7584211047))) (node (node (lf 13825597574) (lf 3473791) (lf 13825597574) (lf 13825597574)) (node (lf 9076653869361651925142) (lf 139650191573046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 981897974504865856) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 1022439175163199568) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832328853) (lf 125353386082350) (lf 14832328853) (lf 14832328853)) (node (lf 69823350956087) (lf 138553901154406) (lf 69823350956087) (lf 69823350956087)) (node (lf 2072797) (lf 9372081013107238862932) (lf 2072797) (lf 2072797)) (node (lf 1148555360443678942) (lf 7305703368091958116372) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416589993) (lf 125353251864640) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 100059853537326) (lf 5973286981) (lf 5973286981)) (node (lf 16175128745) (lf 1022439170734014478) (lf 16175128745) (lf 16175128745)) (node (lf 3375405) (lf 7231952435987167510576) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 33538930286613) (lf 1144050653854679160) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430150867) (lf 981884780365217846) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 1130525564072607792) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 13825531982) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297257) (lf 14362001472) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777753) (lf 1080983764853276736) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 7674638245168773726220) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476983971) (lf 954862086109429812) (lf 11476983971) (lf 11476983971)) (node (lf 4362592305) (lf 7822230229749414133804) (lf 4362592305) (lf 4362592305)) (node (lf 14967038159) (lf 8855473108646722584676) (lf 14967038159) (lf 14967038159)) (node (lf 1729451534196801600) (lf 7674593214670058078230) (lf 1729451534196801600) (lf 1729451534196801600))) (node (node (lf 24741897609229) (lf 954875280114745420) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 954876376337989678) (lf 13893214411) (lf 13893214411)) (node (lf 1007725) (lf 1022408384944848918) (lf 1007725) (lf 1007725)) (node (lf 3522871) (lf 7969885249331675054128) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646727) (lf 3441003) (lf 1646727) (lf 1646727)) (node (lf 6936804533563976614036) (lf 12080021550) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 1135009369000771642) (lf 64327403610133) (lf 64327403610133)) (node (lf 111830139851395718072385586) (lf 1022424880169648188) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 94567060062252) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 139651667968076) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961290) (lf 9150512914241415659596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130745) (lf 8117234003248553295886) (lf 16712130745) (lf 16712130745))) (node (node (lf 8412526037914533249156) (lf 981884783385329718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505183301) (lf 1080958476085624876) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 1022401787203895308) (lf 1859683) (lf 1859683)) (node (lf 3195149) (lf 6789194537325686030362) (lf 3195149) (lf 3195149))) (node (node (lf 103915460010125) (lf 1026933973798649934) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 9297978767246163886132) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 1130525562327777302) (lf 1958115) (lf 1958115)) (node (lf 3547567) (lf 8117450199120411656248) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 7969930296323065118788) (lf 1335429)) (node (lf 62125695672361) (lf 1135024762902249558) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609573945547) (lf 8855364995867386429492) (lf 122609573945547) (lf 122609573945547)) (node (lf 7315497005) (lf 1022420480646676518) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802505339063) (lf 125356405981236) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834291348) (lf 9372026955618059157562) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121131093) (lf 1022435875822960708) (lf 8121131093) (lf 8121131093))) (node (node (lf 12550627475) (lf 100064618266670) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 125358956118106) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 9371972923417646891086) (lf 16980353243) (lf 16980353243)) (node (lf 8389369917) (lf 8117450176030667472910) (lf 8389369917) (lf 8389369917))) (node (node (lf 3288670247) (lf 1144016568860000314) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 8855473077860397006892) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 1130504671069667342) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244315) (lf 8191345250811324891172) (lf 3244315) (lf 3244315)))) (node (node (node (lf 565253) (lf 3342681) (lf 565253) (lf 565253)) (node (lf 12148170915) (lf 1135033558861054054) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226405969936) (lf 9150611980239078457396) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523735143) (lf 1130506872374657072) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 3277185) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 981901273039798336) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 5460875833932270125068) (lf 16443547829) (lf 16443547829))) (node (node (lf 1548437) (lf 136348368306222) (lf 1548437) (lf 1548437)) (node (lf 69823216705583) (lf 138555109113976) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353229) (lf 9298239994716249522262) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 7674674278363839266836) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3154485291) (lf 131950321729600) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 1144016568389681198) (lf 14564270279) (lf 14564270279)) (node (lf 16175112361) (lf 1022413882368851988) (lf 16175112361) (lf 16175112361)) (node (lf 3408175) (lf 7231970450385677025328) (lf 3408175) (lf 3408175)))) (node (node (node (lf 204805) (lf 3391845) (lf 204805) (lf 204805)) (node (lf 93091568025198314593337364) (lf 11543101484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 9150539923744552026166) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 855785090914435128) (lf 16175194289) (lf 16175194289))) (node (node (lf 7748434236364146507923) (lf 15301910628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116994424628740264) (lf 16107044928) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 12691900403601495359512) (lf 1035953265466703936) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130743) (lf 8117396131735627300876) (lf 16712130743) (lf 16712130743))) (node (node (lf 55528894341157) (lf 1080962875541815348) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543153) (lf 9371756731943835041836) (lf 4362543153) (lf 4362543153)) (node (lf 140202699612367) (lf 9372063007504822370404) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260675) (lf 7674674279463350894614) (lf 3260675) (lf 3260675))) (node (node (lf 33538124849165) (lf 1026932874152804428) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 981902372551442478) (lf 13893198019) (lf 13893198019)) (node (lf 1007727) (lf 846759199962005526) (lf 1007727) (lf 1007727)) (node (lf 3309881) (lf 8117504237917893689392) (lf 3309881) (lf 3309881)))) (node (node (node (lf 109962438164612) (lf 3285391) (lf 109962438164612) (lf 109962438164612)) (node (lf 9002857884217955877012) (lf 13690830894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 9150503897146556252218) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007251) (lf 936852083230507068) (lf 2007251) (lf 2007251))) (node (node (lf 10256777044238889312262) (lf 94566925991980) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9224218816401005428890) (lf 131955220676686) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066907) (lf 9298113888429124780108) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641107641) (lf 8117315068041846112270) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 30239724216359) (lf 1116992772206690358) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 7822338316140471222316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811043) (lf 846753702403866636) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 6936723459416915230756) (lf 3162383) (lf 3162383))) (node (node (lf 8707655931444491223180) (lf 1135020364855738446) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 9297996781644673400884) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 1022431474957811738) (lf 1859787) (lf 1859787)) (node (lf 3195205) (lf 8117504242315940200504) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 7969876248729490063420) (lf 90119)) (node (lf 26941189316623) (lf 1026937272199315540) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 1080962874132135988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023323630321834) (lf 846766896543399972) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812062219) (lf 3391859) (lf 1812062219) (lf 1812062219)) (node (lf 34638441930775) (lf 16643981358) (lf 34638441930775) (lf 34638441930775)) (node (lf 117112149942421) (lf 9150539925943575281722) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023603) (lf 1130522266342981692) (lf 2023603) (lf 2023603))) (node (node (lf 117659959222406) (lf 981879285692973100) (lf 117659959222406) (lf 117659959222406)) (node (lf 68723839311931) (lf 119860995244116) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956382669815962) (lf 9150611993433217990732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1040507) (lf 7674638246268285353998) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120682653817520134) (lf 102263507386426) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 9371864818334892130348) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1022425976460066828) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 8117360116132747804708) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3342673) (lf 8117540278809540624454) (lf 1597575)) (node (lf 131953275011240) (lf 1135026961925505114) (lf 131953275011240) (lf 131953275011240)) (node (lf 122609439662223) (lf 9150539922645040398388) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484325) (lf 1022425978204897318) (lf 16980484325) (lf 16980484325))) (node (node (lf 112711552835723) (lf 3441021) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015642841239) (lf 139650057355316) (lf 105015642841239) (lf 105015642841239)) (node (lf 65427317923927) (lf 963882476215304256) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852564565) (lf 1022435875957178438) (lf 7852564565) (lf 7852564565))) (node (node (lf 981886983751221386) (lf 112159112134702) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980091053) (lf 139652607492186) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 8855464092651374805076) (lf 14832853197) (lf 14832853197)) (node (lf 1139548160517701820) (lf 6493992585651732906004) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11342766245) (lf 113258623778880) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 9372080991117006307372) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15503777959) (lf 1022424877082640398) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 7231952430489609371686) (lf 3260709) (lf 3260709)))) (node (node (node (lf 122887) (lf 3490139) (lf 122887) (lf 122887)) (node (lf 12550824099) (lf 1144046255673950320) (lf 12550824099) (lf 12550824099)) (node (lf 16174948557) (lf 9372026952319524274228) (lf 16174948557) (lf 16174948557)) (node (lf 7449731119) (lf 1130512369932877872) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 1105966) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023605) (lf 131953878499386) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 1144030862041055296) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 7674512144379207122956) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832279693) (lf 139647037456430) (lf 14832279693) (lf 14832279693)) (node (lf 139650796044470) (lf 981879282806931500) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364418639) (lf 9371972930014716657754) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523817025) (lf 7969840197942238478356) (lf 8523817025) (lf 8523817025))) (node (node (lf 11611234467) (lf 138547391594560) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 138546787123246) (lf 14564335817) (lf 14564335817)) (node (lf 1117024664420122824) (lf 1022424877485293588) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3375413) (lf 8191201142220318539824) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598033) (lf 3359079) (lf 598033) (lf 598033)) (node (lf 103916265447589) (lf 117659287601196) (lf 103916265447589) (lf 103916265447589)) (node (lf 8043744303020015894674) (lf 9372026953419035902006) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 990893079735795768) (lf 958547) (lf 958547))) (node (node (lf 83418980840614172431630340) (lf 16644087928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576050203) (lf 116561923440716) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368585) (lf 1135033558256894016) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 7969930265536739541004) (lf 16577781943) (lf 16577781943))) (node (node (lf 125905692565667) (lf 1144013270459334708) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 8043618180232095678508) (lf 13624713411) (lf 13624713411)) (node (lf 1827033) (lf 9372081028500401651824) (lf 1827033) (lf 1827033)) (node (lf 3178761) (lf 8191201127926667378710) (lf 3178761) (lf 3178761))) (node (node (lf 97318390292645) (lf 1135019265209892940) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1144039658134208558) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 1022425977131155478) (lf 614443) (lf 614443)) (node (lf 3473723) (lf 8117414170323392626744) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 8191246184813662093372) (lf 548875)) (node (lf 91277957943850287122169894) (lf 1135023663256404052) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784583) (lf 7600977391653600460852) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194637) (lf 1022431475628900388) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 3539315) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 102266661453876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771093) (lf 9371909862027747311674) (lf 134704738771093) (lf 134704738771093)) (node (lf 1859795) (lf 1022439173821022268) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 1080958477629521964) (lf 3825410069) (lf 3825410069)) (node (lf 35738221977645) (lf 139652204838996) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718605901) (lf 9372026965513663807564) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089211) (lf 7010591488410552565774) (lf 2089211) (lf 2089211))) (node (node (lf 819747502366670982) (lf 954865384510095418) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670170696942895236) (lf 9150539918246993887276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 1022439170599796748) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 8117396144929766834212) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3424599) (lf 8191345279398627213400) (lf 1335443)) (node (lf 1466419) (lf 1080989263820882020) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 9298122882434240004148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484269) (lf 1130524463889874982) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961593089371192508422) (lf 3383707) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 135801968320663) (lf 131953610063926) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1117004865827602496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712114405) (lf 1022435876628267088) (lf 16712114405) (lf 16712114405))) (node (node (lf 1810587) (lf 117656804573230) (lf 1810587) (lf 1810587)) (node (lf 35738356244527) (lf 139653278580836) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810645) (lf 9371981933915436531796) (lf 1810645) (lf 1810645)) (node (lf 115457101795695841518534718) (lf 7674593213570546450452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11879653541) (lf 117656804573248) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 1080962874132037678) (lf 5436416071) (lf 5436416071)) (node (lf 15504023721) (lf 1022435872199081998) (lf 15504023721) (lf 15504023721)) (node (lf 3211559) (lf 8117423167627042734118) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171591) (lf 3342685) (lf 1171591) (lf 1171591)) (node (lf 33538661834773) (lf 1135043454599921784) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839167571) (lf 837769590544482358) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 1022438073504071728) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 1089600) (lf 12013707411) (lf 12013707411)) (node (lf 94300641436780481776779288) (lf 13690830912) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 9076770979996205891734) (lf 1135024762163740736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800631) (lf 6936768482219049484300) (lf 8523800631) (lf 8523800631))) (node (node (lf 2617548835) (lf 918833288956182580) (lf 2617548835) (lf 2617548835)) (node (lf 4362592317) (lf 6862999537914772619308) (lf 4362592317) (lf 4362592317)) (node (lf 14967070935) (lf 9298276025712291807322) (lf 14967070935) (lf 14967070935)) (node (lf 8389533761) (lf 8117504222524730900500) (lf 8389533761) (lf 8389533761))) (node (node (lf 12550758539) (lf 139647037456448) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 981896874993221678) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664419893416) (lf 1022435872601735188) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3408183) (lf 7969876242132420296752) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 134702591025301) (lf 136350985551916) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076869) (lf 981886979388473402) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007667) (lf 855787289937690684) (lf 1007667) (lf 1007667))) (node (node (lf 117110136283283) (lf 17046741118) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550600218) (lf 131955086458956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 1135043453861691456) (lf 1794139) (lf 1794139)) (node (lf 8120901689) (lf 7305577264003856629774) (lf 8120901689) (lf 8120901689))) (node (node (lf 125906229502117) (lf 927841587856785462) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 9371783753541599313964) (lf 14161633475) (lf 14161633475)) (node (lf 1810641) (lf 1022395190134030348) (lf 1810641) (lf 1810641)) (node (lf 3293449) (lf 7969930271034297679894) (lf 3293449) (lf 3293449))) (node (node (lf 97318390243469) (lf 954876379760590926) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1144052852273938478) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 1022435872735952918) (lf 2056429) (lf 2056429)) (node (lf 3408193) (lf 8117423177522647384120) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 8117504245614475083838) (lf 77978150488493595035746308)) (node (lf 35737416622121) (lf 981902375571374166) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232104501263) (lf 9150503893848021368884) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 1022413883576811558) (lf 7315693613) (lf 7315693613))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957911) (lf 116560312827956) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406036) (lf 8855464078357723643962) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 1022438074443595838) (lf 2007157) (lf 2007157))) (node (node (lf 50031738707987) (lf 1144008871808172039) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399665325) (lf 136353804124246) (lf 103916399665325) (lf 103916399665325)) (node (lf 1567320846287667276) (lf 9150548944137946316878) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 8389566557) (lf 8117423154432903200782) (lf 8389566557) (lf 8389566557))) (node (node (lf 1035927981061849222) (lf 1116994971095728186) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687948871) (lf 8855419034664868462636) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1022407284896333838) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 7674728330355460833316) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106501) (lf 3227993) (lf 106501) (lf 106501)) (node (lf 3959873587) (lf 1144039658604183652) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418129) (lf 9298140896832749518900) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523751535) (lf 846773493613166640) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 3506559) (lf 1140973581) (lf 1140973581)) (node (lf 9076626847213796245654) (lf 12482773050) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 1080977167783411776) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549845) (lf 1022438076188426328) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684845197) (lf 126452897726510) (lf 12684845197) (lf 12684845197)) (node (lf 69823350956079) (lf 136355548954736) (lf 69823350956079) (lf 69823350956079)) (node (lf 139103053717709) (lf 8486484176279750525014) (lf 139103053717709) (lf 139103053717709)) (node (lf 1148555360443678910) (lf 7674638249566820237332) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1450153) (lf 125353386082368) (lf 1450153) (lf 1450153)) (node (lf 5973352521) (lf 1135007169977434158) (lf 5973352521) (lf 5973352521)) (node (lf 16711999689) (lf 1130525561790906382) (lf 16711999689) (lf 16711999689)) (node (lf 3440941) (lf 7674674293757002055728) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204807) (lf 3342687) (lf 204807) (lf 204807)) (node (lf 31339638464533) (lf 1144052852743716988) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698586323) (lf 1080963973643763766) (lf 14698586323) (lf 14698586323)) (node (lf 7584194641) (lf 846777891659677752) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161207443) (lf 14228185172) (lf 14161207443) (lf 14161207443)) (node (lf 136901614280873) (lf 14630469696) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426882133) (lf 1117012562409111616) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114800375) (lf 8117360102938608271372) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013854883) (lf 981883683739484212) (lf 12013854883) (lf 12013854883)) (node (lf 35738222010417) (lf 8043591158634331406380) (lf 35738222010417) (lf 35738222010417)) (node (lf 17114587351) (lf 9371981942711529554020) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 6936768487716607623190) (lf 3162371) (lf 3162371))) (node (node (lf 33538393350181) (lf 954875280248963148) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 1080980466318344238) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 1130494776001740822) (lf 893003) (lf 893003)) (node (lf 3178809) (lf 8117459201921619902512) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384581) (lf 3457387) (lf 1384581) (lf 1384581)) (node (lf 9002857885867424759972) (lf 12214255662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 1144016568389730362) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023669) (lf 891816086956720188) (lf 2023669) (lf 2023669))) (node (node (lf 10256632912558071889926) (lf 810742499852582956) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9224227824150620029098) (lf 116562057658446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357895706) (lf 7896161338824648720460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775325369) (lf 7231799294908138962958) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8412526040113556504708) (lf 1026920779524898870) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 1116987273641459756) (lf 55531042086981) (lf 55531042086981)) (node (lf 827491) (lf 1022407284762116108) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 6936768489915630878746) (lf 3244301) (lf 3244301))) (node (node (lf 130303739076749) (lf 1035941173053407310) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 837768491032854580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 846761398985261082) (lf 2056431) (lf 2056431)) (node (lf 3359043) (lf 7674737348549831868472) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 8117504248913009967172) (lf 1597573)) (node (lf 62126769446957) (lf 1144031962157006934) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609573945543) (lf 9298086853637220974644) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177957) (lf 1130506871703568422) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107859607) (lf 126455917625396) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 9298276008120105762874) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 1022438074846249028) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698111123) (lf 102263507337262) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 126458467762266) (lf 16980091067) (lf 16980091067)) (node (lf 1810651) (lf 9372062995410194464846) (lf 1810651) (lf 1810651)) (node (lf 114852565098911132447113276) (lf 8117459183229922230286) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825541159) (lf 1144016568389681159) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 9371981911925203976236) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 846754801915494414) (lf 16040911047) (lf 16040911047)) (node (lf 3277083) (lf 6936768496512700645414) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155205) (lf 3359067) (lf 1155205) (lf 1155205)) (node (lf 12148170899) (lf 1135033558995271782) (lf 12148170899) (lf 12148170899)) (node (lf 14027448525) (lf 9371972909123995729972) (lf 14027448525) (lf 14027448525)) (node (lf 7449927759) (lf 1022421580829409328) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 3342721) (lf 5435957261) (lf 5435957261)) (node (lf 35737953558581) (lf 117660227125306) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 1026937269984591936) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443416757) (lf 5534662810227242549260) (lf 16443416757) (lf 16443416757))) (node (node (lf 1810581) (lf 136348502523950) (lf 1810581) (lf 1810581)) (node (lf 69823216672815) (lf 139654620758136) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 9298276023513268551766) (lf 1826911) (lf 1826911)) (node (lf 8523849849) (lf 7969822183543728963604) (lf 8523849849) (lf 8523849849))) (node (node (lf 3020251171) (lf 131948912050183) (lf 3020251171) (lf 3020251171)) (node (lf 1646791) (lf 112155286831150) (lf 1646791) (lf 1646791)) (node (lf 16711983305) (lf 1022418280415428628) (lf 16711983305) (lf 16711983305)) (node (lf 3440943) (lf 7305757426680649449520) (lf 3440943) (lf 3440943)))) (node (node (node (lf 335877) (lf 3424613) (lf 335877) (lf 335877)) (node (lf 93091568025196665124454420) (lf 98967589650476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 9371900852629469298742) (lf 14430134467) (lf 14430134467)) (node (lf 16175177905) (lf 1022421581366280248) (lf 16175177905) (lf 16175177905))) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (node (lf 136351858475176) (lf 16643981376) (lf 136351858475176) (lf 136351858475176)) (node (lf 12691900403601361141784) (lf 1080989262411497536) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17114783975) (lf 7305793435686459179020) (lf 17114783975) (lf 17114783975))) (node (node (lf 88253503491431971867082756) (lf 1080962875676033076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238779568176) (lf 837764092986343468) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140202699579599) (lf 9372081021903331885156) (lf 140202699579599) (lf 140202699579599)) (node (lf 3416479) (lf 7969822184643240591382) (lf 3416479) (lf 3416479))) (node (node (lf 59926403915789) (lf 1026932874287022156) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698537163) (lf 1035947767908483118) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 1022420479572934678) (lf 909387) (lf 909387)) (node (lf 3326265) (lf 8191291214212866113584) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424645268) (lf 13825065006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 9371864826031473524794) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007219) (lf 1022431477239513148) (lf 2007219) (lf 2007219))) (node (node (lf 10256777044238822162438) (lf 94567060209708) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227823600260169882) (lf 136353267253326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 8412697194487219961932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16711884985) (lf 6789194530728616263694) (lf 16711884985) (lf 16711884985))) (node (node (lf 56628540153895) (lf 1135007170581987382) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681115943859833552900) (lf 7896125292435443646508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876195) (lf 1022420478901846028) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 7010510435711887654948) (lf 3211535) (lf 3211535))) (node (node (lf 8707709976289488486540) (lf 1144027564110495822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 9371783757939645825076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 1022438072027676698) (lf 1859755) (lf 1859755)) (node (lf 3227973) (lf 8191291218610912624696) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 8117450201319434911804) (lf 155655)) (node (lf 34637904994319) (lf 1035944471454072916) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854107422429315212) (lf 1116991671687970868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 1022420480512458788) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 16912449582) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237829) (lf 9298113878533520130106) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056419) (lf 990895278759051324) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 1026915281966759980) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 131955623329876) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810525) (lf 9298185946023162839116) (lf 1810525) (lf 1810525)) (node (lf 1007707) (lf 7969786151448175050766) (lf 1007707) (lf 1007707))) (node (node (lf 88859811120685952352403462) (lf 102263641604154) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 9150512896649229615148) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382426180) (lf 1022431474018287628) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227925) (lf 6936804524210208047140) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3424597) (lf 8191345269503022563398) (lf 1204363)) (node (lf 16107577516) (lf 1144034161046044762) (lf 16107577516) (lf 16107577516)) (node (lf 8781650092566125297862) (lf 9298113875234985246772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 1130512369261789222) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758734477) (lf 3473789) (lf 13758734477) (lf 13758734477)) (node (lf 100617327796375) (lf 102266795671606) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775720983) (lf 981896874993221696) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564533) (lf 1130522267014070342) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269909) (lf 112159246352430) (lf 1269909) (lf 1269909)) (node (lf 1135011022429913260) (lf 131956697071716) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980353243) (lf 9150611997831264501844) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 7674584206371291693076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11879653543) (lf 113258757996608) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 98960341893166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 1022425976594284558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 7674674288259443916838) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3539291) (lf 188423) (lf 188423)) (node (lf 12550824083) (lf 1144046255204073479) (lf 12550824083) (lf 12550824083)) (node (lf 16174948553) (lf 9298276004821570879540) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 1022431476434206768) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 12080685108) (lf 1812127763) (lf 1812127763)) (node (lf 66524279119913) (lf 136351925076026) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571270) (lf 981902372551442496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 7674539165976971395084) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832607381) (lf 98964972503092) (lf 14832607381) (lf 14832607381)) (node (lf 17047216314) (lf 1080958476085477420) (lf 17047216314) (lf 17047216314)) (node (lf 1576312102422495310) (lf 9371981937213971415130) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 8523751489) (lf 8117414150532183326740) (lf 8523751489) (lf 8523751489))) (node (node (lf 12550774955) (lf 138547525812288) (lf 12550774955) (lf 12550774955)) (node (lf 1712329) (lf 139646432968750) (lf 1712329) (lf 1712329)) (node (lf 1117024664420122792) (lf 1130511268542185492) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3424565) (lf 8117423173124600873008) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335897) (lf 3408231) (lf 335897) (lf 335897)) (node (lf 103916265447573) (lf 119858310889516) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 9298276005921082507318) (lf 1744981) (lf 1744981)) (node (lf 1007735) (lf 1022438074040942648) (lf 1007735) (lf 1007735))) (node (node (lf 10182981059645284720644) (lf 16644104312) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 32439015923739) (lf 117661435084876) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 1144040757645852736) (lf 16711885013) (lf 16711885013)) (node (lf 16577650871) (lf 8191291194421656813580) (lf 16577650871) (lf 16577650871))) (node (node (lf 125906229436579) (lf 100064484130870) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 8855274919476792344620) (lf 14161584323) (lf 14161584323)) (node (lf 1827025) (lf 9372081032898448162936) (lf 1827025) (lf 1827025)) (node (lf 3211529) (lf 7674701301061115166742) (lf 3211529) (lf 3211529))) (node (node (lf 103915728511147) (lf 1135019265344110668) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132458688581) (lf 1135039055815114798) (lf 51132458688581) (lf 51132458688581)) (node (lf 109412288176133264657432618) (lf 1130512368188047382) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3522875) (lf 8191201146618365050936) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 8117540273311982485564) (lf 286739)) (node (lf 1450033) (lf 1135023663390621780) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 8043699249423435006004) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 1022435873675477028) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 12080119860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 8412697184591615311930) (lf 134704470204565) (lf 134704470204565)) (node (lf 1859763) (lf 1022424880303865918) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 1116987274514333740) (lf 5972893717) (lf 5972893717)) (node (lf 68723839311925) (lf 119861129461846) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718556749) (lf 9372062994310682837068) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056411) (lf 7305739393590442262542) (lf 2056411) (lf 2056411))) (node (node (lf 1035920284480454790) (lf 981886982274367546) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172895966150788) (lf 9298113870836938735660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 1022398488803180558) (lf 16443547813) (lf 16443547813)) (node (lf 3162391) (lf 7674692301558441803812) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 1080989263955099748) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125265038) (lf 9371909858729212428340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906480301) (lf 1022439172344627238) (lf 15906480301) (lf 15906480301))) (node (node (lf 9597698182) (lf 3408255) (lf 9597698182) (lf 9597698182)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1135019264605519936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114389) (lf 990906273875329104) (lf 16712114389) (lf 16712114389))) (node (node (lf 10403094669) (lf 119855827861550) (lf 10403094669) (lf 10403094669)) (node (lf 69823350956091) (lf 131956831289446) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353229) (lf 9372026969911710318676) (lf 16980353229) (lf 16980353229)) (node (lf 140204310388927) (lf 6789194534027151147028) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12416524453) (lf 119855693643840) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 1144013269854748718) (lf 5973286983) (lf 5973286983)) (node (lf 16712081639) (lf 1022438071222370318) (lf 16712081639) (lf 16712081639)) (node (lf 3309863) (lf 8191345251910836518950) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (node (lf 29140480991253) (lf 1144050653720461432) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107603027) (lf 9371783759039157452854) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 1130524464560963632) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 1105984) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974313) (lf 13825065024) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061472918) (lf 1144031961552699456) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 7231916387398939181068) (lf 7986798679) (lf 7986798679))) (node (node (lf 11208532131) (lf 927840488345157684) (lf 11208532131) (lf 11208532131)) (node (lf 35738356228145) (lf 810742495222071340) (lf 35738356228145) (lf 35738356228145)) (node (lf 14967070927) (lf 9372063002007264231514) (lf 14967070927) (lf 14967070927)) (node (lf 8121098305) (lf 8191345242015231868948) (lf 8121098305) (lf 8121098305))) (node (node (lf 837764100167843978) (lf 927853682350473292) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107537483) (lf 1080976068271767598) (lf 6107537483) (lf 6107537483)) (node (lf 1117024664285675688) (lf 1022438071625023508) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3424567) (lf 8117450194722365145136) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (node (lf 103915996881045) (lf 138550008840236) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076821) (lf 1080966172667019322) (lf 51133264076821) (lf 51133264076821)) (node (lf 811091) (lf 1022421581634715708) (lf 811091) (lf 811091))) (node (node (lf 14295670933) (lf 17046757502) (lf 14295670933) (lf 14295670933)) (node (lf 94905178115550791936065562) (lf 136353133035596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52233044189211) (lf 1144050653250650176) (lf 52233044189211) (lf 52233044189211)) (node (lf 13872496543863466033208) (lf 7674512145478718750734) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6641602578041397330052) (lf 954863185486839862) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 954857684640202796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1777873) (lf 1022398488668962828) (lf 1777873) (lf 1777873)) (node (lf 3326217) (lf 8117540252421261557782) (lf 3326217) (lf 3326217))) (node (node (lf 130304007577765) (lf 963883579015348302) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625501773) (lf 7822239241346715402292) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941707) (lf 1022438071759241238) (lf 1941707) (lf 1941707)) (node (lf 3473729) (lf 7674728341350577111096) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 7674737355146901635140) (lf 1138821)) (node (lf 35737416622097) (lf 1026938371845161046) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929465414) (lf 9371864822732938641460) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501005) (lf 1022418281623388198) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 117659824472116) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 9150611983537613340730) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389599349) (lf 1022425980218163268) (lf 8389599349) (lf 8389599349))) (node (node (lf 1270046982567772170) (lf 1144008872412823596) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685107381) (lf 138552827412566) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 9150566958536455831630) (lf 14832853205) (lf 14832853205)) (node (lf 8389501021) (lf 7305793436785970806798) (lf 8389501021) (lf 8389501021))) (node (node (lf 1384489) (lf 1135009369605242938) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 9150566939844758159404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219142) (lf 1130494775464869902) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3326231) (lf 7969876235535350530084) (lf 3326231) (lf 3326231)))) (node (node (node (lf 172037) (lf 3277145) (lf 172037) (lf 172037)) (node (lf 12282405043) (lf 1144039658738401380) (lf 12282405043) (lf 12282405043)) (node (lf 12396576851988690042896) (lf 9371927873127721943092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7584211023) (lf 1022420481317765168) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473615) (lf 3539327) (lf 3288473615) (lf 3288473615)) (node (lf 9076653869361651826838) (lf 112162668904506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 1144027563506122816) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549813) (lf 1022439175700070488) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832607387) (lf 131950321729582) (lf 14832607387) (lf 14832607387)) (node (lf 34638576148527) (lf 138554572243056) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 9150566962934502342742) (lf 14832804045) (lf 14832804045)) (node (lf 1148555360443547838) (lf 8117360107336654782484) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1515689) (lf 126452763508800) (lf 1515689) (lf 1515689)) (node (lf 13490512069) (lf 102258876825646) (lf 13490512069) (lf 13490512069)) (node (lf 16712081637) (lf 1022407285298987028) (lf 16712081637) (lf 16712081637)) (node (lf 3457325) (lf 8117396151526836600880) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335879) (lf 3514795) (lf 335879) (lf 335879)) (node (lf 33538661720085) (lf 1144052852273938439) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916739) (lf 1135007169977516086) (lf 14295916739) (lf 14295916739)) (node (lf 7583965233) (lf 1022420481854636088) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (node (lf 101717040857256) (lf 15301640256) (lf 101717040857256) (lf 101717040857256)) (node (lf 12691760790363645214744) (lf 1135026961187029056) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16712130791) (lf 7231952416195958210572) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351717) (lf 981883683873701940) (lf 1351717) (lf 1351717)) (node (lf 4362575929) (lf 8855247897879028072492) (lf 4362575929) (lf 4362575929)) (node (lf 17114587343) (lf 9372026978707803340900) (lf 17114587343) (lf 17114587343)) (node (lf 3195139) (lf 8117360108436166410262) (lf 3195139) (lf 3195139))) (node (node (lf 26941055082509) (lf 963882479503720524) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 1117009263874179118) (lf 14698520779) (lf 14698520779)) (node (lf 892971) (lf 1022413882503069718) (lf 892971) (lf 892971)) (node (lf 3211577) (lf 8191246178216592326704) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646725) (lf 3506539) (lf 1646725) (lf 1646725)) (node (lf 9002857885867424759956) (lf 12482723886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 8043699252721969889338) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056437) (lf 1022425979681292348) (lf 2056437) (lf 2056437))) (node (node (lf 10256777027746147745798) (lf 810742499986800684) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150620029082) (lf 117661569302606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584816600607743361050) (lf 8855392030659290234956) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712114393) (lf 6936714440123032567822) (lf 16712114393) (lf 16712114393))) (node (node (lf 8412526040113757855876) (lf 1035927978913873974) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926090784102505085681668) (lf 1135001672419377196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843875) (lf 1022408384273760268) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 6936804518712649908250) (lf 3260685) (lf 3260685))) (node (node (lf 6936768500368374268044) (lf 1117005966346223694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 7822257255745224917044) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958091) (lf 1022421579353014298) (lf 1958091) (lf 1958091)) (node (lf 3490115) (lf 7969885253729721565240) (lf 3490115) (lf 3490115))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 8191291225207982391364) (lf 1138823)) (node (lf 91882494649641645491159056) (lf 1026940570868416602) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 131405666967751) (lf 8043735278220454035508) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517101) (lf 1022421580158320678) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887797121270329483268) (lf 3375485) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 135802102669479) (lf 131953475846196) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721043) (lf 9372062984415078187066) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389566565) (lf 1022439174357893188) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627467) (lf 102263641554990) (lf 12550627467) (lf 12550627467)) (node (lf 12685058221) (lf 131956025983066) (lf 12685058221) (lf 12685058221)) (node (lf 139103053766869) (lf 9372081009808703979598) (lf 139103053766869) (lf 139103053766869)) (node (lf 1139548161054703836) (lf 8117504219226196017166) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3288670245) (lf 1144016568994218042) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 9298239971626505338924) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 1022420479036063758) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 7010555472807673069606) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 12550856883) (lf 1144040758115811430) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595533) (lf 8855473082258443518004) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449927727) (lf 1022424879364341808) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 139647037456389) (lf 5436219409) (lf 5436219409)) (node (lf 31339772813353) (lf 119859250413626) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976631447) (lf 1080980466318344256) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 7231763265011608305676) (lf 2023543) (lf 2023543))) (node (node (lf 1548429) (lf 138547391594542) (lf 1548429) (lf 1548429)) (node (lf 140200551866551) (lf 139654889193596) (lf 140200551866551) (lf 140200551866551)) (node (lf 52232909938767) (lf 9372062999808240975958) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523849841) (lf 8117396136133673811988) (lf 8523849841) (lf 8523849841))) (node (node (lf 3959791659) (lf 131950455947328) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 116553870213166) (lf 14027399365) (lf 14027399365)) (node (lf 16711983273) (lf 846758100450377748) (lf 16711983273) (lf 16711983273)) (node (lf 3457327) (lf 7674692308155511570480) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598021) (lf 3457381) (lf 598021) (lf 598021)) (node (lf 93091568025198314593222676) (lf 102266124582956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 8043744286519220420662) (lf 14430134419) (lf 14430134419)) (node (lf 16174948529) (lf 1022424879901212728) (lf 16174948529) (lf 16174948529))) (node (node (lf 46732801122323) (lf 15436144742) (lf 46732801122323) (lf 46732801122323)) (node (lf 136351858458792) (lf 16912449600) (lf 136351858458792) (lf 136351858458792)) (node (lf 14564384981) (lf 1117018059967332416) (lf 14564384981) (lf 14564384981)) (node (lf 17114783959) (lf 7674728317161321299980) (lf 17114783959) (lf 17114783959))) (node (node (lf 88255274378863047984037892) (lf 1116991672560844852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 7527109346167288709164) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915530088654) (lf 9372026979807314968678) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3514795) (lf 8191183113528157863958) (lf 3514795) (lf 3514795))) (node (node (lf 90673421238059478307651620) (lf 1035940073407561804) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 1080983764853276718) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 1130506870629826582) (lf 909355) (lf 909355)) (node (lf 3359035) (lf 8191345257408394657840) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 14630469678) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 8855364999165921312826) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056439) (lf 1130517868296405052) (lf 2056439) (lf 2056439))) (node (node (lf 118209782145171) (lf 918828890909671468) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 138552290541646) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 8855419052257054507084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521802424) (lf 6936768483318561112078) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 30239724199971) (lf 1135007170716205110) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747289283) (lf 8855355984270085161004) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892579) (lf 1022421578413490188) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 6789194542823244169252) (lf 3244303) (lf 3244303))) (node (node (lf 8707709974640019669132) (lf 963886877550231636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 954862082686713908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056395) (lf 1022408385884373028) (lf 2056395) (lf 2056395)) (node (lf 3260741) (lf 8117540271112959230008) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p29319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c2e185630882138c03d906f009e01346ea891b1bb237cc6c98de7040a1054494491b809a246c6d48a151b69246e6ea804f0cfe1a2c02882b51c422854735891b1ca528562558a149c43013c33f868b00a20ad4722891b1cc12856387870d13de28742a18a149bab0144026804f1b2e37547138e31095610544f74db19c9e36c41028e2c92370a1c102891a9773030c07b4bb58b8644442e0870f0e1a19fc2fa8677176a19845dc91190dfd2ee6710870d0e2244246508bb9066a31ca884d10906760cbc5e2510997da0cb467847cf912e1f3a710c5af0b8644442e086fd0aea1c3c38687010d1219fc388807b20de41cc0278a2514b2266451e84cd0c761b2450d8e210a821144168872d12c222c4118905f8d4e221e44b88870ce520d644788348ef7226c3bd4bb5a22217045da85c30b5e19fc33b86ff22124474168905f00f638863868711068628f44a089c712fe0cd4710511d8cbe15d438086890cfe17fc2fa871100f641bc027804d133228f44a089c712c21334215863b0d920cd40e083010462286c4fd82e921ea446e87e87e4a2131c34884482f8d9e12b44178596976b17042e1870d176a442652c807a976b1bf432f85af0b8644442ba85c10e1e138c88d911d00f61b2c38085ff0bea1c44026805100a6266451e8bb5085618ec396910913f51dce44e8772a237446c2a0911d943601ea88dca2500f52ed6345867f06520ce419d82b11769446603d8a2514b200942c284450ac611042b484e713ce0e2c4fd8a0f06ea150c28490208fcf26e4278c70d139a1b2431d870f13621c444c3870112460cec0e0911705a2252c184823105d21f943f187e71102225c3f98875110e22dc2f3867309e21cb288bc70d139a1c444c3892306760d0c4b48e2183023882888c5c10b86444288ac56f0dfd44462db8b2b0e1a4442889c7a10ecd444688691110e8226ca888d10d00f61d044da476b80da1dac41b510f8ed2223c41047a38efe223c3d1510d946a28dc03d510b8e1a1c441a35109916643f487a42ed837e0c2c176449b857203440814493892619ec24d503d863640f2883c247048a0f62882c70d0dba193439a50998e1e426284bc70b212d43a68748734905b225c41648718c6e10cc2f38871082d440e0d9807aa2031fcc3f350ff8fa243f6440886aa13b179c84e87e4a1371c2419c909aa1f7413444f50f98e120cac84d50a18aee428287bc5fb0d1a140a87ac3950b2d42be18e8711215d43ce30f8720a1e306cc16f50ef887e10aa85bc23f069140ce1e1807aa0631c4481882fb2066091412390b68f33226c3cc50ed8ed601b2818c7110c06072c0e69030a1d706c42e6487190e2228c40b483990721f6e42987da895f114425750df89be437a3b1c7630f6543a634282f4a1cf21d42f350e58c921cca871c51b0e4619ec27e50b58e221a441228247216a1412870c38707fd437e22984caa1bb19f43488494a1b318bc86c50db838e0c6c86cc0a703f9435e456883ca1ab1ad429c8722a1a70c743889048a1a3192439c50cf8d6a1252866c45708b200ca267c1b50445132626786830991166e2bb859aa19715fc327839d0dc6169a856c3d32159432636f8732a18f15fc2c1818ea18b20f443784f30cde179a861c76310de179a860c5e7041a21c445187baa17f1c7485ec5e7113e22b443750bb888a0f8a422c1a704451d7e3af8844a173029c0ff483f914620fa85bc3e1216b0f7c01943d987b20f54019475d8eba20fa859d0a5116142c62c085830065204e4408812a09314bc82450af8a661c92856c62f20ed42ae227850909e505560aa823f03291f062be862920ed1d863b087c0a1530d5414650a78f7a429644b8868a1470704106503ba076179a850c3950b3520be4358881105d427e2f38843213b220443a4c078e82301a84dc23505d1426635a851f0e3d425e29586b50e3d204641e88ad1021425641e88ad113d1efe44087bea1270324078509180a20632847c34f05914236166806d0fb21dae43d876aa1170d8c1d0459f80a2167c0c75089808206940a7817284fb0a6416b427384e619f413e508788b613fa066c0cf019a1a4a842c23905e9420e08086e70205107e1dc841f089142062b38660a0ff00fc03d507d829e05c283dc27704e61ac435d81b10b9541e613b86bd0b1a0e3283bc711038e181283ac3c920e50006006800108e20dda839c051035201ea838c1a306aa0b22837c053077a01ea836c2db0b5605ca835c1f1045541a62bf870d0dba1a4a833c2dd05ae1ac413d5065824e04ac13d5063827204fc13d466d8ce219b433585e70b3221c445188668f4322743d05061834a01440a78190a0bf01440d38192900b226c402505d888601ea82dc763113e1c7282cc70b0c4a1acc3905057878e01ea82ac5d70e3a227c3b187df11060ba42f186728baf17442eb867305d2414e44388970fc5414622a8517208f1c3c2a79046a09f20542f3875f10ed413645687de8ebb1d74457502fa05e141281fc5750d4e185481f504b847209ea824c62b0e491fc63b087f0a08f0f7427e50458afa0e1c2c9504391461f82820c23105d140fe0ad858aa07b071c17c503b914621c281cc707089e142c279503786c60edc35686af071940d635a8726a067140c34882faa063140c817c46108c600ca2e3c6e10e7517162e280790b8d) (ReplayFast.packedGroup 6 0x24244a383171c3b00fc02086b1209524263a082f3839e0bcc70e89091391387617981cf0b5e16dc484841b9302250c51a8a3f133615d431f86d103020c140e090f922361662179cbb50daa180436a90e50c9201d401f8041118e1ac411c827b062a0bcc1118605083619825dac03f0082258c3588bb4839f20f4463418d91d200fc037801b008201d412481cf031a0b5c2d78e1d0e8224844b389b7067a06047108729069138867d18f2b04aa3df270ec075039e16bc02185b7007a005c00e81471bce1b5487286490c02158484085510ace155c111840907c641dc1a04de7930227244a18a35147e0cc411782bd0aea18fc3688181051a1f4c2cc87f310d9242636a83410c0123e60e09040839f073c1e5c8e903cf1d0446641cf828e1b6c0f385b7039e28d20f3c07521ca19246f581e7044642020e7c6db049223a400b806f0036010403a81470aea18441e588f904460c9c2d7818f039e0c4c0ad8f7b1f0224244908205015e3bda484c15b06260d4c6f390e50c92420247cc14707961b6c0f388f91391079e01f803d0032005c00e804321ca19242a88567210215842ab81250812052c1f181e70c0923e64748147079623e42d78a3e91f3250c4cd832d061e0f9a1e5c6db1bd627244a186891402244a0e7c01b002e073c381891311f223ec47889090c920c140e08231065a18fc30282e907964272705c64b088219826f5c33f0c01379e30885750d461c0c4a1899b038208c417487df115a21642c4481b9102206a1f3c6110aea1a8c381803d0086266c6ef8943038208c417483cb0fbe22b442c889f0b0e1c7428383e7080e27a220dc41b002e00742a890ba9bbf266c4a181c104620ba431f909c9403056c5004dd58462096241ec6b11079371e38481c1066e0ba26d8c143080d368687f89e48d1300f402086889b3700fc0208bb584720c5c13d4a1584b2217e42f88810f91281e0df830321f1280635385750c2a08440dd830d0b12077c4fcc85d112e1ed24f2c22f057a0a3243ac5f90cc11efe3df87e490df14b42494869a0a619ca41ec03f008208dc16882788e0301b450a809e8d17095412b835c8d13071c33bc31b03fd1806324873485cf21a444b8818828f180438691110b5e051c020803d10ea295451d86c90c761a2c38889970e1e288c01f803d008615d438086890bfe19dc20189e50c260f3c2788a0d0d4a113c1ba85090b0e2164456883d10de220c27b85e705ce19ca43ac875028e00fc01e804322221c3c38687010d1217fc388867713f2100c27887410d3e18442ba8a27133627a4508850d060a0dd438e8b5d0b0d27e68888147007a0104300868a90eb051c01e8041222218045da868b8cbe07ec222803f008616bc2ba870f0e1a1c0434487110cee2804309868b144629544cb8a3b12220f3c0df863b0bce21d44408843088213c44fc8a0d0a8642aa345c613007e010c2ba870f0e1a1c0434487110cee1a7c3458a069b07220442f4a01807e010c2ba89e913be26244f288ff13b218ec0df86110d3e0c2c22084f1139e28042a183d10a16416c8624bb5828e00f402185af222217fc2018bb51389281e2788a01931a240c4e98a11140e280418581bf0c760f3c28690be8d171a7c308803f007a010402185750e021a2c33b83750a1e161c6c18dc71c16217444b88a50e3a0bfc0ed825704f623d25dac69f0c2200fc02185750e1e1c3438086890e2219dc4d789c9130a26dc4d0863b079e143427889a906ea113c2c3885910ba22b444b883d10de229427b85e705c61c72278c4e7092d051e2e191110b822ed40a384f100f502b602280ac8ed3223c3b4806c9b2f10e4887806c9b2701b4889815c96bb217444b88a492ef20c43c7c89b0f1d1f9e0e0909e8cff43f442144f18bea1a7c30885af0aea1c3438086890cfe17fc33b804f009a014c21584f105fe1f9c37e84cd16ba375431e8971072a3a8c75386cf21ea21944568859113e161c38e83710a0e0fac23683ff09222752144c63d0da243d44338289110b228c442867292e328743a089ac8fcf17fc02685f500a610ac028804f0e1e1c34345867f0cee1bfc15a87e712e237ac6c98de7081e25da4b8c5ff009a17d4029842b12e22d76386897793fa25ce3a089a692e325c4028804d12e60a1c714840f1b2d25ce731840f1b3525c602980511cc20a1c71347e789a6260c4b9897712da18ec2a184e312e211441ca882e89e317fc02685f500a610ac028804f0b5e1a2c33f84f1056a1f9c73f8e591b42387473c8ddf050e246e207896c8fcf013c33f868b00a20ad43f38305222e26e23f3c70d0e22246a278c69f0c2216bc2ba870d0e221bf427887e71237267c3a089868fcf014418287e689e31a2402780530cfe13342ff804d0bea10ac73f8e851b4239e46ef840f095227ba0a3d111176a1a7c30885af0b8616142ba85c10cfe19dc48d86ff09e201ec0a380510fcd051e344804f0cfe014c26680250e1a1c4433b87411baa28744cf844508820c141c589fd0922125c1ca81471cf12d3e5fa8b5d06122d3a5fac30b06262fd2278c91b0cbe16bc2e1867f0cee1bfc34f86110aea1c3c386807b009a01446ea84f10e8228a450989450a1615b46d84df3807611c46d480e31bb320cc3c2c89d0f0937565208741137136d65ad830916d936a61d984dc942b1dcc3b3491b8dfa)) (q (ReplayFast.packedGroup 6 0x216e38390aa80030ecc00045878aea161a070c03701c1165e2bb859682bf00e40af4161807205820aec03902b90df601d837c86f300ec1bc437780760dda1bdc03b06f5027601a809c813300d404c409b806a026a04fc035013d03e602380f881ef011c07b40fd808e03f207dc04701f503d602380f481cb00dc07240ab808a02aa0c2c0490309060e0248182830f01240c340e7806e039a071c03701c50e660258398872f012c1cb439b80960e6a42bc8a310b51fde45687f68edb22b43b64823915a219200ac87b00291ffe43d87fe8f4b21ec3d2477790f61dda3c0c87b0f01202e43d8822901321ec4054759911e1d623fec88f0ff91e4e44787928f0f223c3c347f3911e20223e9c7f30fa51f2e3f987ca8f731fcc3dc436190ae0d82415c8571055205642b881490f32204873485d912e22523e3c8970f8d209e44b882690ab225c42e47e98fd22152426c7e91099200e3f4880290771fa441d48258fd22092429c7e91179203e3f4880e8f5f214c3d747a790a61e9a3abc89d0ead1fee44e87fa8eab226c3aa484f9136213a3d5c89b0f5519ce446867290ef222c3394873911219ca3fbc8830ce5179e43c85e68feb21dc2f3476f90e6179a1b0c7f706c11db63fa836080db1dbc03647678eda01b23b2c76700d91d6e3b2806c802b1d6c00a47598eb200523abc75700293dee1ba86130d4a0fdc04b81ff1e57055c2c548b7916e1cb277bc6330b3315dc2cc42e98e120ba2178c70905e10bae38482ea85df1c24177471d8e061c72396c7050e5913d638384f489f31c1c27c44f38e0e13ca27bc70709ed16262ba85888b1715d42c54909809a2422366c70d0d99180638686008fdb10fc3f647d18c421f42753c62f21b50636310818c828f1c2c0a34ea38e2240f2742c70d21a139fe38590f29cf31c348724e6b8e1a4322731c04f2105055602881548b3f069c2cf4e61834a424272cc70b2069394e38590d49c9f00fc8494e4580a6422a718c70b209138b638790869c531c448424e27834a41f20c7c051031d06460288190832b01440ca43a380a60e8a1d3c053074d0e8602983a0873f014c1cf43a580a60e9239bc70d0e6d1cd638687348e731c3439c47338e1a1cca39dc70d0e75171e38685c6832701440c94171808205c2280c70f0a0113fe38784fe85fb1c4417e45058e1e141227ec70f09f9140e38785028e471c2c391436f8b020dba2d3c57f0b4d040e0278102820b013c0824e21809a02ca057c04d015d02c602680b0815300f405440f1807e03c2080c04f020105be020816e82ef01040bb4173808205ca0bac04102e90e2e021838a8713010c1c4438f80860e3a1c6c04307190e46021839085eb1c4417a42f78e220bda17cc71105f10bee38882fa8b2715f42c947278e161c9a392c70b0e491c8638587208e3f1c2c38f4e1d8e1e43da6f9c051218d379e021903697cf1c345f347558eaa00526efc70d0daa2f9e2ab8732973f02bc046808f0c092d265cf8b49178a084c5bb4b49843208745a44b9f99d22f9c1088b9e9aef0e8c2c0836b0d252ed62fe81cd03961a4c51ac45d08be00ca04ac5fd0129289e0878df2812b17ec04a90b0931f3e747d882871ea9242604780b0918718540ad81de9143014c26444f18d5e13c2435c4e900f51fb632583d308591f86169807a8fbf013c02882b88fa3192c21f86608f9315dc31f86d1030216620e7c03f0086073a3b1c7630fbd1ede33d84b30dfd1b3636a86008cef1f241f3c8810f6d073e2738492831b00f40218445081101be47487030b6e00fc0208147031a19e42bf868f00de0f9c0e789b3124226144db8677128e184434f883d04f609e44b382ff05760cdc11a81810da21c74146841b8f9e22920e7c6810afe073c1a086010e82106a1f3c06f031a23a42db814707ce1a8c3408703136624844c28611061219dc38e889f115a1f7c47c8329067618044e446778bf61a3433c803f007a010c28384070932268428789a887cf230c474830f00de0634340857f0b6e051c33b86010e8228fc4cd832d07ce28d233bc8e90e8206342fe8041007a01bc12488e9061e19dc19381fb041e1a042fd868d0ae615fc33c80430b6e00fc0a38143025643dc20384990d9a185c30889da8d9b0ca418786a30e061b3487285650dfe0aec1ae87ed114622843f0871d11f2263c285898c8d9b28fc51389e9079e377a33bc68d0bfa19e401f803d0082010c03a8e731b8207fc36682231c6e1bf410884971d0611c448142f387a240e2037c06f00ea0634863857f007a01041798921136e19dc4a3883d1c3a0c544b3822311f6060470a8d7703ae37fa33bc18d0afe0bcc4db892100de01d4863803f0082092433b896705ae060470b8db904aa37fa33bc2f3028e06343408deb07962722179c18d0d0217cc2fe88e9028e0bcc3a08bb521ca00f40208075210219dc11142f3831a23a40a382f30e8219e4340824900ea0b5c37f85b70afe379c2b290e48d9b00fc0208dc11c0e095472b42f391d2063434085b7028e37ac3a0830f146a0bcc18d8943008201d4111891302b6084470042f38bfa00f40208e0703fe056c489418d91d216dc01f8041028e063417989090e8226cc4908985128e15d432181c1067620f44b385af0d9a08d44db81810b32219c43588a311021f843e8909b051a0bfc15d82729213) (ReplayFast.packedGroup 6 0x218291bc5510e6548d60d88176a4670f0c1c85231845e1fda917c45707860e2a916c81b082d48ae38686e1245308dc3495227837e0ba2912c6e50d2544a6348920b22520bea137c26f0925488e2c88496a44305b431481f8a43f215c449521d840207f40b181c900653cae1b88f2aa4370e1c24c52178b02485a90cc5c300de01ea90bc3a90afa3aac1c683ab1d3d485606980d524271bdc3788692a423082c0c1520f81aa034c349520d8976040a8acc47101860392204c5c922b2173a200c4090bde1002905c24503960bea904c0e105921f6c3c5520787560d7c07191e506ed48163c780f4a40700d405e875a8973168425c83a2a40346ec3b251ff8be2180c20240018002026a8fec26901e147ee0ac837aa3f318742e551f78d76164a07dc06b00ce103c1cb80fb23eb203c3cb442f88e20d7c1bb4429885210ba8f9c64d0e7547c61bb88030ef147be8f280e2a3db06d411451eb877a0e928f4c6750d0612528f3c5e90bee10128f2c8030f1936c62fb85e9027e36c28f1c5f70bf217a40538db103f9478637e85cca3bf06b40ff51dd80f208a28edc6e10e6d0ade35b8726855f0adc34282aea3b306dc1e486fd0b9d475e08780c3095203e28eac48109121a4a3c3c1070186038c3c380aca3a70e441c484eb004a16fc43551d1a1fa21ca8e7c243047a0b6a3c3c7870efd47362c8838ca397035c34951c98186038a138c1b1005a033413891c78b1e05ca8e2c5910b9d470e070800b01311e9e3d3815ca3830a8414a8692a317462c0714851818a038a3c0c78110a146fe43d91bd8f2246ee3c280e28f4f1e9c3c551b9850e05340c251b580fe02b48da877c8f37031c08c80f70f261e6a8dbc58d09120e328dac773013546ce04380b0a3631a3c34082b4a35f06b40b951ad8d7a03bc13b827b235706bc0b85033845e0af412c4bfb808640ca5bbcc0916ee0c1c6394b5997f60c0c5ac4b6b861a0c045b551a9810e02a28d3c5312245327635286a70d3230925b4cc9d16d146964348880a34708d444b51a184ce0b7a8cfc08501593f361da83b11f99442e885882ea33b0a6416e4b69860a2da264ec311060632728cdd19b18921aa4698519b8d361a746145199946a132a451c3b71145465e0a6815c969f07b40b84b4d8186289a444cb4f11120c141878b4c85f3071c17c51958e82334a8c9c0e10f0a1e428c8c22f2291455e3509156a1b71a8486d518f847e0cfc8c09182a31b0bdc17c86850bf21cd28b6c61322d9462e3bb878885d708c418082eaa3130f3c1fb51738db645ca8c3c0d10205431e16890c6a30b071c18d82f4a3071b8419f8734a30317e417e517f847e1a4a8b9c6b122e545f635e8692a2f7056c3538588a2f319ac396517786122202863c237218d45d635586fea2e70b4437f5171846e0b4413a516f82b609628a7c617229d45b61ba858aa2d705b413d51478692451a8b4c3171c51451e18b9146a2cf03bc89e5165835a08a28b1c3d10c8a1062871c6bb21c545865da82faa2831cdc39c86852281457e2f084f2a2971a8c30c914aa2bb1b5439b515b810e00ca63fc3d118fd456636b85a6a2af185c38e515589aa11da8a9c617212945460c0820ca29f18645bf514d83021f2487fd0ff0519452e189871ca29315dc3688886a28f08e417b48ad8c8a22b28a2c6bd01de125a8a1c60303f919ce3e58672a28317e417a513f8d7a03bc24a513d8d7a09da89dc4a9204d0dfe1bf8490a27308e413b50f3863643ca89bc16d0c52164a89ac62d064a1c9a899c44d08ed44c61eb85250a0544be11c8692a25b0b1412d408d811a02c2895c1c71c5144a60e690cca0a70f5c829512786ce0e22892c6dd0c9a1cca891c62f014e1012890c6a9110d1fce3f98820a23f360c2c3511d88aa1242818c1232061446e1b1839e9053204c4144f7d8d32114426a8f7ca23306ac2e7511783564242889c5330ae144461bb880300d9443e31286b30e3d22464118890a2131d7c43b4f7d86ea3df287cc08b015d43de0d782dc86330c641a050f5836e1722879c1c705f543a618b82faa1cf06cc16b50e58a5a1252256c4ad105a21025fac61317e93df62848f7d10b5438e0b68274a1c322bc41f885aa12b425438e50db8c321c7286ac02b015d43463ab877ca1930c741a050c78d6209da862c529070e114c26f86b9092142fe31390e0a17714cc39150b98c561c7a855c08b0161427627e909b8bde1c7a849c6d50e65423e2c3908b88ee20ac43050878c22161a842c625212d420e3288e6a8a6b18ac29a871ea0fb18ac3925079836a01ea836c62b0a761c7a82dc4510a1a41561e784f2a0a7146427e4be78ca22f9a824c5f70e6541060d68176a07b06d42e450378c4a1acc81ac5330e3d40be2278fa387a213ca7bec477104e21026f5c02f0201377e26484c708be04025fac3750b0d2ee6308871c973f1b5447cc6510e6522f63288dde9033206441684ac915b06ec43c44298bee10a2451c3630745216e1e7885a851315dc1444701806a1c02438c3cd10e122760219078913706bc83648978e064152417c04d173d1f7e2bb882e89371f7c24d45d78e1e40ba2e9c5d30bad225636790f4911f1c3c871488d8e1a43a2445c1a3211d22261888bf48f6f1a0c3db48838e1a37aa440c70911f121ee0238bb885db1c2417640b3809e02ca432c62f2171))) (q (q (ReplayFast.packedGroup 6 0x30401792550dca1b6c373931f1f824c847de84a901f21e443c29295049209a4798915901ca3eec23391cca6430ef41d1531f81ce4c7298bc6d71eaa03048de5255848609fc36b8f55032e03040168e371c7609c4798931702e6163c2c886931f76117c22c9255263b1bf498c53179c6e38ec1388f3104fe00bc124826105a2117c22c91cd1f764c5c7e09319879213aa98bc6d71eaa019c0609159240a1e0a92acfc108e246f236bc1971c6e38ec36b93171f620a741509254a62f1b5c98b8e371c7606740d08f9d1f020ab498c46d7832e4c747d886d705ad46ee26c91bb10654c760cb802d033a4c6e8488f9ca6334b6c907526ba4d6201a98bc0c904923cc40cb931925f91b5e98b81971c6e38ec36b829d0dca49567ce931303323e0236bd31701aa065c71b8e3b24aa3e740cc86d71f0149560cb92548daf098436b82dca62f09240648f3100d6019c0cb80c11c6e38ec98d920f0d761ac498b85caa637032406981970cea09dc15086f305b94c66035806701824c5e1de83c707920f0c7de8fbf1f823eec23880e50f121ffc21783eb07da4c567e181411d994c4e06a802d241e09848e3531188ce11c41c48fba8f030d8c1db83888a9302e420984ef015a1e042a4530d827a4c347e1530f817a0fb404d530d8272049c7668f75017a0fc4985c08101354c261d68396a60f06dc03d53058a424ae622a8502a37b041c8de92b8a6071b8439a530187d6481a97cc0b507da104c8da4909a41e040a155c2a505561a4a477c4ab072d23b6064810285230a6c1488692909706c4837484991de23b403d47878ca21ce208cc74b15b5039e2b785651f8a15ac7e18e5309ca139c26f846702321e1c07381b71f7e3f1416f82dd0d7a08dc13d804100f601340298eff0852104c46940e79e623efc7d8810d01ce4bec97e81031eaa030c071878910161ddc4248ecd007a41bc7de84ab237d21261f880bd01364be403f8fbd1dfe014c0588bfb08163eec1d8843681cf3ec4798810d036206ac7c0827304aa039c3c1878f109213bc7ba91871eaa263c95c478782323cc42b78fbf0aca3f142b584df08ce115482884fd09fe24248c381291dfe3d5476680b500fe104c3c34849909230d208cc467024e122c7ba81191f752126600874b186504662b28fc50ad63f0c277856f1f7e0ec41f59301109621243fe879906ee00340088118a603159428884ef1f894bfe0ce81991f6209a47c052fd8032008403d52fb802e007c03d426184d6098434952f9875a103421b51c38ee6470a97bc01100160fcc8f8809aa5eb0fcc04d52f386ca0e2a2cdc88510ce166a978c6d90dae0e8a977c26102e54bb60db85ca84c703c4131826d0d254bae25b9186a5d316441c551cd87864732934c1a524d14b9e03c80a900560e22900c03724014b9635a8722a5c700f403d52e18ff6201a841c301065a22022aec55d21054b7e1b3838e9b5312a407b483980c2018c37682cd107236a296ec0c504aa03828e2c3c323894b6e2c79088a5b3053402487650ece1e843d787db02ba060c10882c8a5af038c6eccdd909ad4b5625f80d502054b4e0688100a5a310941cf52cf833205340b051bf820e030c8df52cd876e109488d52cb80760ecc87652c9810a02aa963c62d0cf20c9439052c590ae219a961c08b21614af62fe92bca5830b4494952bf809e01448d84dbda55a380c72b82571b794af60ff91af03f94aee08392b9818603d295bc257232d4ad604380aea567010401e81fea563020404c51af8afa160c8d752af817e02dc6d552ada55a37041288db6a55b094c12a8e06a55700ec01c8e089b2705346c952a98ed21d943ba91c38f0a470a953c03700763712952c269252512d61dd84b4a547197c87a52a1818a289a94fc65321e94a762388dd0a537370c2388e8ea53303dc4bb84d68fe7128c3f952978cae380294ac1b705bd4a4e2be858324fd4a4682687c4a51f1ffc3ca528d8d021a342bf8581099a132c20e83a0a5170f242e552898afa160c0d88172a11f184c1ba908ea50f15f42c08487071912d62bf8581096a0e8a6d0c6d106621f240c08da0a50b0efc1c54121807e0482941c57d0afe01cc03885c8a503063c15a527f835e05ca6f8ceab1d6e12a46f8527d834e063a93dc3951d2d49e60db82d68243032c04490b0823b048408e80328ed71dac26b47f3876a10341cb87f3086d49de3b387db111549d61d7835f08e20e6426c9273901220da938c4bb077613aa937c363071949b63ff8836898b13042628692a4d71e140705269829e05ba29ac6b50a692eae351869f1755091612281cb05e9445e88b85a6a4cf06c42c952658c4e0e042c952638c5e07fa930c6990b0d497e1eb85190a0142d634890b48baf180c0e581cd0bad497622884f88b8f0cfc2e3523b86ea48ea92dc57f0dc645f292cc49707fa12528bec45322f9454e82d850d22a519ce0ad8672912b15dc44a4e7f8d5639fa92bc22f0da61fda92ac02d2121494e2a8915ca16b14141f090b4a4a3116c263439d873a1b8c263517f8db645fa927c62903f945fe388917ea08b1ae48224e2d8a9a38b290fd21f0b1149360d68222a49715348295249847a033413d5247843a077a6eac2c51ba9491611f82f4a4871924735524190f221ca91fc557224919ce819822f0ce548f66c18842a477161c1fa9239902a) (ReplayFast.packedGroup 6 0x3b3477f842523650ff61fc8fc2858f0e7c20e92d11f7e02e477f42bf8aca3f120e9c40b081e02c477f40839e62008404182bf021e074a15fc0830042074c7988083005e0774060826d1f7e05047e192fd077a0f0c7de93011f7509b61e392fc83bb119c238846f1f763f0c1e183fd0711074e1388fc081073cc415f8ecd010609b47e0810f25fa033c06083a9078e0a7c90040e781ce13aa07dc0e724e1035e1f283a90b0a0dcc1c58fba81070afc07d8f811e6200dc06780c1005e38e471a8e371c76119c1368fc1021e11c4239846f08d23eec7e183c3071a0e242c683e507f23efc05e83b521da1d943b487010f121dcc41081dd03a6038404d824f0102020c7ba80d901ae1a4c35f9241087618dc21b42bf808e0afc7aa427187924b8a100c47126220ff47dd41f783ee17c410040fb9e6203ec0178467239a3eec23884751f8215ac7e140fb9e6203ec7aa8595057e09c406780c10042006416392011f7601ec83783c71f7a3efc90380bd07d64c522cace371c76043c0868fc11f624c4c25e931e857f00b4017804b00920afc7de8f9d01fe0ef42d283a2858f00845fd42bf809601247de93291f3909c61d492fc81f703ec7de801920dd03ee7988107008e00dc06780c1004e008400c802d005e03ec1368fc104e23eec1e191cd0b224ba423390cd02e6092435e80e5092a49643c483f91d9a43b414fc0bd1f7d09c608380c1005a0d7c238827122b209240b9858506f64bbc3fc427181824bbc3c140fb875e0eac7e080fb1f7509b61e492fc84d747d41cc40fb8792009c0108019005a00bc71b8e3b239a16448668173047a475444e921311361b942e540cf805a065c03586d71eaa09ac7d881a11f02033c1de83c907863ef47e08fbb01f63cc46ec8249057e05cc2c282c681f71b5c7aa826b1f62033c1de8fbd07923f0425483c31f760d7c1e38fbf03423e040ce8f9d00d6019c0cb80c1004e00b471b8e3b04e2168c0c8827f01f21e5407d88091dfe0e5c20580b0819f09ac7d881a11f0206747ce81971c6e38ec14f80cf04e219d4136429f84d63ec40ce8f9d032e00b414f818e858f11c41af91d7251e0dea14fc02f04d63ec40d08f81053e47347dd8f31033a3e7436b8f5500ce16542d28fbd0b423f046ec84a9058e49d22d0c02f04d63ec40d08f81053e47347dd819d1f3a16947de835f005a065c2d081730b56165427586d71eaa01ac03380c1093a0e64407879701ed1686017826b1f6206847c0829f239a3eec798819d1f3a1b5c7aa806b00ce0304124823d04ee41ec35885950b4a3ef41af8dd91f8213ac24e926b07310a7e135829f047a44f214fc021003200b401390cd04d63ec40d08f81032e05cc8e3859101ce125a136c02d2122063c121922484d7008400c802d004e09ac866829f032e00bc71b8e3b01d63cc41368fbd077a4ca47ce81991f0228d435e82610b421bcc25c92230b9528d692a8173238e488a136c29f0dae3d540cb826d049249547e084a9032e0a7c92a8fc104d6119c035806701820b6c37491ba84db03741358467053e1b5c7aa806b00ce065c06080e50f1a20ec1368fbb11363f0425484d691370f0c0178e3b0dfa4c7c8db9255239e09ec92d87ff8b22172a136c0c100ce09ac23380e50f121ffc14f86d71eaa01ac0cb8e3b06be37641bd8fc10b0a1bf498f83c924aa172c8e7925a84d70a7c36b8f55032e00bc44d8fbd146a092411e826d1e6209ac13d91cd1f7637647e086fd05b909ae51a829f032e00b41358f8103324c6a136ca35047a0a7c0cb802d1c6e38ec067826d25fe1a4c7ce85a303213766254806b00ce45642388dd8946b28d444d8fbd053e1b5c7aa806b032e00b40178e371c7649547e084a923f6161498b81911f3a06647c091cd1f760d7c9928f3108e20dec3fc88050f1e0e640be91d6a64b033437982daa4db49b426b5317832e0a7c2d582daa5df1e3c6d451fb8dae3d540cb802d005e38dc71d81731f0206647ce81910b2a168c0668f3123f64c9292ac6fd05b547ee1af806b09520e6440387850ff647ea51ac29f032e1be416d489ba64e1ba414f86d71eaa01ac0338197003200b40178e371c761bcc1de86f90dfa4ca40668fc11f3a3cc40cc8f81239a3eec2388a350b56226c977824922b21e0c3c6877b10764c5c26c4a359f821b5c035806700c6009c0108019005a00bc71b8e3b07420e8c205849d146a132c26c8693084a20c406b8eff0ef64952994c5a503214c9e14f819705b94c5e36b8f5500c600bc71b8e3b093a129c990839f1f8a168420592d10d263bfc06c9255a33e3dd283ac3bb00f50a7e00c92551f0206647ce907524aa3e040cc8f9d053e009c0168019004200bc98b85a5264228d436b83bd0742154c26553179f7a49547c081991f3a0a7c121827f0dae3d540358067032e03040138021003200b40178e371c764c5c1e4931f093a28d407c86930f2a46dc4049326a62f3ef413f86d71eaa01ac03380c11f8212a407c879710764c5c23384d6a62f030436b8f5504fe019c25480f90f2a20243c8877324aa3e040cc8f9d053e090c0358197005a4c5c993cfbb06be0e642ca818ea3f701ac033915908e247ea98bc063005e38dc71d83c3071a0e242c683e5019a1a4c79880d91eea4c5c2378fc307fa4c2c76653259f764c8e1e1838ca4ab09fc36b8f5500ce)) (q (ReplayFast.packedGroup 6 0x36a28eac199256d46d605a91b4a39f06dc5fd442f875e10ba8acc10b22b1472e0db91e08edb15e43b643618af20d82247c1b1091d108e2118e2082e706c40b947df86461f7a8e3c1b1238d47160d891c4a39306dc92a51bd87864ba28cbc199232d46de3049260a33f17ac95e48958c7a22525a7c1ad169d453e305914e90f7041c43d506b836641aa441c6e1110544f61db926ea26f0f0494351338dba47ca88dc6bb226d17b61db911a828f17b40a34e61829e3982722c3b71c89389e0208e26a25f1b7488b5107867e491211dc23d0475046e1ec910702360bea6eac69d1ba9424608792d6a0f70c9439250578daa39e20e4c6bb02da219493281c9038a00cc11e80e904f5411629d910e8dcb1b942d341ed835a07b411547cd910a1f34146475b876a02fc3ad498fa1e6088a3ffc301131d123e1e187fe890b121424786929f7f128c7df927309ad3efe251840d072d3ef6023810b0ed110de21190aa82e716440b94377882610da004c03b0ffa1da400483769f770fcc8da4f9d840a4b227aac02507193b362f485f903f138ee02183fb00f600941c54e39836a415a048c093012218126ecc1ab031d08ee11d8032946b192c1e986210c09263e11890832522096a477c3b108da0fac44ed26d06ed1fb6388912e8bbf177c87e85968fbf14ec15b47d5a1e641dc3d3c11f023642c23c9c621105e1fb23bfc50f2265199e1e683f48bcf1aac83644d98cf61a0c37f44b989921b643db84c688e716042bf868d0d02131c212c3b907410ff658c8b010a7e2c921fcc61f212d0b1e33486670bcd0afe2c0857d07190a7e30485868403116c2ac84fc83bb18840da865f17f60ffa0e9c3950fbd03ee06191bc81cf0ec41af840d11dd035e08391c8819f0a640804083a1da20dc26d40139c6e38ec0418079057e3d54009849d019e3f0490a80e6819f004c24e82c7057e3d540648f31006e03447ba808300f2033c01780d701f60ff4988846f1f7e0f947e182011d9a02f498587750ef21da4412804b086e11cc7de40d7875e035c7de40fb857e3d5416380c91e620304071878d1076020c26e86ed1469004e16382bf1eaa032479880830182004c7de80d7036206dc07d8f811f623f0412a81d301ca1e3441d86ed09b1074e04181ab1f3a01240098fbd01f63f0406b82c7057e3d540648f31006e03447ba8079019e00bc14f81dd26221d9476683e50ee64c2a06bc02f057e3d5406a80d3084a3efc03282c701923cc40688f750106033c0608027035606c40db8f9d1f023ec412a80fb1f820ff407287890eee1e948cb92cf03a2035c98583b31d9a3eec1fd80a881f70afc7aa80d301aa38dc71d921301f5004e15f8f5501a603540418079005e38dc71d8013075e0eac7e08fbb242646dc07384bd241d004e01383f9004e004c0e98415113a3efa009c2bf1eaa012c16380c91e6200dc06780c10972004c1cb8807100a1e143ad80b91f7e038c1fe856f1f8112e602582c7057e3d540648f31006e03447ba8083019e12e41cb835f1f7606c40db8f811f6209543bf90ed0f124b723bfc2c7057e3d540648f31019e030401380b9016a3efc76683fb015203840e887a689730afc7aa80d11eea021402582c701923cc401b808300f2033c060802f100e20143c287570eb60d7c05c80b51f763efc76683fb0712119c07142c7857e3d540648f310106043451a42bf810601e471b8e3b0972127415f81070212042c7988fb11f8209b407342bf897212740418079058e3f04073877f005e4bc415f477f8efe3ec425c849d010601e41638fc101ce1ba407980cf018238dc71d81ab03621bdc4c78f81019a3cc412a82cb240a1f523bfc1b701050afe7de84ab057d036606c91ca858f020c0db82c68e030fc42d0c07f0b410b1e25c84a71f8a12a47de802f010601e424e839f083a3efc1da80cf008e0b1c3bf8f7501963cc401b90ed0f2a03cc060870101e91dfe25c84a71f8a12a47de802f010601e424e839f083a3efc1da92d11dfe102c163804701e6033c060919f0efe1e4c3b480f500723e040d781a5131d12e604184b9146b06dc7d8489b8b8a16563139044897316547e0810b0972226c79880cb027a04e47ba8fc31d9a02043cd84ef113b159c7e2489b8b2a3f0408584b901820ff407187830f1e226a1fec08300f200bc238846f26220ff47dd489b857616547e0810b01e6020c06080f90e0306ac4c745a1816a026a2cac56f09733efc25c81070212042c7988fb11f82165471d8e3704da03a416c45958972041c7988595018209fc07e44b98972168479841e983d218122d1c40d261112e60238083019e030401785a30f4a1c0443d84b90f223eec3c281ab036206dc7ce8f811f62053412a816101ca161423393228e0302e436b8efe8a8f13bc2a346d7804e02ba2d1c79510f512e601d83b121d911ce205839e884b0ea41d68fbd1c6e38ec1d883b51f7610947e0408381064bf2212d1b709721a4a041c08307923f02136c6f50df60332041c3a904da3efc04180c91eaa011c067802f021610947de83b71f7600ec2d1849d094e3f1416384730ec9168e0648f550216168606080f70b2b1e44239c7732619109604180c91eaa042c1368fbf01824bbc3b8930c87f302bc77f429f88ce11c42378fbb1f860edc3c0820107f20a7c76642c7858e0ee47df80bd0172) (ReplayFast.packedGroup 6 0x447e88f8872a7270c8c1928533221e1d145308745151e4e4c56b53a38c82150c396509b89fe140433d909a83df19042a2872c83cb07940f78604a3a315dc8e887c8a74343f43e4524f838e493a9cfc1c704454c4e34d857526254e660e090faa71f41344405365a7321c7a992c7c9258a4e3a3c9c64b0f254bbe11c93248ab7156c1ee92ef26c943ee17490fb0e394e7633d85ef0a054e6e3e3825888f71a6c23d5313a59e4c4a9ccc67b09f94e5e33a8600a72b06043f187cf05194e4e19c9384a2bf229444f888721ae457a9c8c1c121b54e3e34d8bf48b3306042cc538d9c4e0ad29c5c609042645ec9c4c9f911854e1e0ad917b10be09722acc31d0ab14e1630a9204856f0c8c15b5383910e4e0642084f2a40b481c0ad9204a6ff187c392537d85de413442c537b8d6e0c8c39153798d6e0c8c39044f7a13e13da86dc645079a430a176c30b05da436a998c3d126614dde3708600a6eb17e40fe53738c4607f293bc1a324ed3e769ac88930ddd0f8605b8f9c86431adc31683210e410f7e30183df07c24acc01953718dbe1a4a9b7c61f0e3d0bb687d82eca09313fc280868320914db68219345207545460dd821122a1156629387230cf619f49b64201840217dc2ac536d8246149c17d86030a05430682692069fe315dc31f818121813dee4098d830aea184c7f88f7aa0fb39e429e885b1086360c5fa45238a4641f29b5c543205d4da644993598e12410c9ac5315a4c218540ad835326291d763ae8fa2a6cf0ef4264445d8996132422e83a0a6cb156c47c53638a7a44929b0c317249549462ba9250a6bf0cb493047df8c561f7a9aec3290c014d6e33c87208ab315647355359a68a221298fc31f0472071c3ea886502c6046a07ac0c3020e03d2899d31f22654d5e1959260a20f071c88352318d8e48c2827c3c10721199e827866685e3113c1785355808601042c953538dbe131a96bc44f25ad11ee226847aa6a31114310851926130f5c20251f782da47dc9848ffa976b1b9c5da534f869246129a6c50f0a1634029a5c5fb0d254cbe11a86a1265d438e18f90e2a6931a843819347889a49d29a2c5e30ce20ba2997c44d265d4d0e079817905714d0604b81e0a67f1294443533d8a7e0bca95bc50b256d43a611c90e8a67719ec281533986ea199a99bd29b1d254cd629f902ea6670f3443c53318c8a21e2997c6d3112d4cb602880530b4d468e36391a2a65729ac1088a8289ef113c27b5329829e0ad2993c14f031d166631986c30b31464e18b921881eb464c07a5181806e00ec23e481d8a96213c40e45c7847e0cfc8c085c6a64b1aec8b052758aee49d298fc53d10b54c6e1ee854f0a014c5e2198666a4a31c2411a8a070da621a28b8c6b122e148e687e8894870348e41c04dd58c360c0434d815b06ea375442f858aa313153492843818a1246220b7c031070205ba98ac1bf0602077c33b8dd4a2ab11348aa52638d36498a989c375236d4c461808dd4a61b0e34200530986e2037423e4ed99db20fac76b52d19cca21a2178c2f11e7d49d63678886a14f0834853859882d314c40538168a4c715dc361927488f7135423d4ff1837221e221ec65108790bc63848841108e221c88085e305e13cfe28492d09e733fc479c8f3e89ef0f4427b41698c5e17e48f39263256605a482e443d87a610f21c4c36707110d962be862922360d941c441f7808200f40fb53018aa2497a1c4d11b07860e22683c60d0c12341a97fc3d308094bc6017812481b30364092516b95920c0c5374ffb8d7645aa76dcffb07da3b6a964c50925914b5e2bb92d6a25706cc11150b582c607fa7f8cf3f08de11d47f84f3d966e08645434f399e7211b479e4c67862a44aa5f9cbf3188e0af46334bf385862fca21ec43d0859175e2eb90b505f54bbe3418504a5d32ccc5588181150d4b762bb86d125af06043e652c98d4a0dd496492d1889e0f3c27b52cf8fee2162964d23d0b150d961b28604a52317a42fb83fea0030d941c74fff83660b725f4c16f25220e225a5cbe916962e827fbc1a9031d2fa610e821117d13d768008f5d09563fda049c0930112101279fcfff1e7e11c47f952b7889e13da69fc781077a4ada1b6c36d08c934766a78d1d0a7e34fa5a5c21916954af608084d0a56f499c2e65291878605ba947cab106622a1a943c401080a010c1ec52758e0e113c4424bf3858a2fca939c2dd04f105be2c9926702dd49c63118660a4df1d2c3a08d3088c7184434f858888c31474230811d09fe140423183e10065118623083df09f90dae018836b225d49b611c90f29e57111405391ff08023cac432526b8c96153c21652658c46071c0fc52618602056c90392911ba9489e1808609244e1d8c903525b8c3e18b45c55255861a08440dd88c2a497460c2fc9106a48f0af41958fe0a48b1b5439a522782b606fc9235225877a0e7a911c43d07a6469a90cc51d2061482622d924a911f1c942f7888ea40f08c41839226a40b1a9c3f28d830b11263e11f898e8b3715dc2cd51fb8b8248628e9c3c123a545863889160913b0ecc44e51bb821e46ea8fac10d24112ed63888bb49aef014c6bb48718c1a21c20e4c31f03910dde1da83769f7702d47dd477f8d421dfa2a4c0850a912da63898b68a25f193489751f38c3e41ea71dc3bf1c754786027807aa3af043496e4da98216)))) (q (q (q (ReplayFast.packedGroup 6 0x4d9433a85f7246d29fe2a885e90bde48dc34184fc940f15547354877a2921dba38ccce10e9e355a2ccc50b0a1e33fa171c2e104fe29fc5e182e30aa23992171ca070e962b5453f8bc305c209fc50383410c021a14882874b24862b4c17182f1866e29e2171c44d1786281c3a5869b0d8e1ba411a870904fe142c99782ff0e320c241858599079e0bc45cc82e316e215dc93188772482219c415863f17822e9c5a1861d23ed2dc66018b7119b6438c0db82dc8b33166434d86c7046a1c245de91d119512f0e5038749023129fe5e18a07940e29fc61f8d3b1646154481c4dd58bee13f269dca7f25ad3336666874f1a7530fe9e68a7f940e14cc2f0882914fe40dc170827f187e41ec56a8b1b15323754533507b8b322ba261fc551276219d4341909c94ff29fc30f93790a66443c2f08c3e9f3b0b0c1608c0a987f4e4c9e88aa4982f1d3c6a54b998d363e72503cc3f1732281c34d86c72486305c56f8b170586135481c853d10b6210442e86eea0730b8413f8e6586823a1260bc59915e12f065e087c919b5281e30f93790b321a6c81b853326de47cc33a8e790c0214f41948c1720fa216c56b8a69108e44045034c179cca2a425ccd393167e113c2cc869b0d8e1ba411a870904fe20a4299910f0bc20b6460b850917323e762ba83750c26447a5ccd3930d8e08d43848ce117320b0c9688a06982f4e4c6588c171a124d5c5c24e6594c64eec5754c3fa5ae113c2cc86c7046a1c2481b85330bc230fc9ea874f159a4c4c56b4c3f9052494253fd393105214cc2ea910f27a21786316907a8bab31143a78c0a8b331c2411a86c70d3617842cc83090dd2119c61f93d324864cd429e85d10aa20b04587844d09aa29fc377833726d11746227850b22be1c742e885d5110e210481c4c3f8bc21d249e98599046a30fc58f8551241244945898b2f15064d2419b87e322ed30fe2f087490b320c2434d844f0a164f148d145e1987e17849e984670dd2490c99a85511646119c9eb4c3f8bc24f4c170827f187e2c7c3a78ad48bc34f4c732844f0b320b0434d84670d8e08d4170827f0bc24f5c58b8adf09aa0cac1808f9ca7af14c431090371c6204fc9e44e65a5ae113c9e985990d361b1c11a870905c209fc81b8e3120da0c9433a93b10aae4f543a78ad714c2399456753d595b62c9c9ab8a6aa7a72f0c9c98b3f0b3214ec718910f064a4f469c98ae1165a4d5c53853c9888a101420083d52645414e678874f1ac939962ba86090c6e0f440df924099cb11143304c3f8a3230fa3efc3c109d516662cc87df1cca142c3a48ce515322a7c5a0c5511681399667287df0b32141c170827f187e2a6413f82e119ca17843ef869b0d8e08d42278aa3151e2a5c718832b27aa0bfc9ac4ce58fbe4e4c55241dd8c4207743304b419cf21a0c82947df8b32141c170827f0fbe1d2c2858b41187e2b525a0c50717861f7e3ef869b05c209fc5a085e127a2113426a92d7031a1f7c36382350e120b8456f88eb05860cac3778893110a4d642ba916b03922caa61fc3d70aa24f2427e45e18aaa1b7c9d8459999ca14c461f8599089a127434d84670d8e1ba411a870904fe0b649e993350a7a15449ea883f110a178473284f3058630029eac4d50d361b1c44986ef05862a3a9e9cc3f24a32a3c3a78a9e99cb14c461f8599089a1a6c9c98ce518961d2c6054ce59c62443c1928c3d181649445ad4c3f8b3230fc67287490e96127434d86c727a6155c2a88adb15aa113411a8709159e4cf44209349110e2b642ba85a915ad4f4e3a4874b08ce1ba499a8ada99cb30fc2cc87df093a119c3748ce527a64cd42a88b22a66b111429893190ae1339629887df09aa1a6c36393d30c92063422286210cc206d456f88eb05863394377855711262bfc41f9334a7a71f7c96bcb370e9e2b7a61fcbc316812f169c98ae097874e4c9e74b418fbe4f322cccbc5152e16643898bc28b334b5c5e18e3105fe0c9436f823524861554892873706521664433904305d2371c5a04599987e1d3c5d38599180530fe5d687c9187d4b5e9c986e905c209fc625853b05b2302c161832b068a3fb25e2c7df178a4b5a9e8c7df25af2c5c3a58ad299cb11142988571079201ea5e2c7df1787482434d86c7046a1c249e886df2486155439b9125065233941618bc50e92334c67193d317852f1611a87091789339634d86c7046a1c24672874b0e92334c67192d71785339634d86c7046a1c2459b874f178b335c5e28ce527a7113c8e853d1a7264f349e7c74b15c14f369c98b3ea797154482953c98d064ec61a0873682a7054c0ca482986464ec21fbc82907ed4f1e227844d1a714f1619b8a82a6ab18949aa4667879a199a9e1c7e305dd1e6e042879a9b8f08d46e352438aaa490a9e0c1c105d14efe1b1838aa77b192c2154b838c1a2e0a94cc10b25314cce30b9332a7771a6411a82c102b6481c183939b0fc54ee638481bf0c1e21e25a0c1bf16814e4e3a2873d27262b7a870d0e10e591d769d185430eb94ede59985a916554ed61b88498a767154c2b853938e861d149c983390a66416439287230d6e181c30f862d180a33749028b72a7631adc85d53af8a664dfa447c51b111d0e76229839ca75b187c705439d89be0e729d5d10f0e3e187c66e53a9864630129d3d10f0e3e187c61c53938e8a4e4c9d2c73d15bd) (ReplayFast.packedGroup 6 0x19ec95e4f21a0563c842079026a1df192c029804d07a643ba9a5c64d0dba4cb285cc6ab21714d261dd83c5084d3cae30c8f2a90970104425533581ca003c0b052bd809e014c26850d18d0a4af2056d0d101594cc63a08c6ea5c31d2c59a49a9935226ac03d50a9850e061283ac0c90201403e02990748fa7191411a832b0da60604449886710da410c3b087d31b8e42a485150078cfe224a7a3d0071e8e11c48074763a1061d8c92a47cd857a1f323dfc63f0f7d4b5e2aa873688c3154423052d1a5c20e62939d335116549ae1dc83a2a34708c435190fa91271b3c44945058e1e4d2c28246e58d921cb227dc68309f61cca0c5c18b0dc92d0e3688b42a243113c89042c7858e4e8a337c66f0cc619a43388896a1ef15fc2be85caa143229c6c18c02a00b184c34f850d0e391fd62ba8613079a1fd27a2c5a706d248923dfc3371b8e06043df820c85b706dc16d4c63836205c2626c28104f643dc13b4899837608447f848938c7a42823f3c08900651af631e85770d771dbc85288948d6f0a04020803f04f11a561408075008200fc93944af843a296a140c4af05021a52358cf4508ea401234ac6b126621adc33a92d723962c8a257c281266219d496886b123461aec35b86bd25ae192473c853d268631340bf81b52691074e31e81d285030a04358874b0e9212bc8d186110e064cc433a8be727364b442ba8adb14f22b3c441933d0fce2ad2140c6b111261d2c3a48281095f4cc433a8adb23962b52140d2d10d622264449874b0e064cc433a8be72736113436284d5234615d434a8acf267a14fc420882d10ba221c25782810ddd226635888930e962aa2449c6b715be1ac435b8c6325ae1adc998867523964e9c5588707266219d473c853d17ce4b449cd844d0d621b1426a91a30d6e1a541618aff150e0f443778899112622b441f926b14dd4e9e35b8b2298c71ac43a793310cea4b4435b8c6306821802631cc6305c632629cdc6b127361d2c9cd9331274e1ac26c9c0491b254e9e56992430e922b6a9cdc6b7162e1ac499886b724864b5a968d2d10d621d2c35e8ad0a6631ac49cd874b26622b829d0c3bd074122b62ba88aca7231c249c8414987fe0524201452587ae149227bc3d109ed4e6e99886b7167d313635b8af10d621d2c566433d8e9632c219dc33b067a31329cac74519ad4e4e582854116054da60f180bb03bd085e10b90eca6cb141c1905349a3e6088a9a1c85b10864cd66c18bf4915b185445653318d621cf435886b72661336e1ee8cdaa6631d1456f52d18d6e1af45854f2b837640ea358cf2b0d622b72795d2d11e561ac43a08b3c89634d0c258526383824cc2795d2630c924b448d186b10d7a1a5433a92371cf22f9c29e8f2a9ef70bcc28590949e571844381857516122bf459082f30a160f44421875f1b0622a438e82ff266a29b43118a850c8a3dec7958aeea66b1c0c4568a849e5714c47955325889e0dd4284847ca2f3188c76686608a4b14941ff48798e0a19041e688790fca22cc8bc82e8a6271e943ec52d98e7e2cd23f3c3d10c8a1f9a968c6b70d622cea935d26d022613e2931c6b70d62498c59d51dda3ba1122931c6b1166a1ac43a68adca4a3143c5fa8b5d0e39491e91c8842a3471aec35891a3165147de1de81b10b9d468e8d186bb23ed48f632e8604a3ef1d2c56b51f38a62029c31793c8a397192491b51a38d761adc595519b9ca2195c759517b89ce1abc37f516d8c92453636a9236a293216c91e8ca8a23f109c84ec3bb07450366248813d092d024604880d8a0f71ae41c3840124ce417281cc44508013efe1e393069f3b19d481a4e658d5640d272dc4550a2e13f212fc0dd04bd364e0cc8d92815701fc0554e59820a040436c920e9a83187c69dc6ab0e3d347e37d84b30d250e065fa8375070133963a78c9a8ce70c343394bc587a62dc621f83fe8fff060467347cf875e3efa363c0150f3a045a2eac34905f914568a5831302b64e6c4524513827a15c21cec31701de1af489c432188a214fc7d1426f8b2a0e1c1374003a532000c3b5428f8a7e454a0bdc17b178905fe3108ce482f74e4c17086e904fe1d2c0bd817f05b20a3c625832706020d14923428f8e9605fc69d874f0d6a175429c869d0d324e9a0bfc74b27260b8c0bf8b3f051b0c8c729417f905234ca0bdc2c306561d2c9c9823505c61c2417086c70dd209fc0e8832105b20d0c72d8d3b1782312c5f6852d06021a7444087ff03823fb45b887e50fc6358c3e387cf110e0964147828d01ae05fc0bd87890f1a1e94426815f0a2614543098451266235041ce8d1e9a774e4c17186e923361754699432185860cac3a59393046a1b1c190905314aa29645f6914d1ac616cc2d8807a9a0f0f3c43c4cff96f2056c605416f8c4e05ba66dc44124d50dde05c8376873b154c1ce41ef8d9607ba654c6a522d92fd63528bf4987f182c6834c038c2a45ea5e1c04d239d2e9e1e491ca8e3300e496c45d585c64e4c2ea861f212e4de46628c29065614cc2f0910f174e2e422eac2e3272608d460185391782394c88782ff06461c647ce85d5178628543a78b78980733143a78d2e97874e4c6758c4526ae2e8250ac61522f6056c50a4bc18a720c943168e58974f49846954b9996562ccc9928a8696e3371c9d087e4968708d49ca8dc694ff154428d8a7f0e3e)) (q (ReplayFast.packedGroup 6 0x38ac6e984a91c4935d62be857f078e4a8a067d2fd019d34c663a833718b1263e0db812105b91f860da90f685a715f42c193d8859f38346ba83ed1c110ac66c083f11d3104869eb812115c1096e6da831306162ff2090c121059e0ac412d857d0b064a541698b4f08d31a3c33c906285a706dc9f641218242296412d85eb23f50486158825b059e11a409082d105a600f4346857d0b0219e42e086fd0fc205142488e3b07164f9c72892bd20de01344b290ef061e27f473e8e77081e367a3f0c2b104b60b3c23481210b820b4416992fd01e104862be857f036e4a542e5898f234201cc1e481211d0639cc3a580ef1a6211b40a28e88824300f42fe868f02420bec9fa80a101d242c2234c2b108d21f844c7c57d0afe06dc9fb47e188d20b3c158868d0afa160433c83c326461bf492c838a88d30b3c158825b0fc211a412d85c1036e21223f0c2b1036e0b3c12d85f30bd60bfc4c785c10dfa1f843308e5183e244aa3f0c68d0cf2125c15882d1059e00f412d857d0fc244344b28a130d4e1844928844513d5263e4c782b1062e4a524c7c2cf027e0ac4167825b08d2170473482b125820b3c01e85fd0bd607e49fa8e370fc23944108894488d306dc2f9868f0afa17ac2c18679252a4eec13d8b4f0cc10b3e158857f131e11a474682cf27e609a494d848f0bf61a342be85eb0afe19e42e593bb0792100c24b92b324de0c149f7529b88d24fcc2bf848f131e32842c1857d056211a474682cf27e605c41328bed065a17ac2fe81fd14b24f7c13483c9068e4a6a9fdcd7d1ce60fb473e53f98e96343a9fac30506222db29f9d3f327e94fde1e185caa7eb11a474682b1059e4eec158825b0be617ac8958660a7e711a474685fd0bd60c7c0ff53ef8d421d2c6ad8d0f278b1844928529b8d1a19e424b8e93253649bc69952b399421d2c64f4e8da52a0ac2234c98f0562096c2be85eb25820b4c1688e8d03a20c9c23483111c0e17048fd910d02b62592746c2b1131e4b042fe85eb1ca207ec734c2b105a2096c34085f30bf61a342f5857f0dfa47ec32f804f009a014c4b28a41128a267c21584cd210627f450e92390fc9394612d85eb122e47ea717cbed0e962faa709c943128a1e9a4c7ce130bfa1a3c72882fb0562096c34786791c5e263c8324e519c260ac412d83171c5f15f42f581b7252a17048fd910d12ca28044a24e139c260c6c5384e1385621a3c2fe82fb0bd6384c4c781fe9c27245c48987a6931f15f42bf804125821e9c03992ec8e33069c6f9435580ea088a158c57f0b060d5493e82b088d315f46788ba5189632841818e131c0d0ac61aa92bf0d0217cc2fd85fd0d1e17ac15881b508d20d1c11192b30fa911a6095898f068d0d569e292bf04b609fc2f985fb0d1a15f42f585810e3219849f783c70ade15b42b38e0b02fe47ec27e847307fa0e2c87b8e8d1c5e3adc7288eb91cd23a7c9558197009211b41aa86ed08d14fc63d382fa8e334f1495f825b04fe17cc34685eb0cf219841e393ef23f643dc2b7856d0ace382c09f813b00ea065c2b9849508e64e8438c53ef8be615f42f5857f0cc20f1c0d591fb0b954f9e2f985eb0cc14f1602092bf0d0217cc2fd868f0afa17ac2c193c5035a05c46f982b10faa0d1a9e2d3e704b617cc2f581b127894fb62f985eb27894f9e12d8041257e4af29efc041035a01ea9adc57f0b0212ec1d152978f4e0bf290bc48b27b9469e2bf858324fa46c204ac139024e02528cdc5eb26b5384e6ae815b17491c661fe92171ba239a47098e511c5e3634086825501761c6241cc25523e915ce2c1858127bd11a608883b31072423212dcb39252e1d3459c919b252e15fc2be85c50dfa06dc16890f507520f1c1e193ef27da01dc96086e925060aec2fd93d71a66312c12d85731d36469c1ba8d1084b717cc2fd868f0bd634cc62586a50ae61f548d38ca11a220c04118837517ea218c3e58e9904b603742344573a7ce2e92234c6a50afe358c52b92ab0be617ec34785730bd61f548d38ca11a221c24118837517ea10d47048dc510b2056408784690fee1b3c04153ef8d1a19e406c53eda52e2ce42be93d70e9a35729ebc5eb0cf240d294bd19b167217ac94b82d126f24f5a94bcb3923364a5c96393d719e215f46708c0b0d4e18242fd868d0afe19e487a86fd078e0f0c9f68c750612469c658925101b233129f6d19b16724a5c4e689c90be617ec34785eb0fa94a5e60592930afa33842bf8b7902b643d40db83c704564a5c70653eb9b7611c471f53e98bd619e409f81410e4d4f9e115821d02b638029f2c14107fd466e59c93e50afe16042be85c50d0219e437f84e326424f9c2b585f30bf61a342b284fd084e0ff48cd53e78afa15fc2e286810cf244529d0c57f0b024e829f2c57f0afa171434093d18cf24f429f1c1430e3d4f86662821d17214f7e08e8e1ca7bb0f0415f53db978e084c5bc41eb8afa160c0f593d9835a05c29ebccef0e9233c29eac15b17414f4e93a87e28cef08c435381bf02b6230c33b8258a7a31bfc1e4903ca587034496153cd879217227c8c25304aa3e429c5c1bb27154f1633093bb878e43da9d3ccc50e9a34ba829d3a720a6359a9d3d3a70e9a1d2467753a7a5c233aa9cdd39b14a94b6639e92d889ef15dc31e84f68ebb1b243ae539b93921d2c52752bd8b82170c03d50278cea) (ReplayFast.packedGroup 6 0x31644c0898302fa1a0433c81b50e9631a443586fe83230c141448c4e826704cc0f68bc682674f5c10a819102660bfc0f6817d0d0215f42c0843522f6197c99184f108d22f92278c5fb0bd60522234c68102fa45ec5f68bd11ad62f6221ad3d703da38ba0c8c17d20a61a042be857f27a1032e2bf8583034e0642045c03f0b06160404580cb00650d2e0df90fa842f138c082421583da08549eb8121042e0d2c1a48e3c86970d6c5e34217978e250c4a2817d1c6638bc95e8b4a842b085418d8132842b07b45e3812102fa0d0c72e835b1c7908362bf8583032904ce0f6813302fa04843478679042a3774106907504ed08361068bae842b05f472b81210afe160c1438214841b04842bf8583041a08560ca8e1a841b05f472b8121050e3774080824902fa395c0649289255904ce09981ed233617f43478bed175e0c245dd8e1305f504ce0f68bc703da251434781ed0bfa04cc17d820d060a2eea106c17d0d1e19e413b85eb041a04f4393420d83da2fb2099c67902fa1a3c13b85eb041a04cc3938bec841b05f434786b7060a1e9c5dd41ed824215fc2c18195041a0d0c70f81ed030211a410a8e6f060a0c0c6b192c7173908562bf85830242065410683431c3e06040be8e5d03da0af462182ff042a0c8c6b142158afe04842c18195041a0d0c70f817d1cba07b4161843503020d2c234420d8bfa1a3c278821505f607ac10b820d030215fc2be8d550d1e17f417d817d062e43cc6218b9d057a056c701420d842e1a3c2fe821505f613c4107857f0b0604840ca817d1c2e0af418b90f316b6310c0dd863f041a1ef485287c8842f04842fe868f042a13c417d81eb0afe160c0ca857d19c2085c6ff831721e633fa10ac57f0b0604840ca82150692387a10ac1210afe08540c08a3f0f4d13c609084f10b120d2471e90f9040a368a2c4c1210bfa1a3c2ea44f18afe160c09081951c2a2b842bf8583024206540be835b1c2d0d2e2bf857d1aaa05f434086790dfe070411a82e1024217ec346869f0c2243ec28384f109fa3874975834b1bc20a1c72e44f182fa0484340857f1a8e142c8bd87fe88d32b0c0c08bba886b3584634818117d50b3e5a593db19d509a66c08d8908e235ba10ac983148206044a241ed842e2f1a0bec1210afa15fc0db898f0dfa085494190f517f60f1c16b82cf02fa09a40f684350bfa17ac23481ff045618cc2c4846d1c7e13c474c46339c9213c475645898bfa17ac0ff822b0b123834723835903aa2de22c4c4f1027a3932278c6570c6510d60db898f0dfa08549418bfb0afa15fc87a83c702420b5c167817d04d207b433c85eb0e4217f473e8e831ce611b47448531028a364c0ff8657045638da0f6c6790bd61c843469145106d05f633c898f0bd60b3c39081b70242085416b82490afa15fc87a83c7075201dc9418bfb0dfa160c0c8868d0d1e419c2788171106e07442f985fb0d1e15f42f5858303da162445f88b9169e05f43a683050faa326a0bec5fb0bd6100c95381210afa15fc62c8ce119ce272c6758cb106ea3a6474d8e231b8a360421a817d0fe522fe10788bf0c670d6467545899d0639cc2388dc083db055c33c85eb0e4204842be857f1aca35746b18c6b0c121a94368858910b22154411887f1dee05f431981ed117222fe32b88be8c6715fc6b186330afa35743048a5703a24a9c2fd85fd0bd607f4201820f1a2219641ba84351d3637146c087f3821e4aa2167c1b70242085416b82490afa15fc87a83c707524a0c5fd898f0dfa160c0c885fb0d1a17ac17f826704ca13c43f9822b20d607449638403106e364c61f8d2d1abe0b3c6884d939aae35946868d6b8d4a4f12696c57d187e357c6ae8d1106ea3a6c6968e989abf1d343508ce124a232c2696d2a70afa3574688843506ea388c6e2810f1b2520de9d38d328fe7085494181b717f6263c346812105ae099c27882650afa15fc87a83c70dfa17ac41b87f3117e195c45c93a726f234ca45fcead1d32372c7238471274e4f849638d328fe7085494181b717f6263c34684f10afa15fc87a83c70dfa34bc45c87f31d5a3a642388dca91734fac72447f3842a4a0c0db8bfb131e1bf434684f11a5e15f46ab92a70afe43d41de819f017e22e46e68dc51b920d7c23683751b9e1fcc2b08dd0917308542be8d57148e15fc6af898f21ea0ef41d49283036e2fec37e86e911723a6c1ba84751a1a14c475a48b9821e11c46cb927b010520de7068e011c1e38246db865708e234ba250cd5727aa3112144c5fd0d1e4fc210ac98f0dfa1ba42bf81210b0606dc0c88653042a35d441b81210d0217cc2fd868d0afa15fc027804d00a622fc4c18a37148210ac26689fd143a0e546b58ea11c4a369c7528de5076a05f405c84a11f7a0a2445c869f0ea131760db907e906f08544c781b70bd6088c96391fa8fff34b40c08c5c842f1ffc62c4215931e170437e86e90afe04842c181b7032217cc346857d0bd61604330817f1c160e2c9d08db520fe13c410a8217106e06044c092bc906f263c2e085f3036e17ac330857f0242160c0c886fd1c164e846da8a3f2579085e4c785c10be606dc2f586610afe04842c181910dfa382c9d08db512864af210ad2a71c5638547118e251b720ecc025810f08e22f6426e8cc5042a085c41b4db5824215fc0278983148225149468181143a))) (q (q (ReplayFast.packedGroup 6 0x9fc106414d810202ec04c411d80c6397c055c2552512382204fc0631cbe027c129812b1ce5027e03180dd0bf61a3434785eb0b06160433c81291b02027c7048279025639cc8cf81db11ee23d4096811d1d3a12642038b5516a614245a8409f8252018c06e85fd0afa17ac2c1873b013e05d409581fc813f018c34780dd0cf204ac13b40878afa15fc0cb81a31c7e197c1e385c880c702ac71f809f010e018c3b980dd0d021a3433c812b025204b47398d811d3a12640ec80bb013201f403f8da5086e3a7c05884210ade3a5c2638e9b094611bc1ac8cb882431a042f9856703da3a7a055cd75010d027e04380630ee637e404f8d81015635d471f40ab81760484958409f9bf2027c71f80ab0b120314031878501c2092412b92931c1102ae043803d00c61e8408781071d36378c1e2907323c2388c0d78e09027e39cc0ea91d4813f021c01e80c500c61e140d9809f01c2043c0838e9b1bc60f148f0409f8b0615f45a78e0904ae1622043c0ab1c7e018c3d080871c46033c74c87730be617ac04f8d8127d204fc0a08e731d3a19841ac86570e3633a204fc09702424ac404f8df9056204b474e41218afa160c0e881d723563822055c0630f42021c71180cf0ee602ac6d2814d1b0201fc04c81d105a60484704414d836605340f88222829b160c2be8b4f1c12021c71180630f4239cc8ea81d1225502ae03187a1010e388c067814d015506a61588137826e3a720a6c04d0366018c3b9857d0b0601049498171169e09240e88d8123864ac40838df92586378a055c0630f42021c7118e0901563604090c1211ce6076c8ea41219b02018c3d080871c46033c3b9812b028637e474e82b1261502ae09f84f1015639ca067ce990afa160c05f80b9017a38fc6d28d81027e2d3c2788e731c1202ae0e891d480c7018c043c1a91be5018e06e80371c46012404380ab1bc6041c03180cf0eca048474c80bd03d63602090c0ab1bc6030c0908791078a0ee40a68e9a83d71a3c2be8583017e38fc0d98b4f027e419a090c0ab1bc61e4406186810d1e1a1c2bf867902423a6c9468d77029b36a474b41218156378c3c8887b0d6e158c74f40cf8752033c09081b70dfa4eea090c3a90d021a3c343857f0cf23a6c1d7928d08d1033e2be857f03d63a62055c087019e36040558422819f048474782171c7e033c03b81b3010e3ffc02780dd0d1e15f42c18b4f20ce4af483540ab8efa053405a80aa819f06cc0674217842e02ec05b843592d2360210bce23033604847478087009200dc21a86330eca043c10b8e9a8c670ea40db80ce886b048474780870bfa4b4c1a090e905b105360438e23029a38fc10284239b4a087e36b810083d70ed474d86fd25d904860438e23065207ac1018e3f0242087c09981b3065244ac16b8c670675087e34085f30e6904860d9832906620cd47ff82290d9a04820f5ce230f86053471f819b03d63a6405f83530cae087a0f5ce23029a38fc0cd85f306521f0c340857d0afe1cd41a981330e563a7c2118da5016e0f1c94f821e829b06cc0438e23009200dc16b82dd1aea3a640a686fd1d36043c1da80630ec90536347857d0b0619e405e8d81169e418a043ce230d0217cc3d582991d1e10d4043810f0aca3a6a043c03700c60a64747804f04fe01243d681b703d638240a692110306369410180af1c7e005c04392fb1b020ea43ea876483d706dc2be858300824b0403d93bb07523a643b280bd017e36045a78e3e80c715f42c180630332066c7048e3f03d62d3c6ba86331b011eae13f87912576378a35bc49d0afe160425384ab1d36427474b463381ba39cc35b81b3103e025c2f586790e4218cc94990f1233e382411581db04ae23dc8fd46339d321a3c2be857f0cf20b4413d85c50c66212c3298e970872102c2078e211b491ade0d988330d1e419c7ff884b0d6e1ba437e8e971d36136c24e84a9020a378a35bcd751d32212c3de4083810609fc14382830baa378c747801900420d04082834905120c6c921822681071adc15d85f30bf615f42bf8083207a1ffc32f804d00a64afc74c8da50856246c74b4083857622fc3e48e09029a4aac0ce86810afa15fc33c8077078e0ef41e48e991d2e3a6c37f85c50ca61eac6c08083017225a695a8da4810701243b380831b2e1ebc4b447ab8092480c3ea87ab0106365c4b4c39503091ffe0da857d0bd615fc33c90f70ffe40f245fc1b50afa17ac2bf8679075243dc81e865f1d320eb474b80530fff40d48fd47f382861c823e4c19d057605e4024857d0b0601040f581ad169e1cec7398d81006a0d5c3ea908d07521f2403d91b112d11f5605e80b51d3236940268e388f930ea401f86810cf2013c3f08e390dfe4d6c74c87bd875a3a5a3d3d35b1d2d1cee347867903d609dc8d746b78dd21f841e486ed1d3518ce1d487e08bab09fc14381011bc5162609f8e7289e317ec2f593e5235107b619481ec88d335dc74b44359d3e07b639d872b026506461998bb0812b00fc04a4133824204cc544833115c105f61958aca82430484559413382fa04842f58679026631640c881ed042a4f8c090813318d604840998c5902fa07b434085f30bd619e43a6874b18ca31a488a8660842b395c1ad8e36832304840998c591302260c2f5867905fe1c840c88c6a83db04cc09081ed27ae31aa0f6c1210266) (ReplayFast.packedGroup 6 0x36bc6cf8d9508e2028e12b895317ee307c61380330616143405080a316f502d600b800f02521a340a0867927d2001c1b8849701720574032c68d0bf6140c00383710bd60ffc0458eb0808b005c346868f010643e406d400f802e1a34347812901b6020c022800f1b5a12a4032400f893a02e405b8e471c92003c2548e4280cb36646d381db255d01160328045016e363c06180b51b59020e01e85830b02020a05ac065000e11c48484045800e0dc47248dbb1172030c8484017835201142b780bb016a02f434085f30bf636ac7238565009a1c64759873302661cac74880af1c420d2400b9349220646c2022c6810d1a011426684cb0aa64e82022c1a90176001c1b8868d0cf207ac1068217056201142b3856d019e09ac6f742b182ba392210bc00706e217ec2f5856d080d011605a8065000e0dc434085f30bf61a3433c85670ada033c39984fd092204cc1348eb91b5e001c9c9821708e201146e74217800e085c9c9846d1bf908360f581a9016a02f400383710be617ec2f584031bd23a846d58ead09520ac42b08eb3084e0832158cead000e0dc434686791d6209ae248826987e611b467a420d80ca085c8558dfa83d715fc2c09320835306a46c2820d1b0e02e40f58d6c841b15bc0ed41eb83523614106857f0b0207ac6c380bf1af209a41dd83a309c61f82134c6810d1a15fc2c084cb2641085e25380070afa031c94c8b1106ea2b9a106c00706e217ec34685eb0cf212d42b085671b12101c6c584911b0e0fac0f9c46d15c9076e00783b9251906a66b881f3035212ac6b780c3000e0d7c1b881db081a361c2b78269237d06a60f9800706be35c403083711b1a06a46c385610aca362c1348d8907d612a444e41f39ae207cc25584a9041a36320f9c00706be35c40f98d87017235b40228d73018e085c6c6840d03b5085e0308007027a362c477820d8aca36220f9c1f31ada02dc0ae8d7883e70e4c340868d0d1e19e40228d730ace36342688505027a001c1b8868d0cf2362c2b784ef1b1212442368d2083db09ac43d41db80c201940ed41eb884215fc2c0842482bb0f1c0ae41db81ee1e54404839683b31a9c9c3413789521daa08ec1371d51001e00381d903b644dc90b811d078205d20ecc0070afa16041e1838b02ea0f0c2fd868d0afa17ac2c0867903b1076e9ee83c109ce03e20ecc2bf071614b424a813908090756346867921c906a62b38d8c82eb1a042be857f0cf211142b785c521ea1bfa0aec57d0afe197c81e41379d6a12a46f7412186161c7208ec68d0afa160433c838f07160f0424a40f98be615f42f5857f0b8a1f8433040e19d723aa42558dee8197032c759840f1d55033e6f880cf0946129c6f240cf9d4a12ac6f640cb8826105475040ab881e46d204fc73d1641022e045809f16161434582409f8a12143c591408b95e22ba42858ae4800f022c74e80071b8a17ec2fe868f0bd604e4093813b080e39cc8cd82fb013e0ac438d8af0813f1a042f981210ace3a3c39983468117001c09e8dc481131a04346804f00a61332043c2970e69020e026915a80c717ec2f58b70808b0134045400f8afe16049354007800e018c72f80dd0346068471f873b1c11001e0418e9900c6397c08680071bc6030c0228d81010e03843c4800f0f4a02fc0678e3f1c46469c065408780c6397c2be8583049209541298e091ce607cc0ba4045800e378c06180831d32018c72f810d017a003c07082490155003e06180471d32018c72f810d006e15fc2c087830f121e3c87683a9075a3a5c1d1849d01f209fc143820d1c45001e0418e9900c6397c0868037009e021c04f8789023a001c6d280450eca1dcc3d080891c1209548eb80e11bf20304007815d035236042d081db056204dc73941a98b06160401e87e68113020c74c811d006e021c0318e5f021a001c6d280450eca1dcc04f8789009e037434785830b0219e40209289049209dc07080c1018a00cc6fc80891b0206a42d04007813e1e2402780631cbe04340038e0900824b0c6fc80c501c209249444007813e1e240ea8e3f01063a6408e8087009e018c72f810d006e09548eb80e11bf2001c00792c30eca00f43d08d8103ae05720eac0631cbe037439d8e0923ae43e46fc411d817202f421a409f81063a643d2809f017e033c71f87191c45027e0418e99010e018c72f810d006e43b40248e23013e01e46f9409f806e020c74c808700c6397c08690ed00963a5c00380050eee202c2bf858107420e8c9ad840b093a3a6c848843908de3a7404f811d013205046c0411d8092388c0e8821d108a38fa04fc0491c46001c0318e5f0afa027c8448e0904aa252204fc0dd0d1e15fc33c824904f247d413f9060810f0ea41da83ad0f4e3a6a041c0631cbe043406e868f0afe19e4043809f1bf20314041824904f2038439d87831c7e1dec08e8da506b647d413f906107c2388a08ec06301ba1a3c33c808304f21cec71f8e5f06b6027c6fc80c500c6397c041824901ba1a3c33c8279010e15fc8fa827f20c2388c36b85d48107018c72f810d0afe160c08e808324fa388a08ed2891c12027c6fc80c500c6397c086811d01c21e243bb8e3f03aa36040a6c1d70299075671f92891c12027c6fc80c500c6397c086811d01c21e2c3ed87890f4a07640ea858883b3018c72f810d232e04fc7118e7320e2)) (q (ReplayFast.packedGroup 6 0x63400c8991132a063e41e83410d9905ee0f38943031e244c108817a831f00640bd820f063e07da0bdc1e70032073c1588075031a079c4cd8305128600640bd898106a61d3451f85af1489063600c82811b3501de3a6893680eb073c474406f839e01ba021c1cf0e9a23a2020c6a306124e6201fc4151fa1006601f8018807b17a401e403f839e23a43a688cc80330064470401d8ca2155c39c401b8e9a4b8200cc8c7039e079c1e2939b00ea0f1416f801900360104021807706aa1c0c35183e91242270400e89b3086e18742d485931352063c4db86750cfa00fc1e58966807f1b0c01f8043045e0b048e881811f4a11ac794401d80ea01dc2c285cb031a261436e86490036007403b91251106155c1db9116831b1b743088921061207049ae91772346440428388ab224a06342a889a1200a26ba1f4c3c506aa1d2c472435580ea0f1416f81cf0032006c0208043127e27141aa8a330c3a16a42c9818f147619d433e8da108060f2e15a924302050d561e281cf14962714162807505be24fc1aa899721061f8c11887090796490c50c43cb90ba1a7416281cf007e010c36284350dde113422884d3141a288c28b849286ab073c49f89c506aa2444311868886ab01040e8821102b60d547bf43c5839e079c2db83c514aa24fc51989c50d9a1a9c037862312221d8c92a815b061a265c3da833f0f8e40cc4be43c5839e079c1e283cb142211f40f3807500ee16dc88681cf0a0a244c311806e879716dc46d83cb039e01bc311850307d224ac28288f08a0701d403b85d513510fa60e7806f0c46415c29e86cd0c920c3c1f489030b12453448243e9861e1a8c3b1925502b614144c687b5067e1f1c819896e8797073c03786210d9a1a8c2db83e90b4224944ed830f0ec649540ad89890f6a0cfc3e39033079511f628189e887d3073c28189a08797073c281896a876f490c1cf403d807a010403a85f90c9218ca1a9c1c10f7d0b4e353916e839f0d4c21081ce8547060444941cf8a66079c1518943148a18e423e83530bce27a430981cf07961aac01e804300ea1c7c391862d05fe244c11281bb04263f3c7678e4107d20edc414896285470d4c0e786ab05a601d403b8a7f0daa17245f380190036007403b864d224a44142aa8465073e41a488b82a30b4d11f616988da8797079c4f4837514210d4e29982d3008201d441485e105be0d541e58921126224ec48c88f1058a1854186815b1f0e3dfc18e8353240a24721e5c5330bc20d5403a882905be0b4c01f83cb136628c44ac8907058a084423e8f2f1f6e1d3c23a8a2d07f228121e5c8290796251c4af86990eba1d3c4ad475d9052079c4b18a7f12aa14cc9b783f90efa19d44a8907d12990f2e29982d303ce01d403b86a70796272453f89af0eba4dbc1fc877d0cea26a483e89a08ebb01d403b85ce87971a9c29985e11402243c1e5874f12150f2e29985e103ce244c53f890526de0fe43be8675120641f447f41e783ce1d141e582d30eba14cc41485e106aa1e2c49d895f1462243c108815b0ef51e2e1e585330bc220a416981e70e8e1c6469d831d0c3e24dc516895b13221d8c485475d83ce1e2c19a83cb0e8a1d1c29985e10eba2cd43be89e28f170f2c0f387451276179c492476b8c2a0eda3aec3cb03ce1d1c3ae85e713c11d761aa83cb0d56187c69d85af0a0e0f2c1fc906d0f164eb44e989df089e1d744e741e783ce27143b589bb0f4e1df44d047a785a61dac4d982bf11f6185449081bb06aa15d44dd870500ea01dc1fc93ad1352269486d885917e91e3e1928e7e8f1714bc28d89d88efb14bc0c6476b9242079c4e2877d10521daa3bec65300ea08a23b5c7430ed623ec19281f68ed7084c3b5477b8082010c7c1803d1d920fcc2998f848ed70b4c020804300ea01dc4d989c1128e073c2f3815b135226841ba8f828e331aac85d46b787e23f2a32fc281209518ce11481fa8bab141447d45a18c42188c47f45898a161a8430b909510b514161ba850f09e1140e310806e89e3452c5ae903e839f14ac0e744d18e8e2cd223ec03d0082010c7c48ed703ae3eca234c24f08f910de02080430d7218742c944358aea417a211c6750d061262210c61f1cc9100e4ba82d312f90d2e30c834a82f7293c4c0869502f608e44cd43c58a5a073a1dbc57521861ecc46143a18d4a423a1cbcc03060e4e221c7c375207d0b4e3599354857f14cc2f042b1907a4e6a135c051009e1a4434182b8842f187c28d8d3a841b235c2a288d283d7234c2a188d883b727dc3a289fc83530edc9df415d91f244941d240bb9c9e120c2468692816f1b845f340b58da24742051c67b0cea145c2a88dd5246d020e2188570802f184c91d400f8d1a1a3c00b800f027204a406d80831b22003c05c80b71bd205746eb406580ca1cf46034065988e1d1460440458d0217cc3998133000e0dc499b872b253a3ada007c0170272005c094868d0d1e036c0078017000e0dc433c814127d2126402280b90ade0192022c68f0bfa04fc17d868d0bf60504281800706e219e424c80830afa160c6c78045169e36642b792ae808b001c04181411b5e11d409f8d9f27d200f434785830b0219e483180a31b29003e00b803d000e0dc42fd868d0bfa1a3c2be85830b0219e424b800f169e011409480db028204fc9f490630a060bec05a8dad1b1e) (ReplayFast.packedGroup 6 0x265e4a38a62800b0ec400244ad88a212b41904995886e15c22ffc67d0d2212422fac5f50bfe10aa4c8c5fb0be610aa4c7cad315c2150456a498d821a095499a4497829e167c02883c30b22389c0f283d925e50e7e1cf85ed08ae125a4c4c4a9018646ea4c2c15b118627e465449839f263fb412a8f489303146c84d45df8bbe1af24bec54110b525e611882d292ef147c84c85ef257125d62c89234855f013c02882ae92df01440d5807a92d708bc05a485f88a2113c5c447938d4a1aa461e42d385a6217c81f41f798522e440fb8c8883d707ac1fe407786ea2184415807680c7018c3c949698fce21024b3c33f23b5258e349849106e2001a4afc33f0d992396472913e92b748b44214959846e0b4413c41e78462079a4aac375211632a24a9c1b1036e09e2472c31711c910d6118843492a3327461d86a91a4d25364a68cbb0a1a328a4a6c50b0a1e329a41cc0c5107121c608584db12ee05ea2eec577072a21c22ecc5dd0bb24e0a19cc33b17660ce45db4949a61e0fb48f84947928e08741098bbc928f32ac1088bce928715f43568692927f08dc13a46e5a0a613463a284d08c7706b413a458b8c761b92126c57504ae0934967858a834b14f49b181a50dc239e456c874f165d18a62f48732834b06949b1853d0dc218a439985e91cca2cca314d363166106969b1853d0dc239e4597874d15b105b60d29326825f0c5493681c704723fec314816d025e07fa49dc699243e1bba49bc7071a0d11e6298847892631abc273892b8daa1bfa48cc1af05ad13ee328904709f64c6a1fbc035007614241e7860d07ee246214fc6a5053d24962fb8e5a92430334078491d8e06113c88482f292371b648c44919889e4602489c5c100dd03d614380f490331b3c1ca863d0a7e0f442288819082d0a2681183ed1dc5006600c8288922300649834573803215ca487c0192579118600c8460921700648074907803240c2482c01920f5240e00c919291ff006497745d78032175a47dc019176923e600c931e91ef006482e48f58032486208dc0190235072600c81c88477006411d48f1803238e2474c0192439239600c912891c300648e948db80324582466c019233121ae00c886a918f006488143d980320f6245fc019219922ae00c90b0913b00648374033803200ca03dc01900f504de085813684fb049c13e46b7913a1adc7ed83ed1f9d1ade1f986b6913b3b5476983eb1d9d21166528bcb04222df213ec12b003209f495e483d8d0a1bfa13ed0c7101239fc2db85af003e008441e815706921b545f3924311be23ac46e88d304fa235a41ec65f0ef60d140928685246d202632483488deb1a349da800687f71a7c5dc43918e1a4dc214dc893216607ba0c9c1ab0325047e00c83150512319c11c8711050203bc08f839d0cbe125434986f5035e0a6c16e416b80f20fec973816b07211ffe36c8d1e8ba31c0c2e847ed8d4a41f23f3c7072241010611880408fc30c248d147d58e063caa3e4c69121a11f0e30993388f7f1c1c93145158d46145233bc6a11ef5076630a81d8872f06fc1cb4333860e19da090c619024105f6199817c82eb0f1c0ba47bd8bee3d123d5c69b22a91e9e35293248703184c1c047a3866e2d0a3c5c61325911df691792de8ef70a0483247678dbe4b5a3aec28122711c9e14087ec8d2b0a049154275850209d213dc28104f509de14082768987114c26146898c424f22332c70722bd191e14090628c671c0c99945e58d4e28521efc5ef07bd178e34e923082d30c7c0b4403d85024922006c60d262d002600c83c920f100161f680090eea026c002800d007916962d28d768bab0a0496d416382c645ac56f416382c60c141888a5e82c72ad41858a60823f00649368315050203bc08f904b02c64332052c019070e116486683d9014a101a2e7c0190bfa4a5a2d0c5e50bc61c1c22791212701164e35585928b2f1aac3934593863a1c9a2c7c45309c20ac2281c01f064a02a223fc5e90bde10aa15bc625056d0cee19a833a88b7014c027845b08fd130e029804f09c211fe36c84cc88fb04e42494063800e0dc4298806288f31f440da843f0c42192c1e983ff06e2001c856822284f30a0413c446ba5aa470408081050986483a201c237080510de00c8fbe88071b9c8be42c9821a0954164418b835e1a4c13091c70b1e173c976864703150fa601a80bd0ecd0f86245931c8797165c173c2e7082d0f1600c930709b10ede8098f15081e40521aac545161d0ac63578494840f081c1028fac84073c2477d82031e2909f623192c5112908f630781bb0426077a0fbcd2b198a1d8c5ec41e78d4e0c1c0df8397142a0d3c9c241cfa32e1e8c1f0418f853209f48ce82811cb10636140823d04f505ee08580f680ef11fc332847880eb006482e912280df006483c40438032478201ec03b07da0ec4888401b8bd217e40ff4019919a006403a81e700ed006603a874b0032006c311806f11c9006600d81cf02f6063400c803d031e243a01ec74b00e9006e03a8019003620f402192e0803701d43a6817b00361b540c68341039e242c01e87348037006c03a403d807a05ea0e7c17b031a01d400c831104221d343a581cf03ce2cd441e897906a628e41a0910483cf01d43a5801903ce20f447241e7831a0d040bd80190d9a18043428694839f01d43a5874d02f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae457f860d00811bd6329856522ba139c474856b0296424c2fb850109d22e7c710856f010e17e42f4912511f60ca447089af129a081c37a494d863607ec0d8807b119623ac305874d129a29e4020894a935f195c04589ae91d313a44dd425184a223a244dd2e509b91f7e1b584648df7233c3a688ea84db139c37d826d04c6248423282d5004a21aa2e8c48b0fbd17361e493190b9a06c444d42538d421742128c2531e5e094479249c18c5e07f24cbce5309bb13744cb49bb80de01c411449b78d561c8a4cdcaf10e9a2b3232ec74d251d08664a68cc3195e142466b420784321972101c2070406266c7e349b38d220ad21e9c3d3217d26be7848ed51f9e4be47ef49a9868226a44ac823702ce4a0207acf3701ea3d5a4d4c3170682256411b938c934b165485f92690f7900fe01f8f04934317ac2fd83fe9337082c7d0499793122b7206dc68f0d1a036a11dc23b04ed26263a48ade84a723a412b82531efd03d67db80f51f4101e603c84ea864706d41914207840e080a25ac4b5132107fe2f585fd03fd25262f79142928f17a49ba48fb87760e920bec17d154e0cbc55948e99f023ec412a8f3083d307d40f445499f863f147ba85491dfd21163538587271e2162419cfb91ee63bf42a48fb68deb3f2c7ed8fd11e0a3f7437a8ed290331ad424c46f5882a3eea257c6f5095e3d0c12a8f8e8deb12bc12982511e4d1776305860f1705163e60e8c41186a206461644af9f163cec12b8fe2805300a425743a3879243aa149c2931be61a4a015c02b25e10a2e21483bb07450a1633c86f485070a0c7f58f67050e3eaa141c2851eb60a0c7a94285850a0a2c7d344af805a049206dc0db1155086610c84ae87471944216842907b60e8a288c4151fe9116657f874b15f90ea656b83a9153510263d0816087530c3c59541a780a2069c03d426f8a5a09ba1cfc3b106f50c8e026807a856f1a549d8427389de1442137c65304e609bc27380ef227e47a4348895323da1162137c65304e60adc0db82d10de61bf40778493078644fc348828d0b1e0a0403d802306460b7445e934b073e23ac18b93b104de1c0c3a6853d11fa17740df898685bb0b7439f874d13990c8e077827b0b2246b216eca590e8e271a15bc27309ce09cc077828123d21bfa139c65304e60a340db82dd056e03bc1918317108a124c1e191cf07520d1c135432384e606dc329828d108a102215bc65304e606dc14080ef0dea44fc8ec82b705ba1a54235427381de194c139832310661a444a98279238a124c422c3c90ca60ea4235483381de194c1408499238a09e411b8685227e09cc191839d0aca4ec423544dd8e9e1d3459d446b8ca61372139c0ef0502459c139869108d50e7e2e4839f225d116618f80ef227e124c348845708b20f0c13d8ffb237a172405390d90c5e17e499688e88bbb26b44dc89a70bba268a32eca790427084c53044dd8dca414c96c874319d90c6618c8923042623f2235d1c509311026077913f09261a448e2827a875317349a5807a826f011c09b4319843a086447942f186722f1a144c74315c109a63108bc484cb0f94233878081f708fc47d40e586560bc2043c6ab20da14cc45e8e2101ca10c441985710aaa1aac38f85eb0e161b5437f846b0c5a17a4887936f036e197407d82650dd2021c44e8409039e0ea41e1849306320a241348f191e023c5c77a84a9108909a626e8ef31dda3bc477584a904d1137600889971e0d00465138471001600444a443199d7e3aec75e8b4d1d810a261f883ed1e3509964198265221e0a241e181a9010e1372144c6e90e521c4c072899b0cae1d4445d880b0daa1aac132871f0bd21cd4391936f0dfe06dc32e8989017210c418c894705ae0a5c44e84dd075210e420789a1051240624d0c3f107d63b724cdc6d50d56099445e86ff036e197407d80e508621adc4cd8ae3081e22747e9499b81ca03ec7e684310cba099435b86d50d5622f439186ff036e02e43748ae3081e04ec44e8fc91faa3b44799846d25ee289a18cc2d1063109962b086ab04c9262629980e508621b54355936f0e3e443c2f4862d14d21ccc29e8a7f0aca1bfc07d865d010e06dc0e7889d14c613741e184930d6e195c92d934317291fce086920084cb424c2f487f281cb03942b5826501c920ce2b582658daa1aac38f85e90aca1cca072c6d50d561bfc0db889d0cba1b5435586ff01ca099441987210bd2158439948338d561b5437f814304cb1c7c88787230c5a099491a465d8d56050409f872281cb03ec04380e483e70fcc0f940878d561b5437f81b70a661c7c9bd85e9010e0b5a07dc6ab0daa1bfc0db88330fe6197407d48338d564dbc38f80fb8c5a08aa072c6ab0daa1bfc0db86e90e16039412482d704fe14cc38f872309ba17a42f5862d02760ea41e383c30e6611ac09580fb1e9a3d2c79a8f271d8a0fcc0eb8a6281f703ec4198a270186266a26ec6ab0daa1bfc0db936f0e3e443c2f48408839f04f409d872281cb1aac36a86ff036e1ba438588bd09ba15842b3936f0e3e443c39185e90bd6102423583a9078604ac414813b05ae09fc71081cf01f60394419d01d202e3da4237898881f7159c2b0902920363db423a80fa89bb1aac84985e92069073e7968f351e4e3b147778f2303ae073a072c10f08e21374419878522b203944cdc0c51ea1) (ReplayFast.packedGroup 6 0x4cec38f4b83a3f2198247cc3ed11f12df631093088997068c0cf8f8689931b6426484cb00a64d9c1e24b7b8db2138c8ba4b7797e633b460482c118ad2d4e3df87e488d7414c96c846a89b31b6426c84cc90eb17c443a48db89962d4c34888da919b132402988cc96a719d433d84ca961f2d4c5878b771849000e023800282bb057420684131e392956209840d1e0525269638948832329540c84b7785862fba5a9cb53161d2dc65e48bd508662f4a4a4c1c70c5a251c4a4860496bb115424a4b5ba02212a47b24b53857a0b1462d449f893e4cfa0f1c15b0c2a078a506c22f057a28325a8c6a9089a4f4a416c07105be0aba258c69108960e54367882d214a12c2575c60f15d525a64b4902e91231b1444a88910ddd2d3636286ee9697128c2558f629687134460b8d4e962311442278cb8961f2ffc66082c118a120ce4198fb4926f15dc31f893694fb29f45f88c01058630ca53eca7d18a60b0466a4aeb83761af22efc3950bbd2b8e198863f22a12b2e2228621080929f61628a7c8cdb06ec33680b495870f3c2c74ab98e9e327a559c74718f12a9e3a28cbe94fb30cc15e8c6094eb219c218883f26ca15c2531c1bf03822d1a52fc74f1745296e3a3874319810cee365832f067607ba4cdc74f18910cee4cd88ae8673150c33442d585020b5437f41918676064419c4a55865e0ce241ac83509b5293e3a58d4e9497082c8b147f597560a3a3d5c3750fea20ac3d54a458e1208c435491a4947f1d0439e8cac867b0cf46874a3b999a34f251cc181200d28ce8069009094e3d82518d04d065a4d149c846e58e9a31d2235c6e508d633a2516c74718e5288e39f9194814b18bc0524a19889a10d243cc57510f1285625384a31ed52846228853f248e3e8a258c4b1112528363698181066243fc4494a0587a2427c190437f88ae0dfa15ccff7057127e6352801693d30f342c7499b889a266a1e5c39507951e8e3d1835b06a5258e340896293371aa44cd49e1857a08bc19892dc893312644f049e3858a0af455749e194ee039453a49df81de0b5a4b1c6790d1e1a344b149db939209bc59b8305158927264e4894d929a0c141878a8c8627298456f8313151d16ee2dd85b900f50bc61df912682fb05f417841898d061a440c449d98db626ea4e9c6db0dfe19f415a49cf878625ba37cc23704ed1bce37c86f30d2527265478adf06122ad2358cf470d6211b42378f40938b1a0c24842b188aa0ac24ddc28124511bd630c86f4936715d43848231259e40fa4cdc23106024d6221ac7090869265e11b82d122e21b6c9c6430386020c0c5ad494d95920c0455149218d5e4472314c5c10c51246e59a8c550582301247cc25503ae2d42474c00707e60fac6c348e18c9249c245fccbf19ba0dd465548b7809a014c21442e9a7820ba40df8a5a9147088403d489b8bde17dc3304899865a4f0243cc3fb0c221efc45342d585aa01ea3aec58915c62bac37bc6110ced1bd63088a688cd3190430d81bf240e21e48808669116d18a62db8f55121d0f5620283d52619173e1d681ec85e30ce469882f086bf0d7c1d58398800b02f400243558a860d52164c1a1059112d60cc91b8885b12d4216443d8aae10f22e6c4e3123516b634785ce8007042c00143cb8c7a0f2a27bc70709ed163e19888988a9318bc47c411b8c06046a24cc331065a2a9a0c4c189056910b62fd85f308590d8e0298033117e0d8c24c45018d72486a15bc2b720563ba41f69020895f347425785430a823452257cd170a8a34da0d4c1a90b5a228a20aced907e20fcc7f742b7856e3b841f58ee6856f0fc41f9901e84db2ad45308a8f270a2b5a0aac88916ed03d60aa80f52631084e39187250cea18a207ac0f5091a05540e784dc82bb1054811415581ea04f407a81270aca424c07a88ed0be617dc2fc86d50e1a140427384e904da1bdc4b7892121d20adc4d993b081eb1bd40a0815501ea1bd42b281050dc21ccc09f85e90e4a13720aac0f50aca1c3484981030be6485207ac6f50ca6055405382270aca44943298ba702aa159489286530b9a1bd409f81551c6204a42b2925f014e15bc0a091250e52134c5cf909309d246cc948875d12de25d407a84af0b1e1d3454740f58cae0944419854901ea0d5c38d8c0882ab15940aa91250ca62e9a0aac6f50282194c0aa88e902ba01e411585e109b9057632986f502aa04fc474899682ab055437a813f132e4c620aac6f50ade0504094813f0aca1b548ae8b9f2126021c27384e902ba0ca471085f70a0205541a090c71299055637a81410aca04a484985f70a0217e427486d502ba139c043813f224a194c17d90e924161a44123815511c20dbc109874d11d64b8c01981b101422d241288aa28427050410c8a79119e4b8c01981b10142084c07ac25101e91bd637a93190ad6266c37a889a9337159437a8143224a194c4cd910f0b8926be37083409337137437ac6fd0aca1bd44cd875da18e1d744d4c34122b9266e37a831f0aca0c5c14090930be6457436a912513360adc9d8869105a2254c4d4499b8e1a242237ac56521261bd42b5856f23cd1bd62b286f51336424c2fc85e90ca608a4113812b23bd266e273856b0dea1594849856f010e17e42f4812b03fa238410386b713352536045894d135e408c8158415882a3c7a4d7c433133525365718a7d1526)) (q (ReplayFast.packedGroup 6 0x63a201c0010805079600081e4831700040c54427800247021c8c001072102ee00080ba87a700043ff4091800202421a6c001105d0d2e00084848687000451a432780021c9a130c00104c10a46000829084c70004131430b80021312149c001241d00f6000803c850b000434a427b800245fa13cc0012425099e000910a819b0004066424d800241da10ac0010c090816000869283ff2a5c54e8a8b054629ca0fdc0ff119907e63a68c0a83e71d1c66b41eb8e9a33620eac6650e3903e640e8438819f000432585f10c060752065c0cf01f21cfc06541d58cb610aa0cfc3091ad5036e06d8ad082fb05f4008c01115ba1d0459d4191962e1504591417d826e2cfa0bac237056905269ca8d4c826f4f3c59e41338d9e177a08ecb350586246a07ccb3715b603863a08b3881b72b7426a8ad281b319f441e40cf967e2ce43a68ae081971d1c56f40b38d4e26ca022c529008902ae1e989a4812b1a9c12640898bb6176203ac6a1123901962988074808b189c48240198a7e12b2009c1a11319003e3528954800f068441c4001801e2e7403286870026258c00080890ae6003c2be857f0cf217149b7808a8003019400380131d6a0ecc007857d0afe171402286531d6200646c583ed017a10ec410881f0ffa1dcc0004019801e15fc2be85c5000e004c75a83b30be61a3c2f585830b0204e40948dcf1bfa11c40629091144e12749908ea909463ae48408019169e191c94a40898026001c1b8817513410196007856f079203e2000c001261e373c04081271bf90116007857f0afa171400986810bf61a342b38441086e39e427e8eb908e612bc00cc0131d6a1bb47334013801e2e742b6856b001e1a042f9868f0a6614742968561028604f439980190266019402282770e76004a022c1b5001e3ffc2f986810e6604cc2fd868d0d1e15fc2c1889d098e109c1a382b3016601140658af480cb003c2f9857d0bd615fc33085c4802736f403240118e8a4e92007c0110ade004c00383711342003c0268011085a014c02785f30bf61a3427184e70aca222427e909301c207ac0998eb301960fac4e8406f86160d2a009c56b00231a3433c800706e20364007808900a6013c009856702ea0042009c5eb002634ec3468679000e0dc406c800f0112014c026804f1342222408e806f012a04e4055871b11d50256009800706e22684007804f00a61a3433c80d90112222408e806f0bd634ec50b81d50e36283a037c68d0cf2001c1b880d9001e04ec09f81d511d22752009c68d0cf2001c1b880d9001e0224029804f0ac214c4008c0cf1111003e008856f001d0046133800f802215cc0038371134205242f585970032003c2fe868f09ce13a4037801316d609d40fc8155042a086474440138dfa003a008c56b001f1a0433c86ff122217040db800706e209e44d081490bd6165c3438963175e003c115801303fe4a9400883430e3607544748cfa8027052400c868f0afa160c5a781390142191c4e489d71155003e13c814900321a0448883bd036e001c1b889a10bd6165c5d785fd0afa160c06d81fd02e20644007917301d202540098be71c41004e3438963000e0d140be8e931d2a07cc6bf400f8d0e258c003803b01e2055472780131d0639dc6ee8e071d12003c0cf846d026d064634781fb0021036e0a4801904f215c448885c1077a06dc2f585970afa160c09c8129040a4b040b881910142155408280da840b04e4003837113421a1c4b186810d1a17f434785eb0cf207e432390672352055414989911cfa38dc70d8d9f0d6208145b842798cf206dc13c89110b8208ac0a4800706e217cc3468561212604b409e80d900320504008919f22e60d145d58045069a2b4213cc679036e05242f587210bfa1a3c2be8583027a00640a0801103fa05c40fdc27b02a905260a4856f0292001c1b885f30d1e17ac37e80090cc22dac0a189a11a7604ec09f857304f20a140fd88e90aca2d6410c90930e8e04ca0a4c14904cf1a0433c84370dfd05260a4890f23d90526340867902921bfa0fdc5fd0bd607ec0038371134239347338e111d62362c47c8dce83ab27fc0034149a7ce24441de81490492099c8b98143027e15cc2f58d3b064e001c1b889a10bd634ec0ea8baf0ae20d0c474821916b204143a3855502650c9e003837113422ebc1a181d5000e0dc4474821916b210bc3a68657117233ea0a4d3e7175e001c1b885fb0d1a17f42f58679252649e4095813b027e03640a481431c3a07ec69d83270b5a0cfc099834311d208643a38b5896d717cc2be85eb0afe19845d34b5999ee16646854a179b822ec40618ddc93ff11b423a8dcc93af03045d84889800e15f44eb89ff06ea285a055c00706e24fec73e8d7d1b3e02ac73b415582aa22245b58b5880232ebc37480071d0639f46be80111b810646960819097631ba40038e83144e37025d7c00707620ecc7564191832204ca1a1c6e9000e3ad47588dcf0022362a0c8c34303222eae37480071d26370c9508df6974f06c49e64ba3836209d2065c0cb06aa36ca217c0071bd23a84756842f1b952e76039807121ed278e3248b82885f45648f2842e840f081c9958ada8cb7192c41744998cb648f2072c4991552039455a42c1966a1d1456d42b98572278c54582c315410ae65478add05822aa2159c2b905652e469cb936e9713) (ReplayFast.packedGroup 6 0x33821fdc3b907f60c3c57043fb8a1609f42c49157114a16dc41386a10e062cb458c857506ea127c3bf43b984fa01d423486d50c0222f419483b907f6106c5738c2b1916185c0208bda88372b5420d8bf91832303c182861722ae227c5188ba888370ca4187841b22ae229455f8617089a1a843818231008249d42d78bdc883731dc5e685b70b0601021fdc4670e26022a1dcc4670e2601d4045895f0daa180419488bd04fa01d42d786a107722b9c6638d3518562f6c62f8617061e1b440c0841b0e390ee62338a99077211343508703061e2aac26688a522ae0fec2db8cfc899b08bc93a8b1c88d31a84381827d00ea34e49a693c71a0230dc66c8617061e1c7445388a51b06209c2d78d4724ea16dc6a2837508d232a2232c07508b72bc4574859715c90f5622093b284fb243c2db84e300ea17f4261845b0a7a09f21aaca1f1442280c939858a85631b4432d427d91a2235446c934311b908b64f58a1314524d0c51b407586ba09f42e085c300ea1a0c36c86f1088a14c4094857100f644c4877855e80eb09f415885c10b8616dc03a822d014e01ec027802300a613642668c6324f21a44323422d8a6201d41ae827d0b82170c22286210ae201ec09490ef0abe0f5c29293050c5101d6222862109ce01d4314852480eb170c435835d0bce139c27185af028e009401090ef11d611941aa8279045a234c46f88d511b2235c2bb86cf00e90d76324817f0cda09f615885c10b8611142d7862107aa14a497f8acb1136083c30286d50c02490c498807b06520aec87380ef04fa052c17f88d311ae237c44a886d0fe20d744674605888a0f5429484e70ae22df431092ff0c0a130c2af4605888a0f5429484e70ae2479c310860487ab16dc33c42b1921e0ac436d85c10b6e11142d786210bce008c877866905761bf4168927f0a622b2c2b883d516fa10048ff889b09860dc410788eb0abe220c300912b0652219417f86810cfe0d743f790fd11be225446b467f936a248c4c3867f12951a064f989291316253c33fc611108919a615886db0b6e45ec334856b0d1119e62988688856317042e1807b0cda05fc2db8445004a0ac4273856b26464a42158c531027219b40bf86490fa2111494885710c52130c158855e8cdb170c05382228cd3013c02889d289af11bc26b465b8c7e0604853463585260402303c4e301e9181648990808bfb013c45045fba1e642dc75143738d9e0dca2f7c8110f850c061808709037e08743b5459b8b362b322e9c31d0e31166e3a3859b098e0c7439487190bf9166e2cd88290ba61d143a38c150842304a2e9c5d315ce1d143a385ef057e17ec3f19207170210845bf45fb8d9614cc88785fb1a8233e450c8d048bf733dc50c8d028bdf2f0429c83f916fe443c9c28d028ba70cd453d459b8a661d1c63c8d410e8a31ea263c533063a4dfa13dc31d1cfd02c636e91ca811f1abc13d408d811a023c0584373872a15dc384845107a222142cd9241102e292c2e9428d830219b212ec4c71671045635a852b226a0fe427390850a6a1c8c38f831d0bde045422a9051260a29fc098881906e2196c56d8607051a2b7412e87090aea1d0c8db8cb116f232dc42c81bf079a096631b90c2822b1ad42958723063a14d489a83f909ce137c2338605022a03d412c828d98e21d0c63a425989be119c273852b07f21ad489a85350e460c74302811501ea1c7c303828d210a1c2412c8cef16ea2a846568ccb19aa337c31a81bf04620f3c36584510aea17ea12cc4df08ce139c29583f90d6a44d429a8723063a181408a80f5051a09643a18c0a84b3137c23384e70a560fe435a91350a6a1c8c18e8605022a03d4842825904bb1d0c670425989be119c273852b07f21ad489a85350e460c74302811501ea09643a18b7884b3119c26f84e70a560fe435a91350a6a1c8c18e8605022a0bfc9c58a78822b1c7c303872305fe2cd49d48cab18de4eac5b98cd3199226f4118869d0e1215d40df815b08a21b1405984350fee0dcc3da87e30f8a230c9b482ef04b209740d181150fe5181629586b50e3e1c8c18e828d210a44d41fc84e709be17a4302865b8cb61d3c332c7471679196e59a87451671181607a8b35164e181455686e10e6a0ca45628a9f24c229aa302c0f5153e03d4562935701ea29aa148c29105b1047608e8aac8bfb32ac2688d0c8bf71a9c92045f38952129c7fc40118e2600421dccad107722b522f5c3c913c5177e5898b1f0a7e2bea263cb130a822c7a242c32b098d0ff636d8281085a265a00cc39500310d561fe848507fa0d542a08af68bb718f492045d98e962c52126c623049916b657a853f1605094e117830f04a5165e566875d061e2a420ffc3b9061e07fc549441b883627922c1c6170c2233f22c0c3110ced12662bb887688bb0c1c334442582322cd21dccad909322b3c56988930cfe4cf210acddf077210946f5845c811f023c10a457f8e8a324a2bec74315b915ce52d8aa7166913f659e8ae10e9e2ce2263c305265d13165198b4b16b512be5648b3b16160b8c55844ad88a64d4a08cc4dd0231125e3a6849689332b64554818114f1125e5568a8303022cba09bc6cf079500460088136890b0d5457c400180021262239c0010de50aae00082aa887700044ec442f800226ea0f4c00103d110b600089088857000424b418f8002))) (q (q (ReplayFast.packedGroup 6 0x271c20c847f0c964ef433086030446092c4a089991b420c6c714896080470fe430f822d0046083432581ee841b27f44fb820d0a4d06060ed835d03b6014c02689fb12fe10642fa88b721de4ef4157826b0a7a0f7451289410c7e4ddc4f38419004a01cc52c858b0d9243842db84730dfa283c1c5852d0bfd051e000814703b6060413d835d128109ee0c081db128209fc028804f00e20a0a0c0c1db04f601440278071075209fc0c0841905070fe430f9379045a108401182d713860a0c15e85c0883328f49a585af0b150ea60ed88eb06bb0fe430f9379045a008c210882d12f509ee0298051009a17ca0edc8eb045a233c14d83350e8a076c13d893c853701c40398848845b1b341ae4209933e259448b8397146d07be210863483b7248c4a2832f123d051e000814700e201cc4248741119d051e3668073269601c42e58585028e0ea20bac07104450006116800111ce051e3a588ce8003000411681db119e01d400f8025081645b41f1827d0b6e051c496817512661a7c0f78311125e0a3c49341ef8c92247c12688f282eb16dc03a827d22da051c49686d5060a07bc0ba89270fea24ba0f7c2e10681051e9a586490b6e082482b853d0daa0ca40a3833f02ea232c0f788d6841315d42bb8a2a83df23440e086450c661f94421917720b6255a0a3c01f004a102c1f18341049a232437a8703028e28ac4ee89e914d1051e3818611118223444f488de800308b40ed8329085200043a0827d00ea19042d789b9134626b42bb829b079a15140f783951166206c31984190412248a000c429045a076c4a2827d143a01d44f585af1482051c205801f004a18140dc81c10376267c48b831b0b6e225451b886710ae2fd42318a1302ae17f48bc83e30001181603a89eb0c2e0f3413e8a1d0b5e290431e85770e061aea214c22d0e26193c336422d80a2013c038822d0852162c30f937905be14cc857871f0cea19f415a834480474de40118605129626d429990af0bc2261c9c288fc8c0b4de401187450a6642bc51b89650bc2267c9c289168b1729344e3874514b110a6475835d87f2187c0118646845b08b42d781db0652108451e8a5904fa286c0f792391165092e10786d11282070432d417580a2013c0ba422d8c9223ac30f866100e21e3c11141db83b608b42db89f3049627ec30f937904f61e3c4a7898b134e079c480424b845a076c19484290a4e27f42db89f3004a01cc1ae89d10b160e2c8b6852d098627bc34f87030b5e27d44f8905b08a2454c42188411b0649d4273849308c603bc125894e8b1716dc4f989ed22da4d0c4f845278b5e27d42c588af107e149c4b989fa8a4f0fe46a0852713d908b60ed842111d6076c13e8429009a014c2db93bd07ba108433c802500e643bc1c586030d0e08b44f58a29146e287429684e70d3e124c2ff9153024e04ec07782fb0c0a0552343c1db04fa10a40268053277a0f7433c85af06521d0433f86818c8626c233fd0ef1345190e4b8905b0d961d7c45a872d0b16190c49a46798aae22da0edc42900a601340ed847f21de4ef41ee86690cf20fe40118647045919e633488b70aae19b65298a590e962732334c04d00a6192c23f863511d6193e39e88e68c6b014c028807100e60fe401185cb1f3a169a0edc63513f60fe430f80230c8e076c4d3464780e201cc9a585ca8c6b191c4fb442980a6013429e8429041a27dc31a89fb0c8f1d2c4d3420d8a7a415c4fe827d041918d61fc80730a6615c49b78629a04e13aa293c53b0a4e274442d89f080474de4011802520b2443c35983250a762fa2302c5fb068d17f628e802500e6139c49085b7071517ce77c8fa9081e3eaa2e0c053009a3fa42078f0c8b0316047eb417585a205d2149c299020a0404149834485b711cc16d415d82ba3c8219eca3f0679165e39e874119bd160e371864f21964cb40d583c900f51606785840f1fb90af616182bd15410e261c4911a8abf1aa49a345118aa2412221fc55123960dce4d78e8486871754102426983820dca067c70b0a7609a41a1843f227a033a1feccdb0c960d320b6c49d11da17b426240fb850243a407d926d062e1c441fe82d1062e1c448b886db050208fc47f842d056a16ac0b644e18d3a0c3489644d995b62a0c1968ac486572b6c1958ac485271b7c14944bd8c6a12f408244cd89c203d224fc8a7126e0692234c6751389119647690750192393c73184b3085d116e2418204883b1b6437f8de70971106e1e3896e8827462c3804383883a17b20d6c1ad1e263ff42078ff8835b06b4787840d1e2106b62098510823717cc7ae40658636071c4328065023605948f9831b038e21948b28ea6823714c418d81c710ca3a9c0d680a700f623dc1c1840080cb0c6c08d81c710ca3a9c0d6806487f7045429586b517ce073c8f443b98c3216021d4c8e70b762ca2127c50f22ad07fe1dc824f03fe2a942db807520ae22f4441853d0e2627243ae41ff849e0ee413e8075154a415c45e85b70a7a07fc2c48c0d0dee30420ffd0570a7a119c389845b20ae14f4227850b20aa210c87e85af03fd093e1dc8713049e415c29e85b707f616241d4885b1082209c8a482570f4d0fee2db90570a7a22f4233871308c9093e03a8af30772142c1fd841b22ae229c45285b71b06209c5968ca9049e1e9a20dc27d061e092c4c791490b6e) (ReplayFast.packedGroup 6 0x15c55286a70aea1c1c1e78159089e0fdc1ba850907024d0c5fa8017074202f442c8861076a435c4158f3f0f4e106404080df012a05dc26a84a3094a0d843fb823104661b1c52b8a510ba626720bbcaa500ae05641c093430a121a9c1e78017017a2fd442c90d71e7e10cc0bb92b1033e1dc20bbc1590a122a9435383cf002e015c22783a1268606f43838381017a0ed45fa885921ae3cfc430882b0f4e106404a80dd0226025c3a7817705fe052c2998cf082ef05641ba8509089e2a945fa886110560e8402b81bd0d4e0f3c00b874f1396056c0e888590e0e15d42f187a701be0e0486b8f3f0102106443187b9104610cc1da83f70b0a08f40ff866b0466070c77b817703061ebc1f441ff8d4e15d42f286eb0fed070e3a789cb02b607442c28233038605de0cb81770435070e05e92030eca1d5c402839b0ed906f622793430a120e8435383cf002e0ed45fa88611056106421984db1062067e427854a812b0dd430485050e9235ac95880950eea129441a415980ae13b42c280f90ca620da02bc0571619045e18d926481f30f6415f81f680af015c6868aa501f234442768cb103fe4fe207ccd0d0c3e0c948578b8518fa079c6584099a142452a02bcaa517ea218441587a701be0e0442c90d71e7e02041ba8509089e1a9c20c8855114a4d0c1d083cf002e10c41da84d30a7a02f401a86130aea1c1c02b80f92296444c52b80991b2e1e740de40f997ea218441587a701be0e0442c90d71e7e0204284844f0d4e10641d083cf002e0ed405e803525621dd43b887690f32291c48a832514ae067c08b4057954a2fd4430882b0f4e037c1c0885921ae3cfc04083750a12113c9a183a1079e1a9c00b83b5017a00d430985750e0e015c04c879d01f24ac43ba8779104a10e4208840d022e430c1b081c30eb103e63838575089e0f3c1ba861307024d0c55286a70a12005c5fa885910c20e841da882b21ae3cfc04087a701be015c04c879d117605640cb8855114a02f42c281d1229605dc0de923301f21ba43a840f98a123e6429983b51ace135407c41bda1ae3cfc1e787070455026605e803510161ddc21c8099082210348618361037a0052115c411022e06fc861421b83a2065c329821b045648cc7c14419889e14241ba87a7021e11da1f1cce5193d0b4e0df823106ea0e3c4c282d310b20d3c86043df996e29fc65943dd8e862b6a1ecc82907b20f742638d2f197e174c26843dd87b20afc18e93af0ba6492c65f8c2317162f5411382d9161e0c341088fb087b30afc2e983d9206e32f43a78d2687b32c1441485d307b21d3c5c68bd7140230921ecc6090aea1c1c5b78bbf0c7206ec5ff83d92716216417f90c31c620f3c57243d996de300c5ff43d583762a121e2c69b0d3a1a6461043a9960e2c4c5938b1f1efa2bb21c5c4950efa124a1c2c20d0a4a0e140384373a75a06d488783d50b064a2a1aecadd065e2b1a0e2c1c521690c9619293ae86ab08dc14088ed085a0a8413b43378dce10ba07dc28310e9028e28b85110146049c5ae4001800203ea032c00100c90b5600082d48633000446d42df800216ea16ec00111450b5e00092868477000411d42bd8002265215ac00111c90abe00091ce814b0004052429b80020f1208fc001023d002600080088507000421b427b8002317213ac001121d09c6000846084d70004483404580020112126c0011205077600081dc849700042eb422d80020f7a106c00111ed05a600081688413000447a41c9800207220f7c00125c5076e000827083030004478417580022fea0a3c001118d01ee00083d880e7000483f4033800200ca038c00100f5014e18b80530c9205fa029c0750002192411c91830a923ffc9268274809f22f4557874f155101361ca8fa8804b146c5c4402382622d72010cb77161e142c53e40018002233c3a387450e82238c473842111d5000614d802311d60004467874d11c5000602780010aa2007e8e5812306e5000602792430c92000422284410046008400f802507c60134092404fa486192400084450882008c00f8025009e01441f1804d849a0132028c51d0a21013e02783731cf1013e2b38000809b4d2c47588d311be236446288c111a2235c381863d0aee06ec30d850d1409008e011800100e6013c22485e70099013e29985570f0e02dc8648212809b008c0008073089214d4836804d00e6158c314404d8a66008c0398001089214d483680510cea01c441482df009e19f415a8053206e00941c6802101e20132029ca0b13561d3c504404d80e20b7c15c8f38804740dc9a5807100e610842e540018002008c02682dd00e214cc41485e1221e08ac02982dd0a66443c2f0802500e627343a189c30bce1c644d1850307160c6435b40538e8e1d3c48b8a53043a174c104404d949226fc0268a4309a2174c38c8e651052264c192862512ba24345178763127101364df87411491008e000802311c6239c3a788ce8047238c04386fa800300040a38023009a180474286e100a6155c4b68929066e262a029c6010d0a01c4366934b00e619245c1918502e9013614d88c5066a233a011c1470002008c742855711a5008e14d8023028e1cf410688b70a7a19a42db874100a616bc33f804d277a0f740c083550aa6190a0c0c5af0e82130c3404023828e0004029804d00e206040ed802313f6)) (q (ReplayFast.packedGroup 6 0x38d41a78043040a10bc2ea8e4f1c0a36fc164825508121f5a021c2ad054e35a433d80af01aa01f471a804903560aa4736829d1caa004c740827f002a012c1d780431cf602fc0348e7106ce473449f8e051c9e00e46df825524ed02be03e8e35009206ac1548e6d053a39540098e8104fe00542bc8577093a130473a804b075e0e6440688050fb6222c1248e4f1b7e00dc3ad80431cf501f605d80ff030239ec07e84c11cea01f405c80bd015d03f60098e810176060473d83b5093a01240d5829d1caa0ab41538d690af615e42bb8575066e081472785d51b7e381412a81610f3e20141cc889d1ce902ee02482a91cda0a7472a82ad054e09fc6b4857b0aea02ec102842f0baa393c7028dbf04aa05843d087d706a20b2205dc67b0175035673a83bd0b4902ee1568d690859010e1e38042815f35ec95a8d9c80fb004c74083af0096012414e8e55002a35a42bd857500d239c4215893f1c0a393c01c8dbf0eca0954204406980263a041d7804b04fe00542bc85770aea00ec965806d0fb2203c401839906f6135423882cb1b7e0924727404983560a7472a82a71ad201a40d081a301aa381471a814f0856167c738807d009205c403885b9044901f633d80131d0200546b48579093a12fc1858e8b1cea060473d87cf11de11c47438055827a36fa024c1e5045a0db2009c0550026012403e8e19053a395437c8069034212cc70283c92112053c27585ab1bb101f602480131ad206740cc807d1caa381437384b309760a541e983c9031501f60ce931d1ca9012613f857b0aee02ec70c81850f62203c2bc8049093a12dc25d8e8b1cea168c033404984fe15ec2bb80bb1c3206143d6804900aa36fc01b8579230e37d4062875700fa02140578d9c8177004c02a8dbf04fe005414e82a9055a395473680bb06a203f41e081a709d638d42b2856f0dd23a2c73d82cd0e56195c3ee88530ea503f673891871ad203f433d842c81fb37d42b585651d0e13fc745847509de2c1205dc2ad054e004c02a8dbf1ad215e42bb849d096612ec1028e75017639c41d58399100e1fec03084750ad63a1a05dc4b31ad20f0413c81ab0b1a44642b581ef0d12413a034cd69033a068470c8e05054e0ab41a140139ad2004c20183548027119c02a8dbf04fe00546b4857b0aea002471a8013100601847388489090201a421382ab1c0a132c72a8e6d04aa0584989888a8027119c02a8dbf1ad215d43c687a9017637d48c384b301fa39c42448069084e38140098e5481fb03449068e75230e12742bc857700c20eac96840bb802a214204dc8511be901a61e0800902e625d40d8803102a207bc4e091bc80c315e42ba839f00cd015613f8d690af615e42bb857500c204f474380691c9e015409c8467091638646bd8e71030a0fcc3d687fb06f901a6030827f1ad215ec2bc85770aea01a470c81850f5a1fec2328467091615bc738839f1cf501a66b482ad085e12cc4764061832e016e1e4807080ab0a9c15680ba802b005402a92d31bb6041c0938dbe80ab005402a8e55021a04246df90751bb501566fa80551b7e041c6ed810f1d0200546b4805b050212f202dcdf500aa36fc0878e81002a472202ac01500c2016c02a857b0af204f409c8e871af6020483a8ddb0216031c74087550ee2026c1f880678ade39ea00ac06100ce15ec2bb827f002a3a04087810b022236fc6ed8e55024e032414a829d054237d470c81850f5a1dcc6b4813d02723a1c6bd808101364bd41f283f11ce239ec1a582f104c500560348ddb021239540838dbf04fe018402d80550af615e409e812702723a1c6fa8d7b018e02043aa80150ee21e5497a80fd1ce212741f041f98102077e09c8d7a83870214060c1271be901a613f805b00aa019c2bd85790aee070c6ce8069018203440648df51b7e021408687571caa1eb414e81851c3101a613f806900ce35a42bd85790aee040c9068e63093a12cc73a842f073220343d7818503bd070e03480671ad215e42bb86d702064834731849d096639d42178399101a1ebc0e181df9c320a741538e55017604346df41c38af615dc0c2827f043d06f63a38b7e833f14242f7936a82ef11bc06b40df833e005c06f8177088a14c431083ff099e226a0bbc0df002e2c340cf81bd06e205dc09f8e3082ef05dc2858c4b19e22e9481f88630f7249545f6417780ea05dc0e18c4b0e9631220e1cb3f09e229c20dec0170a62037c2c2868882ef05dc605419f802e037c2c291f282ef33c42788b7882b32a940ad8a7081bf056406f801702ee067c0328c9a833f01940c1c6e5194105de15f8159802e14c40bb85e7154a05645868227059e060c2858bed140233c20c1c15b0b0a48d47c2415981be2db45d08177002e05645d2874d16f105de23580df002e18ac0bb90af18e905de0bb90d3157105de8698c9a82b318ac29d859281f31c1c1e8825881bf2b8406f8b0d002e03e40ac8177043a060a0bbcb0d01be056407c81771896005c2f3899a82ef005c58680df02b203e40bb8183974a179c52f417781be056491383510665056662281e7174103e617085850f261844285825b0e3a229c1f3874d188a2e842508231037e1454037834f03bd037e00b8b0d057e16143c98575154a2ce459f86090a160c2438e88a715121efc9118b00812b31140fc8c4a80af03e4699401795e6) (ReplayFast.packedGroup 6 0xf7427e407f8dda2a8203ec7470e8a496c69d8b8c80ef15bc14d407395ce1424691406d8aa2022a035c0771951019e233801680c3189c1c2405f8e1e0ff202ec0f30235016604f814880ab09f41b9404b8e222522024c3c512a1011e121802d01a20aca021c683096100ee3838a048073037c5964037801206042b840359a52321c6138397171d00be2948387217e189c933820c802b0404082845f01a60e42002c5550009004e2b2856f223d002e1e4896e800b1b7c86f4003802a3a0400580051bb6000c6df80c302f61e4400a8e81000a376c0018dbf00261e140bb856d1d0d000e00180158ade004a001ce81027235ec060800b000600146ed80470af615e406380810eae1e440bd400b893a004c0058e71000a00ec6ed40038026002c73880051bb600dc01c803500ba017c02c8dbf1c0a35ec00a8e81005e119c001849d0077129c2548e8b070639d2017c00b1ce2004c01b8dbf0072381401a8d7b077e05ac0394015877e122c0b580708027002c738802f1d020f0473d80051bb6011c00a857b0af200ec6fa80c7008635ec01a80bd01021d5c3aa87830ee201c40cb80130eca36fc1d6930b10a2099473a40138af215ec0028ddb007637d406380431af600d402380810eae1eb40058e71005e3a041e081970025010e02181391b7d010e0058e71005e3a040a08e87078207bc0028ddb007637d406380150086119c071878d109a012424e85651d1612ac1398e7507ca06a2024c005237e376a021c00b1ce200bc74081411d0e0f040f7803b1bea010c2b280051bb6005474584ef10f61e6c3cb8d9d0fd2151c20591b28087002c73883c1000a376c24e84eb0aca3a2c2558e750b7e44f201dc03b005e3a040058e710092121c7438467000a376c0938dbf018639ec00a8413008501260058e71005e3a040028ddb009212742b585651d1612ac73a913d0f0217b4313812925fd01260028ddb001639c40938dbf018600dc73d80470af615e443d87910eae04b40248e75227a1e0431381291af64bfc03f90ab1b3901262bc85770b9d010e87c8d9c807704a46bd402f9cf600ec6df80051bb600bc06380c0805f39ec01d8dbf008636740178049024e07e46fa402f800a376c253802f1d1501260028ddb008e15ec2bc817b0f22012c3ab40439cf600ec6df80430092012e01a81de809302e40058e71000a376c02380150af615e43ab80490f22102c20780f71cea12742f640438076070c6df403b801639c40028ddb008e00dc061803b1d16010c24e84a9005e39d46ce85ed0172102c024807f010a35ec0948df4809315ec2bc80ac808700ec74580051bb60ed443d87971076005426b85611d0d00ee0028ddb01860ed40058e710af215dc253929910f621c40f684670f2a39d43c0880b07ca0ddc6ce86ed17863952017c00b1ce200146ed849d09524b3473a400b805e3a042ba857900160ecc1bd846d1d0e027402a402f80ce15e42ba800b07620de41f68d7b005e36fc1cf847502823a1a017c0670aea15e4005802f06f20fb41f58d7b028a3a1a017c57b0aea01ac1d883ab1cf639d40c08e35005e1eb442587a11c0a057c0eb81de802700146ed857b0aee09ec4b78e5521523862005c7f90076004c0218e8108e2002c6df40438ade39ec40087af005e1fe4402803b000a376c0218e7501ce15947454043900600146ed8047002a0eec485819700da02e405f8d9d064638d2017c0051bb615dc1d883ab1cf639d420d82831096386472a84b51c09004e401878d000a376c00980d71b7d004e3fc803b001700146ed80470af615e409c81271af637d404080c70ea90016002800b000a4b4c6fa80c5002639c400a8577020a1274017880706be39d425d8e8108e247bc04e402f800a4b4c6fa80c5002639c401d857b0af21fec04e8e810976018473a847500963a1c3ab8081028235ea009c00520ea01a471a81050202034c00987a5004e00b40178dbf1ad2010c72a823b034602bc0b98e048027001408080d3004e00b40178105002637d483a8dbf1ad21e240218e55047605cc8eb8e048087117c23982db031a0984371848e80270014969400ba0ea36fa002c00b000a0abc738400580160a6473680051c32004c740827f0af615e42bb8575076601246df80c9008606640cd8e051c6a47f4233837b10021fe43d78805030e082c6ce8323077a39d41cc849d020501260098e810766002c14c8e6d000a386413f80150af615dc23880491002200c3d7878d030e082c6ce90f90135002e0028e1900263a0413f857b0aee39540ce81850f5a1fec03e8dbf001639c404ec3b30091002e72a80051c32067413f857b0aee06143d687a100fa36fc0578e050df21e143b98015078625d42c8817303a200c41c691bd08ce0f9405380e31af6002c04e40af8af615d412a816080fb395413f857b0aee001470c819d030a1eb43b980431ce20f0c09381391bea35ec03881b5036238d40a68e0480d306d40ba404384fe15ec2bb80051c3206143d687fb00263a042bc857507660dec236813d1d0d00166b482a7055a010c00285d5040a114c2164005853a39540218467054e0ab46b48069069639c470281a1002a04e46bd8005083639ea034c069139e39c2034c01300860dc443740498af215d4238837a80870aa4736829d1caa0ab4153827f1ad215ec2ba804900fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1045668ad1113e435c42d853d114a113c568800f15be1a8438191250e662b643708083a3222aa2037ca6100de06ec53c406f80ea0104566800f15be185c56880bf00de0ca453c8083012e093c17f91052282463456c8557022613dc567409780822b340078adf0c2e2b44453889f126e435c8998ad8810729e453084ed00822b340078adf0c2e2b4435080bf156a058c0728121093e030a037c07500de29840208acd079e2b44227800f15be185c350870314f2020c18993611552025c56c863f0519025e00785ab0b52023626e8ada810713b40208acd001e2b7c30b8ad10186093c29e88a7126e0352037ca6109da0104566800f15be185c56886a1017e2ad40b1812100de030c45382351552069449b8a7880eb01d42db8077801e05f203ac0cb001f40dc0208acd15a22b5c1ba82bf14c2186c299807515c229fc56a88290a12113c1e78a8f071e056c4309149001e205429e84d301060fd203ac041159a2b4456b8375057e298403a8ad3089a1b2c4148a8f071e02cc42c8ab521ae15644be8ad480eb01045668ad115ae0dd42ba82bf14c220a4547838f10aa01d456d874315ba2dec2e9871905762ad417f897880eb1c1429982bf14c2186c30f8055215e2b3c55a8641079a06fc3b7404195a2025c56f86a1019e2b8406c8acf008214f42b0855101a62b541b8850b05e61d7c4548075156a048453080a70ace100203ac0d9159e025c56f8ad1008214f40678ae10aa22b54179884110ba155456986a100ee2b6c03a805311062b7406d82b9169901de06c8acf012e2b7c56880410a7a033c570855115aa0bcc42183d10aaa2b4c381860b09ba04cc56c8a790b562b5c456806514c1010606c80cf15c2025c5688adf0e06449456c807715521b848ed896714f239e41948ab515b6182c26e860722e62a3c118917700821f8c285855f15aa4824569407784fe01dc55a89a905c62b7203bd12515b209fc5678adf0d421c0c53c808d15b6137430380770a6215c203bc6d5088601dc16a93cb151e2b54227896a811b1c343108075088a014c324924305720b6404691eb035903660678ae10e1a155c03180cf15c222f456e809702322b7a067c0e3012f2b442f3852f15ba411456b80e715b64dfc836868905fe0a0404b80cf151e2b3c0798ae101b22b5407b831d156903de2a183d1089e1b0421a87b5108222c415f84f92746298417281e281e741b4140852f26fe19245c8817f065207c418e826c81cf411456885e701ce2b8453f906d1c622b5433a828105fe113c5f38a8f159e03cc56980db0a7e074c56c9105057e0c74194826c81e729fc56a844f0e0e2b5c2ba8add0d3615543b3912514f20ca456c896b0d862aa452289671569039e2f3857c81b30364071c72901c601d40be40e38e52032a06cc5e715ba0f7406bc62b0a320f5c9bf9351026a2e2206ad12515b1034e56886a10aa2155c2aa8ad5159e2b4c2858b11267a210c4208d8321fa209c23b80db210e2b5c2d580c7912a2b62062c0751256032a050cd4b01be355a02cc4d115ba1d0c160404b80b233645278d508067326c9988c9880173e447c682571fc9001e0e380e705f649b411f927900663b3408b80e7038e0bec15f868501e600cc766811701ce071c17d82470096050475382bf047e040409c824b0d0a1ccc06c84e709c6002c0508007018a0d6c1ab8fc4800f08644c78f9b1ef23d3c06a80068143028410c898f2005028605080c5818e0312050cfb906b23f9a019c1c701ce0bec11f926d0096246407b804b01ae012c073926d038e0bec125823f02720afc7538141048e034c3e4920b014200cc86e89190d2206c40ba836f07b6038c15c808b2005034e073926d038e0bec11f8919038e039c17d804b01a603de06b80d881a73a9c02581c701ce0bec11f80d30e22482c12380a100660da40f488090cfa050409c836303ea47dc2ce8d3e81e71ccc23540e385723ce407140e78252012a071c5ad1609034e069804a81af06c40ed40d59ee23ebc143900281a704a417c40c78e9a0972025c1c726e6031c02580ca81a3124c22b9284819303c4246845a818f071c9b9924f018e1b5436e85c4818f251c39940c583222cfa00bc0171a11019e59280671659030e56a8adf0b122b32060c5750d4e08bc3e640bf95be143c56640bb888e170c038402d89d20b74470856320ad009e013802d0dce07ea05cd269013502be1ca82e7054502b63a58aa0813f06d41118071014e0f0c81c4073950e159c2aa8b1715be02b4370809f0c020ca4324853d0aae01cc57880af017649c45378211017102ee04f80af0a7a155c2aa80731592070458b8adf015a1914370860106521924578820f0172088405d8b33017b16c403840bb88a20f3c3838895026e219c41f903b07de13ca05ccac9038219141e7870722d629bc30d8a310f6607849b687bb102e428c0bc803b07e2105c1c983950b4e2cca057c5750aee4eda056c55715fd027e2ab8aff150e155c2aa8af10a7a01cc58b85510ac2191456f8ac9166e3cf40e0860d0866027c045803b1d5e4774725409f966e10cc3068ac90c8a276c518808f90fa1962039caf1079e1b848c7888323060cfc11f8113093619340bc809f108613e427a925d089601cc0478a3a813f2bfc58b90fd11262cca04ec3a91669026e91285a6810b2154601408195ba) (ReplayFast.packedGroup 6 0x29bc5788577037610cc79a8fd908e2199a05dc00f0e9a2c8a027cb3715f62c1c8a7800f15da2cbc5418a6b0aee0c440dd804e813301e4024853300ff2cdc0248424802b39ac2fc86df0ad6050c09682fb063219f400a40798ac2415c9218533224a39e403c86850dc215b40a1813d025a21d447082df189a0bec16c923502aa09447d8807f1f8101e62b480790bd500663678018812f06fc1e88705240e4db488088af058d013e38183cd217a093a024c0490e9e1d0c0074049812e137453f80490c6e2b7459083d1009e0afc4148533206e29b4550821316520c0418e8ac6809f012426e8a7f16420f443838add0c6e15849bd910f15422ca415f8a6d043a0c341ea876a8093012404b855715f9012604b809909ba44940028b3116422bf42bb8707016e15740278b1508a22f9c35f82bf105240dc5368aa107f62ca402486728133137453f80978cca0012046c74d0009006e8b2801a8113165c6ad408387a20e5429f895b24b9020618b81270101017602e8f5d1ebe128c7ac4075844e0b6403a40818472313203bc22700eb081c4194003837e08c4183807505de346c3f283cd0c6e000a03ac231180606fc183937c80070c1c00193b880d30bf409a82f4808308440dd82b0801b010437080bb0472313409382fb001a03ec1e38ba300e101062b38e78803f158473c4011824e1dec0d78276801b08e49cf81b30c7500160078729000a003456d400f8016001456d83f915be2b843248011001e2b54296801f0a1a2b340bf806908fa40e200fc00b000a2b6c0088ae1001e2b549218ad3003e2b3c5088ad90b66002c0028adb00222b8400f8acf24862b4c0078ad5142202f456c401f8882155c29685708023002c008800507f22b6a008cadf09a6001456d800f15aa002c26f84e709ca2b4c56e817d0c92004400f8acd008214f429f8e79159e1a14220807105be2b5c0378a6101322a3c077895280df0b74938404195be1a5c0078ad520b6454c421884121fa21743628adf0d2e001456d86ef0576010431182dd00e2382c2d980c7159d01060058313073a058a00fc00515b619240bf82dd099d00460028adb0c922b7c0078ad50a1a2b34004817e800b002c002811509ce1372002c6530022032c0078ad5000a2b4c00f8add117a2b3c1e8801115be182c3838041064201bc421910502662b62020c01f15ba002c49881b7057601043e2885900222b7c305800f15aa141c286871b0e2a2b341378a8f00ea2b5c2ca838702ae097c24940758b0e300c1b88a61014e0834200406f801e2b540028ad3003e2b7445e8acf07a2002c49881b70daa010442c86af00222b7c30587070642210c0998ad90c9a16ac8928ad70ac21a7c2c383710922124c22b809b052e277a002c00b003e2b7435780110ca6032c49587670e1a00140db818e8083007c56e801115be194c0078ad500160104283850d159a09bc5478adf0d46002c357837f1046003c56a87070196031445e86d5057a2b3c2aa8ad308a2225456c864d0b56441404d8ad7052e15d492b8aa88083435c005801f15ba1abc0088653001e2b54065892b0e1a22f40db8acf06422b4c3b3818f0009007e4c4801180222b7414482bf14c2183c005826f151e003c56a83fb206e394c5678ad7063a15d46018ab510b206fc07c4011801614d415f8a61001609bc54785390d6a443c38c85d315ae0bfc1c58ab501ba08c40ec400f8016003c00f801115b61334051401f801e29fc0468011801e1544007800b0022115400f84fe80231484005400f801a032c00584550a3e003c2738e53219e04c44bb400f81020036005800d07f22b7a006c2750021002e0078adf00162b5c5688041159a003456e874915b60dd45fa817d10c2490c4158ad301b61dfa006c27500822b34568800b15ae003c05f8adb001a2b3c1e6843313f1003600788bd0195002e006806f156a01d453c800b0b6e01da005c07500162b543878ad1001e2b7c3508703008216ac88d838915b21e0421d85cd15522b4c11a844d016901de56d8a79001a01bc55a807515a2003c56f86a1008202fc53081630242229c44f83e7209a08f46e38157155245c409d895880eb002c56a8ad1001e2b7c56e82e3155205f437091cb023101be006800b049a2b52006c06f001e00342db80ca80df01dc006ca7900162b542a8800f15be00343248adb0e922b7436a86ad0c0e1bfc28e82bc801b2b4450387330e722b4c3708329089a030a005c041159a003c56f861715a21a8438180bf089e0f3c03a806f14f2003412782ff0106281c5698097151e27240e387c1249622345548329045e1b4c061853d0aae1584398885b011216844208499104e2b642d587bd15ba0b64730800b08f5030e5478aa9045e2b440078adf0d421c0c892909315b20ae496e4097810601040078adf00de01d4097911b07120dc414280d306821ce2041c041159a003c56f8ad1001a093c17f8a7900de01d422785f90c9a192456c8adb09ba16fc04182292441020e17f8ad1001e2b7c3508703151e27244b5924b1551003653c806f00ea010456683cf15a2113c0078adf0c2e1a8438180bf114e229444f881321ae4adc42d81130a7a025c328864d0c922b3c56c8adb0aee00349c88371156a446c2e38083151d025e53c806f00ea1c3402080c3151e04bc1c48365050a06e41a080968187)) (q (ReplayFast.packedGroup 6 0x1b1449d4055807206fc3838037000614cc9b7867517ce2e4419493af05fe0fe400b903710520afc394800f00ae2a6c0618a9514e62a4c2ba86150fda19141e890c315221ecc02a4057a40e1f8c0429207209a1fac3f187c704622ca4540931109c208443454055a6821a2201cc829057e29740019037057e14cc01b936f0cea2e4419493af05fe005c1fc861f215e29b49218a691cf214f4324803916c62d847be8b5f099e05fa01cc23105d2217c3f184350d8a299201bc0370006005c81b8829057e29fc59a80bf00aa17a43269097215e015c383803916e62d9c5348b57168e2e2c5cd8231210615d422786c310d100e60018a7f057e20a481b8037002e2cd402a85e9215e015c299872505fe425c32686510c6202fc01c8a9f03761c1c02c8cdd18de32fc65a8ce30c2a08c422783d1018d016602c8c951a4a354c11890830aee1b0c3f387e280b308440dd87070ec631fc3b5405799a62e546a18c3119224d7c5ef40558006005c53f8055063a394c5039037006e434c29982130a7a027202ac037057e29ac0018037206e20a401c8ac50e52003c54f8763164d00e601b8017166a40dc4148a79175a2f8c98a8a76806f012400bc0870007001402b80171052000c276903700fa14cc02b80171052000c2769037027e00dc344808e806f04fc2998057007200dc00b8003206e01642b8904f00be0adc2a085430e8a134458a805515f9017e00b8aef0e8a00e202cc039002e01643a28aee80b3159409d813f02560c7429982bf00ae00e401b8017105240dc919874515420d7494a80d706b61adc82080c5068e260a02bc039002e0fe402c4039800620a402b90370071015e00b83f909f900de001882900be1ad4033903709da015c00b8037063a01f69d7808e80cf001400b8057063a4ebc2684057857e001402f86b50a6610c400b8829000640dc050844508824dfc17f80570e8a2a84059832f00ce025c3a2807d1a260b4c5c3407d865e150c0cf845d00f9019e6828a690672346202bc8290142111402f86b5000613b481b871300ce015a063c5770d86176a059cc7b192e32040cf8c84812f2e0467986150c82025a050c05f0d6a005c414800309da40dc047405fa06e20a400b805f0a664dbc00184ed011e017c299936f002e02842b98b0c814340dc414801700be14cc38f862d0e464dbc836800309da113c02480a1166a1b0418e88bf19ba31bc60280b316e5023e26880490141017e8368533206e04540e780d10929005e81b86ab0bce005c2958115071604ec72940258c6e03e404740178bce20a40019037004a005c00280c700be10843a38d02818f179c21080d480bf174c00280030bce009481b8829002e179c15f8421037a079c5594025804a001201bc0df19c1009629989b705fe34ec3168d411052000c81b80390ba61d1c06c8a9e800700140128003006e0c749d78b42806f00140128003164a15fc81b8003057e00940028829163600dc55080c7172d00de00180050e8a2c92012c5e7057e000c81b88290a661c642e9813b05fe00945828a9914ce2b5455f8ae905a62c6a012c5e70d5604541c5400380060092011c0371135000e011800307f215342ac861f00be085c06780d3000a2b1c57e8b1506762c22069c7450009031606283eb07e23b0c12a8eca818b03141f98f9504aa3d2a062cec71dca3b1476f86ed2541008e00180250a9a008a012c9810256223a011c51b004604ac4db8058804700942cd80230ab240dc15f80cf0a36034c17f8005018a03665838a6b164e0b4c56240d7882a3b6c7f940cf819e001206ac7471825033e28d937b0e8a2a846a08747153d009606b851b21720162001c51b26f640dc15f8559004607dc0678003263600946058c7516f233841ef838f0e1206fc30a857510b2436c5e340258a36000c06982ff130238b406783e526f640dc15f8559004607dc06a8e65004a400491a8b2d14e20dd40ac80db01b2327c1698aa081b732341698c2e81b313542b28f9681ab146c00180d305fe033c9bd9037057e156401181f70c3e2cb406d8a71043a036406a8bfc81b72e8464d82d31889034e391939d0e49000e06782bf0a364dec2ac90370046044c06989b726fe223c2a78003165a0f8c18180da800731d40018cea81a7044c06782bf0a364dec2ac9037004607dc17f80d301c6302c63a8b7904620e3c0df937c81c7033c15f851b26f6156481b802303ee0bfc06980db16da2ff41c788630f72495453b40dba06e07dc53880d985a62a9206ac985037629da069d0371659033e81b8b2d057e146c9bd8559206e008c0fb80cf1549008e28d81151ca61ad40118976819f156415f851b019e32c463a8b790bce18ac90483d7046206fc1838cef199e2e2422686c5022610d49e140cf88ce033c06985e715e5034e57985590a3640dc291862b07ae2e2409a8689080e0dc481f88630f962cf40ad874f2622326a067c2bf14e1031e3b18be0818b1d1c00240c394ba084453940bf8d321a7461c40039816000c5bc40bd8db60a4c21687b7055500fe2c08a55007d026604c80bd03d6354205ec73f03e502666a58a231a91013e299804f019501e60c1873f1459013e29685070e5214c4299851d00f215b42b09125013222f484985e90bf218c42b58141028604f40fe804f0bba02ec383800f0e9a2a1c57f8b0b1666) (ReplayFast.packedGroup 6 0x2cc058864500be025c88287350e6e021c2f485f90bee15848b48079141a028411f918f00e601a408984050862020a004c0870162028404e8079012e1a74117870708a24b72003c07500761cc4397804b0dc21b7436a86df0d061a1433a872900ce017c8798009001a0bec0a185710046001c02690d50025001e879800d05f6050c2b88e21000d00362678874800f001c2b588fb00460774006802100ed00368798084800f001c289400980ce017c03a803b0dc21b7c082873100961b7436a86830d0a19d43948441088e15b42b78e21074a002404c813b001a131416c871b01a6017204cc1050ade111c22083a50ada002422290f30042021617d814b039a02a2010c3170041019e01d90f900ea1b8436f81050e62012c36e86d50d0619d4394805f0102049c096804d0042019c2b788fb00ef0574062800e80cf15c400484470749008616c810500ce12542b88021088e0e9402e406785b215bc47d800f057206b4062404d88820a2c2b8403b8dc2019c36e868505fa054c0e3801d00961b5436f8729001e00ec3a580bf23d6013201dc03b155d01d636a8049010901be3a5800e80cf007402586e10dba1b5436f868500ea461403791eb00ce0654095824480df1d2c0378aae80cf02fc026c08700ce013405940758e52003a037c005007729b401d8a848097001436f86d50bb202e200dc09904ea012a004c0091ede28547b84009801240b425590248013285489d40078272001c0779318800f04ec093856f0aca035c06c80f109ca03440298009000e43cc037801b0d0a1cca004c127249603d4078848d0906036c2b2856b0ade01dc342800900e901de3948e7917ce0474710807680eb049c8c6924b0e521c442b5856f0aca032417d872f0be221d41a6811d00e9036e38882d9052208fc17b406f8c9201ba06cc0eb2631035e06b856500a61b8473c806c81af049c2e8856b0ade159406c80d704d601441a240d785b2100415c80d71eee3f947f384ef15d1036616c804900a60ae48c68e8500723f8206ac2830dfd00de1a491688007000c01b409980060262025c003009502ee00180ba8043000c0104073800601ca04ac0030129034e0018b768197000c06540d180062722067c0031299022e001808a818f000c32e40c580061162061c0031e7902fe001928e8173000c58b40b380062bfa058c003150d02860018ab0813b000c59d409780062c8a047c003161502260018ac8810f000c599407980062a8a031c00315e1013e0018a6e806b000c5954033800601e4019402784824ca200ac5552486281c2ae91250bd217dc0438015095a391429685710926107c09c8406802b281c92191ed002a050c0a0804f128e081a00ac0030aaa005404480870682132414c84b9083a1edc36f870d054a250c92191ed22e6009c0788a070ae2107c6d891e302aa1ac40018063169200d2031c0050e9a34946118c8303ce2e2a00ac0870aaa44942ae86df12ce00540314089a48601b6001806c810f021c2719243010b1ca4042401b8036089a043c4e30091021603f92e1001d01fe0018b3680c708542b8403b8006012459a803b1642018c5778b4102f9018e001806315fa00ec590833103762cec30c821100922cd438183cd1fe2014c0588b3080c700ec590800300922cd40be855b21f2336a01dc003167618640248b350e0600ec57e817d0e1a155c91f8063010900ee01d8053800605f201dc003042206ec1988b3b0c321c0c1e88ff1166209fc88283410006012459a9243162a192403f81bb1676186410883110e06460c55786d3010e2bf432283d100763fc42868b3115de16a40298b290ed62a82043c00300922cd43249183155e2cec30c870308f248fc042caef15862cc201dc4510c8a14fc01d86630ce2075203fc049166a0cd4198832d167a2abc4418ac68083000c020806d809201fa020d2430c9205fc036800500821d2c5638b1516122bbc18286a10a1e185c38e8485113e2abc05b8afd14622a12036c06d00820012036c0031616490c58b864902fe2bc459d84af159202dc370870915fe2a1c73c91cb0c8a07040368b230f5628449db40418006220c324817f2486010459d8b0b162e2bc455882c3010a2bfc043853d0aa201b45918a1126864eda043c00309aa1a6c8928891166502160018883156219240bf8af11c1648fc30e8b988083220c3a58b09155e021457e84410aae48fc4708e85166229b4194804115090216324817f15de185c9218b15089a1a844418aaf0e060f34042912516622a142c789e114da2a8418a8006810b490c58a8883155e1b4c350864902fe2bbc29e85511642454c12983b905fe2a84536800d11c101f624b806780064ba202fc12300a1005e35c801680b32d4c44c40578aea1b4c02ac6a70ce500e61958aac806f02246ac40178b2a05bc05c4003800629fc15f88290a6640dc00b803707f24ebc9218b9105fe0ca401c8b0500aa015c5348b93172e2d542ba844d0d8a29145a2405780aa00e42998003006e2e441949037105229fc02b8c01270a334202bc055000629fc01c903710522c6c0f38a9880ab000c53f803707f200e4582861f215e490c00b903710520afc6498c6d191e2fe45b28057191500e601b80030c3e42bc92183f9002e40dc4148729007201540078abb15822af45468ac700af135430a815b058a))) (q (q (ReplayFast.packedGroup 6 0x99c16f8b290c220074577843d004614fc33b8b090a52027a00dc27500a6001400480010e9619245038b150082006c13a800500a600243a5864902fe2bbc0208a07162a000444d86610c3a2ca400e8b210aa2396a00ec69f0aea1c0c1478451200a008c4528be7016e1afc0038aaf110e08d4563401b888215bc2b3856d1cf211a48f4813b02d9006600480190186001200cc0050032002403f80490036154404b86d517ce008c05882810d5a00d42ba8609001a01e404480cf0462016200cc00900fe012400980b90036154404b86d517ce008c1e887070c0e02c449581b700321954006808903821af404385b500e10066004807f00921b545f380230036154404b83d1002602e429e80b1026e021c2d580350aea182401281c1001a022200ac6d310e5002613a8029012e490c05c809d003a02240038be71cf2007c011853d0012023c02084d5013e018c0458f7d003200d42d480868013003c194809d003a022444180a1000a0b0c01492430172001c73c801f004e002403c8be70d8a025c22887070aca0b7c00a80350bda15d402a84930bfe013c09390f2804f02042b282b4802b00740448883014200140039243017202743628029012e1144383800f0652192400a85a70b5201e40bc80c100690076170801d004d00a65a0916d00be009e024807f001e10fc1a080970dc201cc73c40238166008c57d80050e9609d457e4023811a02ca010d05700fe000482b8013162644945978b9f15f62a0c8ae8329112a219c006904313522b148b98881153d006e82b8013212618c42f49125173e02e406180b3010e01fc3038e210036025c051808f004200d4304889510ce429442b887f053e2fd432c837100c610c42924021a24a1b545cf86ad0b7a47ac49580d5028e00fa00dd05700fe181c5cf80b3002602e489280870a7e0f44367889514ea0f2a008c74b14da09d43a68a6a8007001c5f3400180060004188874b14d9000e01080650002008c17f8029047e441c2fd801b0226009c008812f0e9649bc19e80030f16055c3bd402980420004013808124d9009e000830f01590006010800104ea0032000c021061e0bfc3a0800104ea0252008c52d023d000611c8001228e00dc3bd8011039601c42de934f02e1000686381270001008e01082ff04110086010830500461d2c3a08275193d008e0108305006500861828023156e0084007874d0e1a034414082ff06821b8411b802905a245cc8639171017a459c871802709a600b406e815719063254138859900d500a6182874b158d008e010874d01a20bfc31780a702d2071400e92e104e214c438682810daa424c048814b0ace03a416b402186220c143a68b672486003c38680d105020bfc3a58b690daa16dc2168997068100763248531013e05fa00bcaad00fe2c1c5898039265d003e00b800f0dc2180403f800f23b615443708601002e008c58f800f0dc2441402180470c02476c2b08551260617a400b8767003a049401080290862024c01d4029822618c40258afa8043010c00791db0aa21b848828047024a1d9c00e802b074e00a40268601260600f400b80211589012e5978083162500862b085e90ace461c0108093056613648a78a63046e0edc3f08c1a808700743b39105002e003c98191db0dc218042a88561009a463c01e86310e1a010c58f8a83040605e45978b1315f6401c19040438a7a1c5c58f8ac50e062a0c5978afb162607042bb83d100961dbc54f8043085d00ee01d8b1e809b0074710403b8a1a2bb2007c04d220a005c01d915d0ac201fc01e872900ae00e4541805d0e363f1c1ac800e80bb2ab40078b2f0f462b1202bc03b00190136036803b803a1d9c88286cd0c0200ec394800f009a015a01ec01700461ca4007805d007a1b8430091ec80bb2a0c05886cd0e962a1201ec729001e083c00b91050ece007402e804d0d9a00f4556404d80ba1d2c5988b15158e013457e405d8112028405c80870fa602ca02bc729016201bc542404d8e961f4c557404b86121a8c1188268807b2b1456d8a83165e0c141a94023800e18040064021825204ac4a34017809249142fb865322ba15842b3925323da005c89191050e52003c010874d00fa031c0c980c31f3d0086394800f01761d340394017803a1d9c88280210166025c05c8087009e02c438383d115d500563269183000e2f9c02f870d00790036006800717ce017c3868729002600543269125230614f40078023163e2ab400b803d862e0c9c1b5809b1cc200f432f80ef0fbd005e58986d308a22bec3818a9f061e1a8c129828f160e2bb4032801714d6015c5934015802a008e00680218e521d340074015802600340038be700be2c4c5978b1f15f600540038be715f6017c58f8013162614fc541800d00ca0c6c576924b20b628e4556401587a215dc541864514d61f544338894801b0034009c0150ecd003600380b100fe1ca40078be70166017c04b83d1017214fc006833f0142004c04380210046012493c917a804702e4006833f0142001c0588be70166017c04b83d10e52003c29f8013010e008403c822f0da61144383808f009216ac01a857500ae25a4027806501150086326800717ce017c3868281062e0c9c137836b0fbe026c0668e610319004e32282a3015e21b4219876100c62b8c032804e801b1ca4007800717ce) (ReplayFast.packedGroup 4 0x60098b13001a2b14007832900fe001400080110cde0c8442180171505006e54f90831505005e0058b07002201fc43c87bf164e185c00e8aec802301b40658b1f0daa002c5838551124a48da005c0cb0016004c589400b88ce002c00f80cb00362c7c0068ac5001e0ca403f80010d42127400b80b700462a0c2ef8321051e21e41dc884715da2c9c0089101039245dc54f401b801a2b14007832900fe0004350851d04e2014427d8551040200c40898023224a2c4c1768b2f074e113400886cf072a225c80582310035007e233800b00fe007c00680e0803f01fc2858b1f0a1e2bb49048b1308ce002c3818ac500da007c54f874104622ce40079301229a0ca4089864d05d62d44597401f80da01fc2858b1f0a1e2bb4904870f08ce002c14080cb001e09c436a914d2796154421683410c9a008416884e9031201842e4401d804a007429b859502ca0294280401d804a0074862859503620e1c29484230926139c00f83a2804b04e4022401f841a02aa00ec5370b2a06c41c3801d00b6124a00ec59502ce1ae4076807b005d006e18f8a9e8013032c003c00504ea014c004874b00362c848e58007087d006e002827500a600243a58649140e2c54000801b0c421874577801d1651006e00d800504ea014c004874b0c92281c58a8001001e)) (q (ReplayFast.packedGroup 2 0x8c0658013000602dc91f88bd16262b145568b2f166a114411a8697016a2a0a000c0cb00da01fc0058b07002213b4000803b003a2c9c34f857500262c4c228800d158a001438184e7001e1f9400a8aad22e6006a00ac2350029003e0058b07002213b403f80010076007459386110aea003456287bf1505) (ReplayFast.packedGroup 0 0xa000c3a68000800700640044001800e0004008807f0e06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29319 : (runProg 6 (evenMask 217) (s29319,get4 s29319 0) p29319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h64 h78 h80 h87 h112 h116
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u80 (R u78 Z788 78) 80) 112)
  have u76 := (R u112 (R u80 (R u78 Z797 78) 80) 112)
  have u72 := (R u112 (R u80 (R u78 Z799 78) 80) 112)
  have u96 := (R u112 (R u80 (R u78 Z800 78) 80) 112)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29319 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7724,(R u1 Z4 1)⟩,⟨Z1128,Z4558,Z1128,Z1128⟩,⟨Z1972,(R Z5344 u96 96),Z1972,Z1972⟩,⟨(R u117 Z2750 117),Z6354,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3830,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1344,(R (R (R Z4931 u15 15) u79 79) u87 87),Z1344,Z1344⟩,⟨Z2164,Z5539,Z2164,Z2164⟩,⟨(R u121 Z2936 121),Z6549,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4148,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1501,(R (R Z5011 u15 15) u79 79),Z1501,Z1501⟩,⟨Z2345,Z5686,Z2345,Z2345⟩,⟨Z3105,Z6974,Z3105,Z3105⟩⟩,⟨⟨Z935,Z4366,Z935,Z935⟩,⟨Z1744,Z5135,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5998,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3386,Z7502,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,Z7812,(R u65 Z25 65)⟩,⟨Z1221,Z4632,Z1221,Z1221⟩,⟨Z2010,Z5376,Z2010,Z2010⟩,⟨(R u117 Z2782 117),Z6416,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3874,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1377,(R (R Z4949 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2193,Z5586,Z2193,Z2193⟩,⟨(R u57 Z2952 57),Z6630,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4202 u87 87) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1544,(R (R Z5033 u15 15) u79 79),Z1544,Z1544⟩,⟨(R u78 Z2381 78),Z5753,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R Z3206 u128 128),Z7031,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4422 u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,Z5189,Z1814,Z1814⟩,⟨(R u116 Z2647 116),Z6064,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3489,Z7574,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1276 121),Z4708,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2064 112),Z5410,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u53 Z2820 53),Z6463,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,(R (R Z4052 u15 15) u79 79),Z387,Z387⟩,⟨Z1398,(R (R Z4973 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2230,(R Z5614 u96 96),Z2230,Z2230⟩,⟨(R u57 Z3000 57),Z6726,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4248 u87 87),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5057 u87 87),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2413,Z5816,Z2413,Z2413⟩,⟨(R u64 Z3268 64),Z7129,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4458 u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R Z5241 u87 87) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2709 116),Z6130,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3543,Z7647,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3782,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1316,(R (R (R Z4908 u15 15) u79 79) u96 96),Z1316,Z1316⟩,⟨(R u121 Z2126 121),Z5485,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2909 u128 128),Z6508,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4106 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1447,(R (R (R Z4990 u15 15) u79 79) u96 96),Z1447,Z1447⟩,⟨Z2271,(R Z5642 u96 96),Z2271,Z2271⟩,⟨(R u121 Z3038 121),Z6860,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z888,Z4308,Z888,Z888⟩,⟨Z1680,Z5105,Z1680,Z1680⟩,⟨(R u112 (R u80 Z2484 80) 112),Z5867,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3339,Z7250,Z3339,Z3339⟩⟩,⟨⟨Z1100,Z4498,Z1100,Z1100⟩,⟨(R u117 Z1917 117),(R Z5289 u87 87),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),Z6198,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3591,Z7688,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,Z7749,(R u1 Z11 1)⟩,⟨Z1141,Z4576,Z1141,Z1141⟩,⟨Z1976,(R Z5350 u96 96),Z1976,Z1976⟩,⟨(R u53 Z2754 53),Z6370,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3839,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1355,(R (R (R Z4936 u15 15) u79 79) u87 87),Z1355,Z1355⟩,⟨Z2176,Z5550,Z2176,Z2176⟩,⟨(R u121 Z2940 121),Z6554,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4170,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1507,(R (R Z5018 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2353,Z5697,Z2353,Z2353⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6978,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z945,Z4374,Z945,Z945⟩,⟨Z1760,Z5148,Z1760,Z1760⟩,⟨(R Z2582 u52 52),Z6010,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3417,Z7514,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,Z7833,(R u65 Z29 65)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z4648,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2025,Z5381,Z2025,Z2025⟩,⟨(R u117 Z2786 117),Z6428,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z277 u72 72),Z3878,(R Z277 u72 72),(R Z277 u72 72)⟩,⟨Z1384,(R (R (R Z4953 u15 15) u79 79) u96 96),Z1384,Z1384⟩,⟨Z2198,(R Z5593 u96 96),Z2198,Z2198⟩,⟨(R u57 Z2956 57),Z6638,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z4212 u87 87),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1553,(R (R Z5044 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u112 Z2385 112),Z5777,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3211,Z7096,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4430 u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,(R Z5200 u87 87),Z1818,Z1818⟩,⟨(R u116 Z2693 116),Z6076,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3496,Z7598,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3742,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1288,Z4720,Z1288,Z1288⟩,⟨(R Z2079 u72 72),Z5416,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u117 Z2834 117),Z6474,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4064 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1415,(R (R Z4977 u15 15) u79 79),Z1415,Z1415⟩,⟨Z2237,(R Z5621 u96 96),Z2237,Z2237⟩,⟨(R u57 Z3010 57),Z6794,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4263 u96 96),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5071 u87 87),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2425 u15 15) u48 48),Z5833,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨(R u64 Z3275 64),Z7141,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u117 Z1059 117),(R Z4466 u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z5248 u87 87),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2715 116),Z6142,(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3568,Z7660,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1328,(R (R Z4915 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2140,Z5507,Z2140,Z2140⟩,⟨(R u57 Z2920 57),Z6522,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4114 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1469,(R (R Z4994 u15 15) u79 79),Z1469,Z1469⟩,⟨(R u112 Z2285 112),(R Z5648 u96 96),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3052,Z6878,Z3052,Z3052⟩⟩,⟨⟨Z901,(R Z4320 u96 96),Z901,Z901⟩,⟨(R u65 Z1698 65),Z5112,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2491 112),Z5914,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3353,Z7266,Z3353,Z3353⟩⟩,⟨⟨Z1108,Z4510,Z1108,Z1108⟩,⟨Z1933,(R Z5309 u87 87),Z1933,Z1933⟩,⟨(R u117 Z2737 117),Z6210,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3613,Z7698,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3671,Z7760,(R u1 Z16 1)⟩,⟨Z1184,Z4586,Z1184,Z1184⟩,⟨Z1985,Z5357,Z1985,Z1985⟩,⟨(R u53 Z2758 53),Z6386,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3858,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1368,(R (R Z4940 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2183,Z5562,Z2183,Z2183⟩,⟨(R u121 Z2944 121),Z6578,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4182,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1515,(R (R Z5023 u15 15) u79 79),Z1515,Z1515⟩,⟨(R (R Z2370 u14 14) u48 48),Z5707,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6986,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z967,Z4406,Z967,Z967⟩,⟨Z1764,Z5156,Z1764,Z1764⟩,⟨(R u116 Z2602 116),Z6034,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3424,Z7527,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),Z4682,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,Z5393,Z2030,Z2030⟩,⟨Z2806,Z6440,Z2806,Z2806⟩⟩,⟨⟨(R (R Z329 u72 72) u79 79),Z3883,(R (R Z329 u72 72) u79 79),(R (R Z329 u72 72) u79 79)⟩,⟨Z1389,(R (R Z4964 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2215,(R Z5597 u96 96),Z2215,Z2215⟩,⟨(R u121 Z2976 121),Z6658,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4230 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1558,(R (R Z5048 u15 15) u79 79),Z1558,Z1558⟩,⟨(R u112 (R u78 Z2389 78) 112),Z5787,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3256,Z7108,Z3256,Z3256⟩⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R Z4440 u96 96),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u4 Z1831 4),(R Z5208 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2698 116),Z6088,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3506,Z7633,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3754,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1299,Z4727,Z1299,Z1299⟩,⟨(R u57 Z2095 57),(R Z5433 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2846 117),Z6482,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4076 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1424,(R (R (R Z4981 u15 15) u79 79) u96 96),Z1424,Z1424⟩,⟨Z2241,(R Z5626 u96 96),Z2241,Z2241⟩,⟨(R u57 Z3014 57),Z6822,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4274,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1613 64),Z5076,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u112 Z2430 112),Z5837,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u64 (R Z3285 u48 48) 64),Z7182,(R u64 (R Z3285 u48 48) 64),(R u64 (R Z3285 u48 48) 64)⟩⟩,⟨⟨Z1076,Z4472,Z1076,Z1076⟩,⟨(R u53 Z1885 53),(R Z5257 u87 87),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z6158,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3577,Z7667,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3803,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1334,(R (R Z4920 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2151,(R Z5518 u96 96),Z2151,Z2151⟩,⟨(R u57 Z2927 57),Z6537,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4122 u87 87),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1473,(R (R Z5000 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2306,(R Z5652 u96 96),Z2306,Z2306⟩,⟨(R u116 Z3086 116),Z6896,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z913,Z4336,Z913,Z913⟩,⟨Z1712,(R Z5122 u96 96),Z1712,Z1712⟩,⟨(R (R u112 Z2501 112) u128 128),Z5962,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3372,Z7287,Z3372,Z3372⟩⟩,⟨⟨Z1116,Z4524,Z1116,Z1116⟩,⟨Z1939,Z5319,Z1939,Z1939⟩,⟨(R u117 Z2741 117),Z6222,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3619,Z7707,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,Z7799,(R u65 Z21 65)⟩,⟨Z1191,Z4614,Z1191,Z1191⟩,⟨Z2003,Z5365,Z2003,Z2003⟩,⟨(R u53 Z2762 53),Z6409,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3862,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1373,(R (R Z4944 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2187,Z5582,Z2187,Z2187⟩,⟨(R u57 Z2948 57),Z6606,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4190 u87 87),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1533,(R (R Z5028 u15 15) u79 79),Z1533,Z1533⟩,⟨(R u112 Z2376 112),Z5740,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u64 Z3173 64),Z7011,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u4 Z973 4),Z4416,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,Z5182,Z1789,Z1789⟩,⟨(R Z2635 u52 52),Z6054,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3441,Z7542,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3730,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1268 121),Z4694,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2055 u48 48),Z5404,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2810 53),Z6455,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3889,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1393,(R (R Z4968 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2223,(R Z5608 u96 96),Z2223,Z2223⟩,⟨(R u121 Z2980 121),Z6690,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4240 u87 87),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1566,(R (R Z5053 u15 15) u79 79),Z1566,Z1566⟩,⟨(R u78 Z2393 78),Z5795,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R Z3261 u128 128),Z7120,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1023,(R Z4452 u96 96),Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R Z5233 u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2704 116),Z6118,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3534,Z7640,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3775,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1310,Z4732,Z1310,Z1310⟩,⟨(R u121 Z2119 121),(R Z5442 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2882 u52 52),Z6496,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4092 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R Z4986 u15 15) u79 79) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2266,(R Z5631 u96 96),Z2266,Z2266⟩,⟨(R u121 Z3028 121),Z6833,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z879,Z4290,Z879,Z879⟩,⟨(R u64 Z1621 64),Z5086,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2439,Z5860,Z2439,Z2439⟩,⟨Z3321,Z7241,Z3321,Z3321⟩⟩,⟨⟨Z1090,Z4482,Z1090,Z1090⟩,⟨(R u117 Z1907 117),(R Z5276 u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z6188,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3585,Z7673,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3809,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1338,(R (R (R (R Z4924 u15 15) u79 79) u87 87) u96 96),Z1338,Z1338⟩,⟨Z2158,Z5528,Z2158,Z2158⟩,⟨(R u121 Z2932 121),Z6544,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z517,Z4134,Z517,Z517⟩,⟨Z1497,(R (R Z5004 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2321,Z5669,Z2321,Z2321⟩,⟨(R u116 Z3093 116),Z6962,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z917,Z4354,Z917,Z917⟩,⟨Z1735,(R Z5126 u96 96),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5982,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3380,Z7392,Z3380,Z3380⟩⟩,⟨⟨Z1124,Z4546,Z1124,Z1124⟩,⟨Z1961,Z5332,Z1961,Z1961⟩,⟨(R u117 Z2745 117),Z6262,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3632,Z7715,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7727,(R u1 Z5 1)⟩,⟨Z1134,Z4560,Z1134,Z1134⟩,⟨Z1973,(R Z5347 u96 96),Z1973,Z1973⟩,⟨(R u117 Z2751 117),Z6358,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3833,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1346,(R (R (R Z4933 u15 15) u79 79) u87 87),Z1346,Z1346⟩,⟨Z2166,Z5547,Z2166,Z2166⟩,⟨(R u121 Z2937 121),Z6550,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4150,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1502,(R (R Z5012 u15 15) u79 79),Z1502,Z1502⟩,⟨Z2346,Z5694,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6975,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z938,Z4368,Z938,Z938⟩,⟨Z1749,Z5136,Z1749,Z1749⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6000,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,Z7504,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,Z7819,(R u65 Z26 65)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z4642,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2012,Z5378,Z2012,Z2012⟩,⟨(R u117 Z2783 117),Z6418,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3875,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1378,(R (R Z4950 u15 15) u79 79),Z1378,Z1378⟩,⟨Z2194,(R Z5588 u96 96),Z2194,Z2194⟩,⟨(R u57 Z2953 57),Z6632,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4204 u87 87) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1545 78),(R (R Z5034 u15 15) u79 79),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2382,Z5759,Z2382,Z2382⟩,⟨(R Z3207 u128 128),Z7062,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4424 u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,Z5191,Z1815,Z1815⟩,⟨(R u116 Z2648 116),Z6066,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3491,Z7579,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1277 121),Z4716,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2067 112),Z5411,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u53 Z2821 53),Z6466,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4054 u15 15) u79 79) u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1401,(R (R Z4974 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2234,(R Z5615 u96 96),Z2234,Z2234⟩,⟨(R u57 Z3001 57),Z6740,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u80 (R u78 Z694 78) 80),(R Z4250 u87 87),(R u80 (R u78 Z694 78) 80),(R u80 (R u78 Z694 78) 80)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5060 u87 87) u96 96),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2415,Z5824,Z2415,Z2415⟩,⟨(R u64 Z3269 64),Z7131,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u53 Z1041 53),(R Z4460 u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R Z5243 u87 87) u96 96),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2710 116),Z6134,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3546,Z7648,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3783,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1317,(R (R Z4909 u15 15) u79 79),Z1317,Z1317⟩,⟨(R u121 Z2128 121),Z5504,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2916 57),Z6512,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4108 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1455,(R (R Z4991 u15 15) u79 79),Z1455,Z1455⟩,⟨(R u112 Z2274 112),(R Z5643 u96 96),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 Z3039 121),Z6865,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z895,Z4310,Z895,Z895⟩,⟨(R u65 Z1689 65),Z5106,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2485 112),Z5868,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3341,Z7252,Z3341,Z3341⟩⟩,⟨⟨Z1101,Z4502,Z1101,Z1101⟩,⟨Z1919,(R Z5299 u87 87),Z1919,Z1919⟩,⟨(R u53 Z2732 53),Z6202,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3593,Z7691,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7750,(R u1 Z12 1)⟩,⟨Z1146,Z4580,Z1146,Z1146⟩,⟨Z1977,(R Z5351 u96 96),Z1977,Z1977⟩,⟨(R u53 Z2755 53),Z6372,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3840,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1358,(R (R Z4937 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2177,Z5551,Z2177,Z2177⟩,⟨(R u121 Z2941 121),Z6557,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4174,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,(R (R Z5019 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2354,Z5703,Z2354,Z2354⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6979,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z958,Z4380,Z958,Z958⟩,⟨Z1761,Z5153,Z1761,Z1761⟩,⟨Z2585,Z6014,Z2585,Z2585⟩,⟨Z3418,Z7516,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,Z7837,(R u65 Z30 65)⟩,⟨(R (R Z1234 u72 72) u96 96),Z4676,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2026,Z5382,Z2026,Z2026⟩,⟨(R u117 Z2787 117),Z6430,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3879,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1386,(R (R Z4958 u15 15) u79 79),Z1386,Z1386⟩,⟨Z2207,(R Z5594 u96 96),Z2207,Z2207⟩,⟨(R u121 Z2973 121),Z6642,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z4214 u87 87),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1554,(R (R Z5045 u15 15) u79 79),Z1554,Z1554⟩,⟨(R u112 Z2386 112),Z5778,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u64 Z3221 64),Z7098,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R Z4432 u96 96),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u4 Z1822 4),(R Z5202 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2694 116),Z6078,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3745,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1293,Z4722,Z1293,Z1293⟩,⟨Z2083,Z5417,Z2083,Z2083⟩,⟨(R u117 Z2835 117),Z6477,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4068 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1418,(R (R Z4978 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2238,(R Z5622 u96 96),Z2238,Z2238⟩,⟨(R u57 Z3011 57),Z6798,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4264 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5072 u87 87),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R (R Z2426 u15 15) u48 48),Z5834,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R u64 Z3277 64),Z7146,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u117 Z1067 117),(R Z4467 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5249 u87 87),Z1871,Z1871⟩,⟨(R u116 Z2716 116),Z6146,(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3570,Z7661,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1329,(R (R Z4917 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2145,Z5508,Z2145,Z2145⟩,⟨(R u57 Z2922 57),Z6524,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4116 u15 15) u79 79),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1470,(R (R Z4996 u15 15) u79 79),Z1470,Z1470⟩,⟨(R Z2292 u76 76),(R Z5649 u96 96),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3062,Z6884,Z3062,Z3062⟩⟩,⟨⟨Z903,Z4322,Z903,Z903⟩,⟨(R u65 Z1700 65),Z5113,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 (R u80 Z2493 80) 112),Z5927,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3355,Z7274,Z3355,Z3355⟩⟩,⟨⟨Z1113,Z4512,Z1113,Z1113⟩,⟨Z1935,(R Z5311 u87 87),Z1935,Z1935⟩,⟨(R u117 Z2738 117),Z6212,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3614,Z7699,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,Z7778,(R u1 Z17 1)⟩,⟨Z1186,Z4588,Z1186,Z1186⟩,⟨Z1986,Z5359,Z1986,Z1986⟩,⟨(R u53 Z2759 53),Z6390,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3859,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1369,(R (R Z4941 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2184,Z5563,Z2184,Z2184⟩,⟨(R u121 Z2945 121),Z6582,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z599,Z4186,Z599,Z599⟩,⟨Z1518,(R (R Z5025 u15 15) u79 79),Z1518,Z1518⟩,⟨(R (R Z2371 u14 14) u48 48),Z5714,(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨Z3158,Z6989,Z3158,Z3158⟩⟩,⟨⟨(R Z968 u87 87),Z4408,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1765,Z5157,Z1765,Z1765⟩,⟨Z2611,Z6036,Z2611,Z2611⟩,⟨Z3425,Z7535,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1244 57),Z4686,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2033,Z5394,Z2033,Z2033⟩,⟨(R u53 Z2807 53),Z6450,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R (R Z332 u72 72) u79 79) u87 87),Z3884,(R (R (R Z332 u72 72) u79 79) u87 87),(R (R (R Z332 u72 72) u79 79) u87 87)⟩,⟨Z1390,(R (R Z4965 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2219,(R Z5600 u96 96),Z2219,Z2219⟩,⟨(R u121 Z2977 121),Z6662,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4232 u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1560,(R (R Z5049 u15 15) u79 79),Z1560,Z1560⟩,⟨(R u112 (R u78 Z2390 78) 112),Z5788,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨(R Z3258 u128 128),Z7111,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4446 u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R (R Z5209 u87 87) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2699 116),Z6090,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3527,Z7635,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1300,Z4728,Z1300,Z1300⟩,⟨(R u121 Z2112 121),(R Z5435 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2859,Z6484,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4080 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1429,(R (R (R Z4982 u15 15) u79 79) u96 96),Z1429,Z1429⟩,⟨Z2242,(R Z5628 u96 96),Z2242,Z2242⟩,⟨(R u57 Z3015 57),Z6823,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4276,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1615 64),Z5078,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u112 Z2432 112),Z5853,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u64 (R Z3289 u48 48) 64),Z7221,(R u64 (R Z3289 u48 48) 64),(R u64 (R Z3289 u48 48) 64)⟩⟩,⟨⟨Z1082,Z4474,Z1082,Z1082⟩,⟨(R u117 Z1900 117),(R Z5258 u87 87),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2723 53),Z6182,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3579,Z7668,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3805,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1335,(R (R (R Z4921 u15 15) u79 79) u87 87),Z1335,Z1335⟩,⟨Z2152,(R Z5519 u96 96),Z2152,Z2152⟩,⟨(R u57 Z2929 57),Z6538,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z493,(R Z4124 u87 87),Z493,Z493⟩,⟨Z1475,(R (R Z5001 u15 15) u79 79),Z1475,Z1475⟩,⟨Z2316,Z5660,Z2316,Z2316⟩,⟨(R u116 Z3087 116),Z6897,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z914,Z4340,Z914,Z914⟩,⟨Z1724,(R Z5123 u96 96),Z1724,Z1724⟩,⟨Z2507,Z5966,Z2507,Z2507⟩,⟨Z3373,Z7332,Z3373,Z3373⟩⟩,⟨⟨Z1119,Z4532,Z1119,Z1119⟩,⟨Z1942,Z5325,Z1942,Z1942⟩,⟨(R u117 Z2742 117),Z6224,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3620,Z7708,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7803,(R u65 Z22 65)⟩,⟨Z1195,Z4616,Z1195,Z1195⟩,⟨Z2005,Z5369,Z2005,Z2005⟩,⟨(R u53 Z2763 53),Z6410,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3866,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1374,(R (R Z4946 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2188,Z5583,Z2188,Z2188⟩,⟨(R u57 Z2949 57),Z6610,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4196 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1534 78),(R (R Z5030 u15 15) u79 79),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 Z2377 112),Z5742,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u64 Z3174 64),Z7012,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u4 Z976 4),Z4418,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,Z5183,Z1790,Z1790⟩,⟨Z2639,Z6060,Z2639,Z2639⟩,⟨Z3445,Z7561,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1270 121),Z4702,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2056 u48 48),Z5405,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2817 53),Z6456,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3890,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,(R (R Z4969 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2224,(R Z5609 u96 96),Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z6713,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4242 u87 87),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1568,(R (R Z5054 u15 15) u79 79),Z1568,Z1568⟩,⟨(R u78 Z2394 78),Z5812,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3263,Z7122,Z3263,Z3263⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4454 u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R Z5234 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2705 116),Z6122,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3538,Z7644,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3776,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1311,(R (R (R Z4904 u15 15) u79 79) u87 87),Z1311,Z1311⟩,⟨(R u121 Z2121 121),Z5470,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z2892 116),Z6497,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z436,(R (R Z4098 u15 15) u79 79),Z436,Z436⟩,⟨(R Z1444 u76 76),(R (R (R Z4987 u15 15) u79 79) u96 96),(R Z1444 u76 76),(R Z1444 u76 76)⟩,⟨(R Z2267 u48 48),(R Z5638 u96 96),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3029 121),Z6835,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z882,Z4298,Z882,Z882⟩,⟨(R u64 Z1624 64),Z5087,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2441,Z5861,Z2441,Z2441⟩,⟨Z3323,Z7242,Z3323,Z3323⟩⟩,⟨⟨Z1093,Z4490,Z1093,Z1093⟩,⟨(R u117 Z1909 117),(R Z5277 u87 87),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2727 53),Z6193,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3586,Z7674,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),Z3823,(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,⟨Z1339,(R (R (R Z4925 u15 15) u79 79) u87 87),Z1339,Z1339⟩,⟨Z2159,Z5529,Z2159,Z2159⟩,⟨(R u121 Z2933 121),Z6545,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4138 u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1498,(R (R Z5008 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2334,Z5670,Z2334,Z2334⟩,⟨Z3094,Z6967,Z3094,Z3094⟩⟩,⟨⟨Z922,Z4360,Z922,Z922⟩,⟨Z1736,Z5128,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5989,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,Z7491,Z3382,Z3382⟩⟩,⟨⟨Z1125,Z4548,Z1125,Z1125⟩,⟨Z1963,Z5338,Z1963,Z1963⟩,⟨(R u117 Z2747 117),Z6270,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3633,Z7719,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,Z7743,(R u1 Z8 1)⟩,⟨Z1135,Z4566,Z1135,Z1135⟩,⟨Z1974,(R Z5348 u96 96),Z1974,Z1974⟩,⟨(R u117 Z2752 117),Z6361,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3835,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1347,(R (R (R Z4934 u15 15) u79 79) u87 87),Z1347,Z1347⟩,⟨Z2171,Z5548,Z2171,Z2171⟩,⟨(R u121 Z2938 121),Z6552,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4158,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1504,(R (R Z5013 u15 15) u79 79),Z1504,Z1504⟩,⟨Z2347,Z5695,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6976,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z941,(R Z4370 u96 96),Z941,Z941⟩,⟨Z1750,Z5137,Z1750,Z1750⟩,⟨Z2560,Z6002,Z2560,Z2560⟩,⟨Z3413,Z7508,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,Z7823,(R u65 Z27 65)⟩,⟨(R (R Z1231 u72 72) u87 87),Z4644,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2021,Z5379,Z2021,Z2021⟩,⟨(R u117 Z2784 117),Z6422,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z264,Z3876,Z264,Z264⟩,⟨Z1379,(R (R Z4951 u15 15) u79 79),Z1379,Z1379⟩,⟨Z2195,(R Z5589 u96 96),Z2195,Z2195⟩,⟨(R u57 Z2954 57),Z6634,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4206 u87 87),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u78 Z1546 78),(R (R Z5035 u15 15) u79 79),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u78 Z2383 78),Z5775,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3208 u128 128),Z7083,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4426 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z5192,Z1816,Z1816⟩,⟨(R u116 Z2649 116),Z6070,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3493,Z7580,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1279 121),Z4718,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2070 112),Z5414,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u53 Z2822 53),Z6468,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4056 u15 15) u79 79) u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1407,(R (R Z4975 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2235,(R Z5616 u96 96),Z2235,Z2235⟩,⟨(R u57 Z3002 57),Z6742,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4252 u87 87),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5065 u87 87),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2418,Z5827,Z2418,Z2418⟩,⟨(R u64 Z3271 64),Z7132,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4462 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),(R (R Z5245 u87 87) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2713 116),Z6138,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3563,Z7649,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1325,(R (R Z4912 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2131,Z5505,Z2131,Z2131⟩,⟨(R u57 Z2917 57),Z6517,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z464,(R (R Z4110 u15 15) u79 79),Z464,Z464⟩,⟨Z1461,(R (R Z4992 u15 15) u79 79),Z1461,Z1461⟩,⟨(R u112 Z2279 112),(R Z5645 u96 96),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u121 Z3040 121),Z6869,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z897,Z4312,Z897,Z897⟩,⟨(R u65 Z1692 65),Z5107,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z5871,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3351,Z7254,Z3351,Z3351⟩⟩,⟨⟨Z1103,Z4506,Z1103,Z1103⟩,⟨Z1924,(R Z5302 u87 87),Z1924,Z1924⟩,⟨(R u53 Z2735 53),Z6206,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3594,Z7693,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,Z7751,(R u1 Z14 1)⟩,⟨Z1151,Z4582,Z1151,Z1151⟩,⟨Z1982,Z5352,Z1982,Z1982⟩,⟨(R u53 Z2756 53),Z6378,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3841,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1363,(R (R Z4938 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2178,Z5558,Z2178,Z2178⟩,⟨(R u121 Z2942 121),Z6558,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4176,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1511,(R (R Z5020 u15 15) u79 79),Z1511,Z1511⟩,⟨Z2356,Z5704,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6983,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z964 u87 87),Z4382,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1762,Z5154,Z1762,Z1762⟩,⟨(R u116 Z2600 116),Z6018,(R u116 Z2600 116),(R u116 Z2600 116)⟩,⟨Z3420,Z7518,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7843,(R u65 Z31 65)⟩,⟨Z1235,Z4678,Z1235,Z1235⟩,⟨Z2027,Z5388,Z2027,Z2027⟩,⟨(R u117 Z2788 117),Z6436,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3881,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1387,(R (R Z4962 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2210,(R Z5595 u96 96),Z2210,Z2210⟩,⟨(R u121 Z2974 121),Z6654,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z4220 u87 87),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1555,(R (R Z5046 u15 15) u79 79),Z1555,Z1555⟩,⟨(R u112 (R u78 Z2387 78) 112),Z5782,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨Z3237,Z7101,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4436 u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),(R Z5204 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2696 116),Z6082,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3500,Z7601,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3749,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1294,Z4724,Z1294,Z1294⟩,⟨(R u57 Z2086 57),(R Z5418 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),Z6478,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4070 u15 15) u79 79) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1419,(R (R (R Z4979 u15 15) u79 79) u96 96),Z1419,Z1419⟩,⟨Z2239,(R Z5623 u96 96),Z2239,Z2239⟩,⟨(R u57 Z3012 57),Z6819,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4266,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1610 64),Z5074,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u112 Z2428 112),Z5835,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u64 Z3279 64),Z7159,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u117 Z1069 117),(R Z4468 u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z5250 u87 87),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2717 116),Z6150,(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3574,Z7662,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1330,(R (R Z4918 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2147,(R Z5513 u96 96),Z2147,Z2147⟩,⟨(R u57 Z2925 57),Z6533,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z476,(R (R Z4118 u15 15) u79 79),Z476,Z476⟩,⟨Z1471,(R (R Z4998 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2295,(R Z5650 u96 96),Z2295,Z2295⟩,⟨(R u64 Z3071 64),Z6894,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z908,Z4328,Z908,Z908⟩,⟨(R u65 Z1703 65),Z5114,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 (R u80 Z2495 80) 112),Z5954,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3357,Z7278,Z3357,Z3357⟩⟩,⟨⟨Z1114,Z4516,Z1114,Z1114⟩,⟨Z1937,(R Z5312 u87 87),Z1937,Z1937⟩,⟨(R u117 Z2739 117),Z6214,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3615,Z7701,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7783,(R u1 Z18 1)⟩,⟨Z1187,Z4592,Z1187,Z1187⟩,⟨Z1995,Z5360,Z1995,Z1995⟩,⟨(R u53 Z2760 53),Z6402,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z225,Z3860,Z225,Z225⟩,⟨Z1370,(R (R Z4942 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2185,Z5573,Z2185,Z2185⟩,⟨Z2946,Z6586,Z2946,Z2946⟩⟩,⟨⟨Z618,Z4187,Z618,Z618⟩,⟨Z1531,(R (R Z5026 u15 15) u79 79),Z1531,Z1531⟩,⟨(R (R Z2374 u14 14) u48 48),Z5722,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨(R u64 Z3170 64),Z7005,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R Z969 u87 87),Z4410,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1782,Z5168,Z1782,Z1782⟩,⟨Z2613,Z6046,Z2613,Z2613⟩,⟨Z3427,Z7540,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1248 57),Z4690,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2046,Z5395,Z2046,Z2046⟩,⟨(R u53 Z2808 53),Z6453,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1391,(R (R (R Z4966 u15 15) u79 79) u96 96),Z1391,Z1391⟩,⟨Z2220,(R Z5604 u96 96),Z2220,Z2220⟩,⟨(R u121 Z2978 121),Z6674,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4236 u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1562,(R (R Z5051 u15 15) u79 79),Z1562,Z1562⟩,⟨Z2391,Z5791,Z2391,Z2391⟩,⟨(R Z3259 u128 128),Z7112,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),(R Z4448 u96 96),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u4 Z1836 4),(R Z5220 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2700 116),Z6092,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3530,Z7637,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3757,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1302,Z4730,Z1302,Z1302⟩,⟨(R u121 Z2115 121),(R Z5439 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z2873 64),Z6493,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4084 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1435,(R (R (R Z4983 u15 15) u79 79) u96 96),Z1435,Z1435⟩,⟨Z2245,(R Z5629 u96 96),Z2245,Z2245⟩,⟨(R u121 Z3026 121),Z6825,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4282,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1617,Z5080,Z1617,Z1617⟩,⟨(R u112 Z2433 112),Z5856,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3317,Z7228,Z3317,Z3317⟩⟩,⟨⟨Z1087,Z4476,Z1087,Z1087⟩,⟨(R u117 Z1903 117),(R Z5273 u87 87),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),Z6184,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3581,Z7669,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1336,(R (R (R Z4922 u15 15) u79 79) u87 87),Z1336,Z1336⟩,⟨Z2154,(R Z5520 u96 96),Z2154,Z2154⟩,⟨(R u121 Z2930 121),Z6541,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4126,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1495,(R (R Z5002 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2319,Z5663,Z2319,Z2319⟩,⟨Z3088,Z6909,Z3088,Z3088⟩⟩,⟨⟨Z915,Z4346,Z915,Z915⟩,⟨Z1729,(R Z5124 u96 96),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5974,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,Z7333,Z3375,Z3375⟩⟩,⟨⟨Z1121,Z4536,Z1121,Z1121⟩,⟨Z1945,(R Z5327 u96 96),Z1945,Z1945⟩,⟨(R u117 Z2743 117),Z6253,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3621,Z7712,Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,Z7804,(R u65 Z23 65)⟩,⟨Z1197,Z4620,Z1197,Z1197⟩,⟨Z2008,Z5371,Z2008,Z2008⟩,⟨(R u117 Z2780 117),Z6412,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3868,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1375,(R (R Z4947 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2189,Z5584,Z2189,Z2189⟩,⟨(R u57 Z2950 57),Z6614,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4198 u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1536 78),(R (R Z5031 u15 15) u79 79),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5751,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3183,Z7018,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z978 4),Z4419,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z5186,Z1808,Z1808⟩,⟨(R u116 Z2645 116),Z6061,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3446,Z7568,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1271 121),Z4704,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2058 112),Z5407,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2818 53),Z6458,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3892,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1395,(R (R Z4970 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2225,(R Z5611 u96 96),Z2225,Z2225⟩,⟨(R u121 Z2982 121),Z6714,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z4244 u87 87),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1571,(R (R Z5055 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2401,Z5814,Z2401,Z2401⟩,⟨(R u64 Z3265 64),Z7123,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u53 Z1030 53),(R Z4455 u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R Z5235 u87 87) u96 96),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2706 116),Z6126,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3539,Z7645,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3778,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1313,(R (R Z4905 u15 15) u79 79),Z1313,Z1313⟩,⟨(R u121 Z2123 121),Z5472,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z2898 116),Z6498,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z440,(R (R Z4100 u15 15) u79 79),Z440,Z440⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R (R Z4988 u15 15) u79 79) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2268 u48 48),(R Z5639 u96 96),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z3036 121),Z6856,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z885,Z4300,Z885,Z885⟩,⟨(R Z1627 u16 16),(R Z5102 u96 96),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2444,Z5862,Z2444,Z2444⟩,⟨Z3331,Z7243,Z3331,Z3331⟩⟩,⟨⟨Z1095,Z4492,Z1095,Z1095⟩,⟨(R u117 Z1911 117),(R Z5287 u87 87),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),Z6194,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3587,Z7675,Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z175,Z3826,Z175,Z175⟩,⟨Z1340,(R (R (R Z4926 u15 15) u79 79) u87 87),Z1340,Z1340⟩,⟨Z2161,Z5531,Z2161,Z2161⟩,⟨(R u121 Z2934 121),Z6546,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4140 u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1499,(R (R Z5009 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2342,Z5681,Z2342,Z2342⟩,⟨(R u116 Z3098 116),Z6971,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z926,Z4362,Z926,Z926⟩,⟨Z1737,Z5129,Z1737,Z1737⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5990,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,Z7492,Z3384,Z3384⟩⟩,⟨⟨Z1126,Z4552,Z1126,Z1126⟩,⟨Z1968,Z5339,Z1968,Z1968⟩,⟨(R u117 Z2748 117),Z6278,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3635,Z7720,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z7744,(R u1 Z9 1)⟩,⟨Z1137,Z4570,Z1137,Z1137⟩,⟨Z1975,(R Z5349 u96 96),Z1975,Z1975⟩,⟨Z2753,Z6362,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z202 65),Z3837,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1349,(R (R (R Z4935 u15 15) u79 79) u87 87),Z1349,Z1349⟩,⟨Z2173,Z5549,Z2173,Z2173⟩,⟨(R u121 Z2939 121),Z6553,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4166,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,(R (R Z5017 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2348,Z5696,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6977,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z943,(R Z4372 u96 96),Z943,Z943⟩,⟨Z1755,Z5145,Z1755,Z1755⟩,⟨(R Z2581 u52 52),Z6006,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3415,Z7512,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,Z7827,(R u65 Z28 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z4646,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2024,Z5380,Z2024,Z2024⟩,⟨(R u117 Z2785 117),Z6424,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3877,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1381,(R (R Z4952 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2196,(R Z5590 u96 96),Z2196,Z2196⟩,⟨(R u57 Z2955 57),Z6636,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4208 u87 87),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R Z1548 u96 96),(R (R Z5043 u15 15) u79 79),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u78 Z2384 78),Z5776,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3209,Z7089,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4428 u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,(R (R Z5195 u87 87) u96 96),Z1817,Z1817⟩,⟨Z2665,Z6074,Z2665,Z2665⟩,⟨Z3495,Z7582,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1280 121),Z4719,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2073 112),Z5415,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u117 Z2833 117),Z6470,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4058 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1409,(R (R Z4976 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2236,(R Z5617 u96 96),Z2236,Z2236⟩,⟨(R u57 Z3003 57),Z6773,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4262 u96 96),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5069 u87 87),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2423 u15 15) u48 48),Z5831,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨(R u64 Z3273 64),Z7133,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u117 Z1058 117),(R Z4464 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R Z5246 u87 87) u96 96),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2714 116),Z6140,(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3566,Z7656,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1326,(R (R Z4913 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2136,Z5506,Z2136,Z2136⟩,⟨(R u57 Z2919 57),Z6518,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4112 u15 15) u79 79),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1464,(R (R Z4993 u15 15) u79 79),Z1464,Z1464⟩,⟨(R u112 Z2280 112),(R Z5646 u96 96),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u121 Z3041 121),Z6871,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z899,(R Z4318 u96 96),Z899,Z899⟩,⟨(R u65 Z1694 65),Z5111,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z5872,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3352,Z7259,Z3352,Z3352⟩⟩,⟨⟨Z1104,Z4508,Z1104,Z1104⟩,⟨Z1929,(R Z5308 u87 87),Z1929,Z1929⟩,⟨(R u53 Z2736 53),Z6208,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3596,Z7694,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,Z7759,(R u1 Z15 1)⟩,⟨Z1182,Z4584,Z1182,Z1182⟩,⟨Z1984,Z5355,Z1984,Z1984⟩,⟨(R u53 Z2757 53),Z6382,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1364,(R (R (R Z4939 u15 15) u79 79) u96 96),Z1364,Z1364⟩,⟨Z2182,Z5560,Z2182,Z2182⟩,⟨(R u121 Z2943 121),Z6570,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4178,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1513,(R (R Z5021 u15 15) u79 79),Z1513,Z1513⟩,⟨Z2365,Z5706,Z2365,Z2365⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6985,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z966 u87 87),Z4390,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1763,Z5155,Z1763,Z1763⟩,⟨(R u116 Z2601 116),Z6030,(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3422,Z7525,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),Z4680,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2028,Z5389,Z2028,Z2028⟩,⟨(R u117 Z2789 117),Z6438,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R (R Z328 u72 72) u79 79) u87 87),Z3882,(R (R (R Z328 u72 72) u79 79) u87 87),(R (R (R Z328 u72 72) u79 79) u87 87)⟩,⟨Z1388,(R (R Z4963 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2212,(R Z5596 u96 96),Z2212,Z2212⟩,⟨(R u121 Z2975 121),Z6657,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4224 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1557,(R (R Z5047 u15 15) u79 79),Z1557,Z1557⟩,⟨(R u112 Z2388 112),Z5785,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3255,Z7107,Z3255,Z3255⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4438 u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R Z5207 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2697 116),Z6086,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3505,Z7627,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3750,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1296,Z4726,Z1296,Z1296⟩,⟨(R u57 Z2089 57),Z5430,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2844 117),Z6480,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4072 u15 15) u79 79) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1422,(R (R (R Z4980 u15 15) u79 79) u96 96),Z1422,Z1422⟩,⟨Z2240,(R Z5624 u96 96),Z2240,Z2240⟩,⟨(R u57 Z3013 57),Z6821,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4272,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1611,(R Z5075 u96 96),Z1611,Z1611⟩,⟨(R u112 Z2429 112),Z5836,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u64 Z3282 64),Z7167,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R Z1070 u87 87),Z4470,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u53 Z1879 53),(R Z5254 u87 87),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u116 Z2718 116),Z6154,(R u116 Z2718 116),(R u116 Z2718 116)⟩,⟨Z3575,Z7663,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3801,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1331,(R (R Z4919 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2149,(R Z5517 u96 96),Z2149,Z2149⟩,⟨(R u57 Z2926 57),Z6534,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4120 u15 15) u79 79),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1472,(R (R Z4999 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2299,(R Z5651 u96 96),Z2299,Z2299⟩,⟨(R Z3076 u52 52),Z6895,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z911,Z4330,Z911,Z911⟩,⟨Z1706,(R Z5117 u96 96),Z1706,Z1706⟩,⟨(R u112 (R u80 Z2498 80) 112),Z5958,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3359,Z7283,Z3359,Z3359⟩⟩,⟨⟨Z1115,Z4520,Z1115,Z1115⟩,⟨Z1938,Z5317,Z1938,Z1938⟩,⟨(R u117 Z2740 117),Z6218,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3617,Z7706,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7797,(R u65 Z20 65)⟩,⟨Z1190,Z4600,Z1190,Z1190⟩,⟨Z1998,Z5362,Z1998,Z1998⟩,⟨(R u53 Z2761 53),Z6406,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z228,Z3861,Z228,Z228⟩,⟨Z1372,(R (R Z4943 u15 15) u79 79),Z1372,Z1372⟩,⟨Z2186,Z5574,Z2186,Z2186⟩,⟨(R u57 Z2947 57),Z6602,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4188,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),(R (R Z5027 u15 15) u79 79),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 Z2375 112),Z5729,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u64 Z3172 64),Z7009,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z970,Z4414,Z970,Z970⟩,⟨Z1787,Z5169,Z1787,Z1787⟩,⟨(R Z2634 u52 52),Z6052,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3430,Z7541,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1265 121),Z4692,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2052 u48 48),Z5396,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2809 53),Z6454,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3886,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1392,(R (R Z4967 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2222,(R Z5607 u96 96),Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z6678,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4238 u87 87),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1564,(R (R Z5052 u15 15) u79 79),Z1564,Z1564⟩,⟨(R u78 Z2392 78),Z5793,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨(R Z3260 u128 128),Z7114,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),(R Z4450 u96 96),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u68 Z1848 68),(R (R Z5222 u87 87) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2703 116),Z6114,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3531,Z7639,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3763,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1305,Z4731,Z1305,Z1305⟩,⟨(R u121 Z2117 121),(R Z5441 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z2879 64),Z6494,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4088 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R (R Z4985 u15 15) u79 79) u96 96),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R Z2264 u48 48),(R Z5630 u96 96),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3027 121),Z6831,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z864,Z4284,Z864,Z864⟩,⟨(R u64 Z1619 64),Z5084,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u112 Z2435 112),Z5859,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3319,Z7234,Z3319,Z3319⟩⟩,⟨⟨Z1088,Z4480,Z1088,Z1088⟩,⟨(R u117 Z1905 117),(R Z5274 u87 87),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z6186,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3582,Z7670,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1337,(R (R (R Z4923 u15 15) u79 79) u87 87),Z1337,Z1337⟩,⟨Z2157,Z5524,Z2157,Z2157⟩,⟨(R u121 Z2931 121),Z6542,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4128,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1496,(R (R Z5003 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2320,Z5668,Z2320,Z2320⟩,⟨(R u116 Z3092 116),Z6949,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z916,Z4352,Z916,Z916⟩,⟨Z1734,(R Z5125 u96 96),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5978,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,Z7343,Z3376,Z3376⟩⟩,⟨⟨Z1123,Z4544,Z1123,Z1123⟩,⟨Z1949,Z5330,Z1949,Z1949⟩,⟨(R u117 Z2744 117),Z6258,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3629,Z7713,Z3629,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,Z7805,(R u65 Z24 65)⟩,⟨Z1207,Z4628,Z1207,Z1207⟩,⟨Z2009,Z5374,Z2009,Z2009⟩,⟨(R u117 Z2781 117),Z6414,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3873,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1376,(R (R Z4948 u15 15) u79 79),Z1376,Z1376⟩,⟨Z2190,Z5585,Z2190,Z2190⟩,⟨(R u57 Z2951 57),Z6618,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4200 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1543 78),(R (R Z5032 u15 15) u79 79),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2380,Z5752,Z2380,Z2380⟩,⟨(R Z3205 u128 128),Z7023,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z982 4),Z4420,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,Z5188,Z1813,Z1813⟩,⟨(R u116 Z2646 116),Z6062,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3488,Z7569,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1274 121),Z4706,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2059,Z5408,Z2059,Z2059⟩,⟨(R u53 Z2819 53),Z6462,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3970,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1396,(R (R Z4971 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2228,(R Z5613 u96 96),Z2228,Z2228⟩,⟨Z2999,Z6723,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4246 u87 87),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1592,(R (R Z5056 u15 15) u79 79),Z1592,Z1592⟩,⟨Z2412,Z5815,Z2412,Z2412⟩,⟨(R u64 Z3266 64),Z7124,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4456 u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),(R (R Z5237 u87 87) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2707 116),Z6129,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3540,Z7646,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3780,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1314,(R (R Z4907 u15 15) u79 79),Z1314,Z1314⟩,⟨(R u121 Z2125 121),Z5473,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z2904 116),Z6502,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z450,(R (R Z4104 u15 15) u79 79),Z450,Z450⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R (R Z4989 u15 15) u79 79) u96 96),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u112 Z2269 112),(R Z5640 u96 96),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u121 Z3037 121),Z6857,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z887,Z4302,Z887,Z887⟩,⟨(R u1 Z1663 1),Z5103,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2453 u79 79),Z5865,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3337,Z7245,Z3337,Z3337⟩⟩,⟨⟨Z1098,Z4494,Z1098,Z1098⟩,⟨(R u117 Z1914 117),(R Z5288 u87 87),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),Z6196,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3589,Z7682,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3828,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1341,(R (R (R Z4929 u15 15) u79 79) u87 87),Z1341,Z1341⟩,⟨Z2162,Z5538,Z2162,Z2162⟩,⟨(R u121 Z2935 121),Z6548,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z535,Z4142,Z535,Z535⟩,⟨Z1500,(R (R Z5010 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2344,Z5683,Z2344,Z2344⟩,⟨(R Z3101 u128 128),Z6972,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z928,Z4364,Z928,Z928⟩,⟨Z1743,Z5134,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5994,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,Z7501,Z3385,Z3385⟩⟩,⟨⟨Z1127,Z4556,Z1127,Z1127⟩,⟨Z1971,(R Z5342 u96 96),Z1971,Z1971⟩,⟨(R u117 Z2749 117),Z6350,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3637,Z7723,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29319 ok29319)
