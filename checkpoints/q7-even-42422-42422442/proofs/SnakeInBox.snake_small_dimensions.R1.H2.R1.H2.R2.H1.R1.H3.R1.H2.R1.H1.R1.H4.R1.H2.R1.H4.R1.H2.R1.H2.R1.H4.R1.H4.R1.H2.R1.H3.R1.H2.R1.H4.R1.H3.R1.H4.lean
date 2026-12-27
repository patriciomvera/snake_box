import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s21012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 4496818220) (lf 57349) (lf 57349)) (node (lf 128654337392778) (lf 1008893186271871006) (lf 128654337392778) (lf 128654337392778)) (node (lf 132505178579089) (lf 1071979318672736304) (lf 132505178579089) (lf 132505178579089)) (lf 2007269)) (node (node (lf 7379382255801213173892) (lf 113260637421646) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2007219) (lf 109959484866604) (lf 2007219) (lf 2007219)) (node (lf 679963) (lf 828752495148040204) (lf 679963) (lf 679963)) (lf 3326211)) (node (node (lf 10182981044251920580612) (lf 7822320286348798918672) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356228145) (lf 1144046255204073530) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315693637) (lf 8707628904894762926116) (lf 7315693637) (lf 7315693637)) (lf 3293509)) (node (node (lf 417827) (lf 7822338305145354944536) (lf 417827) (lf 417827)) (node (lf 59928551710789) (lf 8855446078252865290324) (lf 59928551710789) (lf 59928551710789)) (lf 110016824881924623630630956) (lf 3375485))) (node (node (node (lf 1597579) (lf 13086752826) (lf 1597579) (lf 1597579)) (node (lf 11879637135) (lf 1008898681950650408) (lf 11879637135) (lf 11879637135)) (node (lf 9003002018649834406084) (lf 936823494652559368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443580601)) (node (node (lf 42334217674757) (lf 139648916504700) (lf 42334217674757) (lf 42334217674757)) (node (lf 105015777091751) (lf 1144046255204073516) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 936849882931986444) (lf 6510321741) (lf 6510321741)) (lf 3195157)) (node (node (lf 12282224791) (lf 8855446040869469945872) (lf 12282224791) (lf 12282224791)) (node (lf 97926681115943859833552900) (lf 1008919572671742016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 7674674293757002055728) (lf 7449944167) (lf 7449944167)) (lf 3539279)) (node (node (lf 10847144912192639614982) (lf 756691603112132638) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028331806735) (lf 1004403881100640264) (lf 61028331806735) (lf 61028331806735)) (lf 132507192090831) (lf 927848735286345744))) (node (node (node (lf 13221798021) (lf 113262784528448) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176731369614) (lf 918826691282436136) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 2023641) (lf 7674638242969750470664) (lf 2023641) (lf 2023641)) (lf 14020088513050675347548)) (node (node (lf 10671480971) (lf 756683905188560912) (lf 10671480971) (lf 10671480971)) (node (lf 1405154423445192728) (lf 927841587118587958) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1827023) (lf 8707745989688981749780) (lf 1827023) (lf 1827023)) (lf 3195173)) (node (node (lf 3959676955) (lf 8264898033328603856920) (lf 3959676955) (lf 3959676955)) (node (lf 15503843527) (lf 8855355999663247949896) (lf 15503843527) (lf 15503843527)) (lf 16175145191) (lf 3440993)) (node (node (lf 57727649128485) (lf 8264961087021922041886) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434573) (lf 1004396184921784334) (lf 62127843434573) (lf 62127843434573)) (lf 7584211049) (lf 927848735823216664))) (node (node (node (lf 40134926016521) (lf 918844288233209928) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879653521) (lf 112155286781996) (lf 11879653521) (lf 11879653521)) (node (lf 6510288969) (lf 792714901499052044) (lf 6510288969) (lf 6510288969)) (lf 8523751489)) (node (node (lf 97317584773263) (lf 7822239221555506102288) (lf 97317584773263) (lf 97317584773263)) (node (lf 35738356244535) (lf 139646432968762) (lf 35738356244535) (lf 35738356244535)) (node (lf 876611) (lf 936845490254381104) (lf 876611) (lf 876611)) (lf 3227955)) (node (node (lf 105014166282383) (lf 83567179153432) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560262142083443769540) (lf 8265096220299510841420) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7181262891) (lf 3211631)) (node (node (lf 128105521160357) (lf 86869740617758) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843385361) (lf 1004403882979688484) (lf 62127843385361) (lf 62127843385361)) (lf 1085498367650955440) (lf 1080971123556745246)))) (node (node (node (node (lf 548875) (lf 131952334995500) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 1144001175227432990) (lf 24741897609229) (lf 24741897609229)) (node (lf 8265082710607389065360) (lf 1004410481391730744) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7986798647)) (node (node (lf 7379454317793767399556) (lf 116559172304980) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 2007225) (lf 112158508154924) (lf 2007225) (lf 2007225)) (node (lf 1827037) (lf 828755793682972684) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 1253525) (lf 8855355968876922372112) (lf 1253525) (lf 1253525)) (node (lf 1441187619047669808) (lf 954873077803057216) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 7010564478907416199204) (lf 6778560549) (lf 6778560549)) (lf 3457353)) (node (node (lf 1466531) (lf 8855364980474223640600) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 9372026969911710318676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 131957302051044) (lf 3359103))) (node (node (node (lf 1409359877) (lf 113262784528442) (lf 1409359877) (lf 1409359877)) (node (lf 16040468623) (lf 918826688061112360) (lf 16040468623) (lf 16040468623)) (node (lf 9003002017000365523092) (lf 7674485120582419595272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 135256306548920)) (node (node (lf 9887797121270128132100) (lf 7822104113566684741648) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010591510958326464662) (lf 1080963973643714614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 1062957271447273484) (lf 8389369933) (lf 8389369933)) (lf 3375385)) (node (node (lf 31337759285257) (lf 9372026932528314974224) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670172896167502018) (lf 1008922871206674496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 8707746005082144538672) (lf 15638257863) (lf 15638257863)) (lf 3539285)) (node (node (lf 15503646887) (lf 819741997224263710) (lf 15503646887) (lf 15503646887)) (node (lf 100948774286038799349235726) (lf 122605076070412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16175194343) (lf 1080943082922598416))) (node (node (node (lf 2617368583) (lf 123158389325888) (lf 2617368583) (lf 2617368583)) (node (lf 62125695672361) (lf 8265096200508301541416) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728663) (lf 7674647250169005228040) (lf 1728663) (lf 1728663)) (lf 115457101795695841518534718)) (node (node (lf 7600770206283894702214) (lf 8855193839290336739344) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107875993) (lf 1008906380411404342) (lf 101717107875993) (lf 101717107875993)) (node (lf 12986944728738600517712) (lf 792727003643379754) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162407)) (node (node (lf 10671579283) (lf 83566776385560) (lf 10671579283) (lf 10671579283)) (node (lf 57729259986953) (lf 927851482723237960) (lf 57729259986953) (lf 57729259986953)) (lf 16175145189) (lf 3539297)) (node (node (lf 57728186064937) (lf 86865714036766) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535523123217) (lf 1044957718626762766) (lf 44535523123217) (lf 44535523123217)) (lf 62129722695729) (lf 89620399226904))) (node (node (node (lf 79791760605869319544422404) (lf 1080973874818842696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131953274978448) (lf 8321974316) (lf 131953274978448) (lf 131953274978448)) (node (lf 14564368585) (lf 93469226123276) (lf 14564368585) (lf 14564368585)) (lf 8389402689)) (node (node (lf 114910844559497) (lf 954842291477364752) (lf 114910844559497) (lf 114910844559497)) (node (lf 69823350956087) (lf 1144024264971190330) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876163) (lf 1098975076840013872) (lf 1876163) (lf 1876163)) (lf 3277113)) (node (node (lf 8191210140627843072142) (lf 1143997876692008984) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769480) (lf 1008918475039309900) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059) (lf 3441009)) (node (node (lf 128105521160329) (lf 8855337962174994251806) (lf 128105521160329) (lf 128105521160329)) (node (lf 132505178595533) (lf 1004399485067329574) (lf 132505178595533) (lf 132505178595533)) (lf 16577880243) (lf 92369915838504)))) (node (node (node (node (lf 1138821) (lf 100066497396790) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 954855485616783400) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728707) (lf 1004417078864248894) (lf 1728707) (lf 1728707)) (lf 2023655)) (node (node (lf 2885804043) (lf 123153624596515) (lf 2885804043) (lf 2885804043)) (node (lf 1098979476094877844) (lf 1144027563506122796) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 2056415) (lf 855780690384781324) (lf 2056415) (lf 2056415)) (lf 3293453)) (node (node (lf 1237015) (lf 8265069165716397735952) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 1144024264971190336) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 7231979452087373643814) (lf 15638241445) (lf 15638241445)) (lf 3391821)) (node (node (lf 10773348923200854310916) (lf 8855446045267516456984) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114897932) (lf 1144037459111149664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 131957302001868) (lf 3506559))) (node (node (node (lf 4630618117) (lf 10939760698) (lf 4630618117) (lf 4630618117)) (node (lf 12819193999) (lf 1080956277062369320) (lf 12819193999) (lf 12819193999)) (node (lf 680007) (lf 828750301493657608) (lf 680007) (lf 680007)) (lf 2056315)) (node (node (lf 43432789794827) (lf 711647908914774032) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076653869361651826838) (lf 927841584031465526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 6789194530728616263694) (lf 14832804045) (lf 14832804045)) (lf 3522841)) (node (node (lf 101715631349897) (lf 7526983234382605828120) (lf 101715631349897) (lf 101715631349897)) (node (lf 8412670172895966150788) (lf 1080987063388209216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 8707800052675719594040) (lf 1908841) (lf 1908841)) (lf 3539287)) (node (node (lf 31338833174565) (lf 954849988058644510) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297862) (lf 116010288283660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773485263) (lf 89619862355984))) (node (node (node (lf 11208417415) (lf 131954482479168) (lf 11208417415) (lf 11208417415)) (node (lf 35737416572945) (lf 9371954888128416448552) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023623) (lf 8560172030501967134728) (lf 2023623) (lf 2023623)) (lf 1148555360443547838)) (node (node (lf 44531361898509) (lf 79169132527632) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515689) (lf 1144014369366966326) (lf 1515689) (lf 1515689)) (node (lf 1013431976714698912) (lf 936842191719497770) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162411)) (node (node (lf 1810593) (lf 1008889885857513496) (lf 1810593) (lf 1810593)) (node (lf 99135164195684672269221896) (lf 1008916276016054344) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16175145129) (lf 3260771)) (node (node (lf 128104447402149) (lf 86869740568606) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395977) (lf 122606687879206) (lf 53331750395977) (lf 53331750395977)) (lf 132507192107217) (lf 89620801388574))) (node (node (node (lf 84122371432581) (lf 954875284275494988) (lf 84122371432581) (lf 84122371432581)) (node (lf 11289920813158002606098) (lf 113254932676652) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843417) (lf 107762877497356) (lf 1843417) (lf 1843417)) (lf 3187075)) (node (node (lf 936845489248256136) (lf 900799095143661584) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 69823216705567) (lf 1144027563506122810) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925315) (lf 936849888300892216) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 15100813471) (lf 954846689523925016) (lf 15100813471) (lf 15100813471)) (node (lf 7181279307) (lf 1144026463994871884) (lf 7181279307) (lf 7181279307)) (lf 16846250155) (lf 3195253)) (node (node (lf 8560118009301034107016) (lf 8265060166213724373022) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858284177) (lf 1004407181917274154) (lf 114912858284177) (lf 114912858284177)) (lf 68727329300565) (lf 107213658521640)))) (node (node (node (node (lf 1204359) (lf 1080963977066709046) (lf 1204359) (lf 1204359)) (node (lf 12819243179) (lf 1144006672784916520) (lf 12819243179) (lf 12819243179)) (node (lf 102762974726248130400632900) (lf 1062965523690389572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783975)) (node (node (lf 11476885643) (lf 1144037461594194016) (lf 11476885643) (lf 11476885643)) (node (lf 65424767508531) (lf 1080987063388209196) (lf 65424767508531) (lf 65424767508531)) (node (lf 1663131) (lf 855781789896425484) (lf 1663131) (lf 1663131)) (lf 3457297)) (node (node (lf 10671562903) (lf 8265096187314162008080) (lf 10671562903) (lf 10671562903)) (node (lf 55531042086981) (lf 1080976068271767616) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 8707718980185845383210) (lf 16443547845) (lf 16443547845)) (lf 3359055)) (node (node (lf 10846928731713944436742) (lf 9372026936926361485336) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1062970472097464516) (lf 1004392885984198664) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 69826572574799) (lf 89619861864464))) (node (node (node (lf 11074084997) (lf 109964249595968) (lf 11074084997) (lf 11074084997)) (node (lf 16040583335) (lf 8265042157312772997160) (lf 16040583335) (lf 16040583335)) (node (lf 103367511432038938879508502) (lf 7674593206973476683784) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816755)) (node (node (lf 9731956871) (lf 8264852992934283558928) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558553) (lf 100063880151094) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 792721505279934484) (lf 778319) (lf 778319)) (lf 3473695)) (node (node (lf 7969822190145161560200) (lf 9371657641756916432920) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4899528711) (lf 1144046255204073536) (lf 4899528711) (lf 4899528711)) (lf 108807456308923179341512744) (lf 3490139)) (node (node (lf 26940786663433) (lf 1144001175226777630) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092016033906830) (lf 122608297689100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114718415) (lf 89620398735384))) (node (node (node (lf 40133852209159) (lf 13087244352) (lf 40133852209159) (lf 40133852209159)) (node (lf 11215908654132547092496) (lf 1008906378532012076) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777753) (lf 8781587002582412951560) (lf 1777753) (lf 1777753)) (lf 8523849841)) (node (node (lf 10035389090457605750792) (lf 1080943082922672144) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11585104751532957909018) (lf 116553870213178) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942181) (lf 1098971778305130538) (lf 942181) (lf 942181)) (lf 3178801)) (node (node (lf 10551960982613777399830) (lf 819738699360550936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035269) (lf 1144024264971616328) (lf 128107132035269) (lf 128107132035269)) (lf 1925227) (lf 3309929)) (node (node (lf 128104447402121) (lf 927828389891932190) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750395921) (lf 127558315409512) (lf 53331750395921) (lf 53331750395921)) (lf 132507057856689) (lf 927848736225869854))) (node (node (node (lf 92919001391241) (lf 112163273277516) (lf 92919001391241) (lf 92919001391241)) (node (lf 1089971177395601554) (lf 8322023468) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777817) (lf 130852622024716) (lf 1777817) (lf 1777817)) (lf 3252619)) (node (node (lf 1220629) (lf 1008885487811166224) (lf 1220629) (lf 1220629)) (node (lf 17114325175) (lf 1080987063388209210) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1099005863165591656) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 1008894837821472912) (lf 1143997876692058136) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15772262603) (lf 9371954909019137376334) (lf 15772262603) (lf 15772262603)) (lf 68727060930637) (lf 3277175)) (node (node (lf 10994520700901422022666) (lf 8265069173412979130398) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 132505178579145) (lf 1004407182319927344) (lf 132505178579145) (lf 132505178579145)) (lf 1675407238955302996) (lf 92369916493864))))) (node (node (node (node (node (lf 155653) (lf 13086752812) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 9371954882630858309662) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353737) (lf 1004407182454145074) (lf 132506252353737) (lf 132506252353737)) (lf 2007253)) (node (node (lf 7379454313395251101828) (lf 113262784905294) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16443138213) (lf 1144024264971190316) (lf 16443138213) (lf 16443138213)) (node (lf 614427) (lf 855774093314916364) (lf 614427) (lf 614427)) (lf 3547567)) (node (node (lf 1243039678052057092) (lf 8855337954478412857360) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362592313) (lf 139646433460282) (lf 4362592313) (lf 4362592313)) (node (lf 7315693605) (lf 6789194542823244169252) (lf 7315693605) (lf 7315693605)) (lf 3375433)) (node (node (lf 1351843) (lf 8855355973274968883224) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 1008922873085821012) (lf 59928820162629) (lf 59928820162629)) (lf 132507057873101) (lf 3391869))) (node (node (node (lf 1597587) (lf 109964249595962) (lf 1597587) (lf 1597587)) (node (lf 16040468647) (lf 92367298707496) (lf 16040468647) (lf 16040468647)) (node (lf 8117540287063797563540) (lf 1044909887320064008) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 15638143161)) (node (node (lf 9887652990688889487364) (lf 139651063988348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107859607) (lf 139646433460268) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 1062950674377408524) (lf 8389402717) (lf 8389402717)) (lf 3227925)) (node (node (lf 6715326495144419672198) (lf 1008885489690476560) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111747322053) (lf 1080977167783411776) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 8707691961886615994416) (lf 7047274535) (lf 7047274535)) (lf 3375445)) (node (node (lf 12282306727) (lf 8264898036627138740254) (lf 12282306727) (lf 12282306727)) (node (lf 61028197556239) (lf 1004407179635572744) (lf 61028197556239) (lf 61028197556239)) (lf 16175194347) (lf 954852740864573456))) (node (node (node (lf 882795696851320965) (lf 116559171977280) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1450033) (lf 8265069178910537269288) (lf 1450033) (lf 1450033)) (node (lf 1777815) (lf 8560081958509419560968) (lf 1777815) (lf 1777815)) (lf 2089087)) (node (node (lf 10671480967) (lf 756683906530738192) (lf 10671480967) (lf 10671480967)) (node (lf 12416639145) (lf 9371873831031705026614) (lf 12416639145) (lf 12416639145)) (node (lf 2089183) (lf 765702107344224292) (lf 2089183) (lf 2089183)) (lf 3227941)) (node (node (lf 1302683) (lf 8855193843688383250456) (lf 1302683) (lf 1302683)) (node (lf 13893165191) (lf 918844283468480584) (lf 13893165191) (lf 13893165191)) (lf 132506789404873) (lf 3473761)) (node (node (lf 31338833158153) (lf 8855256897381701435422) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523155985) (lf 1004399483456716814) (lf 44535523155985) (lf 44535523155985)) (lf 62129856913457) (lf 1008913529116033048))) (node (node (node (lf 40134926082057) (lf 927851487487967304) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686377) (lf 113254932627500) (lf 16174686377) (lf 16174686377)) (node (lf 6510288921) (lf 1062930883167813644) (lf 6510288921) (lf 6510288921)) (lf 8523620417)) (node (node (lf 114909770817679) (lf 8855256889685120040976) (lf 114909770817679) (lf 114909770817679)) (node (lf 35738356244511) (lf 1008916274136809530) (lf 35738356244511) (lf 35738356244511)) (node (lf 106994141370981130044981282) (lf 1044931881311469616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277107)) (node (node (lf 8191075032088930599054) (lf 1008889885857628184) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7969930299079227113608) (lf 8855392030659290234956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235) (lf 3244399)) (node (node (lf 128104447385737) (lf 1144001175226941470) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 1004407181514620964) (lf 62128917192721) (lf 62128917192721)) (lf 1085497268139327664) (lf 89620801880094)))) (node (node (node (node (lf 548883) (lf 131954482479148) (lf 548883) (lf 548883)) (node (lf 59926403964965) (lf 92362869407784) (lf 59926403964965) (lf 59926403964965)) (node (lf 8855446076609906933904) (lf 1004417078461595704) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 13798732086116386390070)) (node (node (lf 1138699) (lf 116561319788628) (lf 1138699) (lf 1138699)) (node (lf 1351829) (lf 1144026463994478636) (lf 1351829) (lf 1351829)) (node (lf 1810635) (lf 855777391849848844) (lf 1810635) (lf 1810635)) (lf 3178765)) (node (node (lf 14295441557) (lf 918813497142902800) (lf 14295441557) (lf 14295441557)) (node (lf 565315) (lf 1008916274136809536) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 7010591500505180471332) (lf 15906709733) (lf 15906709733)) (lf 3539273)) (node (node (lf 10773096719422698307588) (lf 927825094444171288) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100344237589254090412032012) (lf 1144030862041382996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1080994218402152652) (lf 3383707))) (node (node (node (lf 4630585349) (lf 123156241842234) (lf 4630585349) (lf 4630585349)) (node (lf 12819194023) (lf 927833887450071080) (lf 12819194023) (lf 12819194023)) (node (lf 729171) (lf 7674512142180183867400) (lf 729171) (lf 729171)) (lf 1108019664322756792)) (node (node (lf 9887797121270329483268) (lf 8855121781696298680336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9076653869361651925158) (lf 1144014369366425654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 1062963868517138444) (lf 15101305045) (lf 15101305045)) (lf 3424537)) (node (node (lf 10330573011789929414664) (lf 1143993478646038544) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7822338331541218279556) (lf 1080980466318344256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 9003074054247129382960) (lf 15638257831) (lf 15638257831)) (lf 3359063)) (node (node (lf 8486322021408760414342) (lf 86865311268894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 14966587404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203907735759) (lf 1080953530431176720))) (node (node (node (lf 9597689991) (lf 131948912050211) (lf 9597689991) (lf 9597689991)) (node (lf 35737416605713) (lf 954855488301465640) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827015) (lf 7674674271766769500168) (lf 1827015) (lf 1827015)) (lf 140204578824383)) (node (node (lf 1187857) (lf 756683910557270032) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 9371954895824997842998) (lf 12416639145) (lf 12416639145)) (node (lf 123709622460577) (lf 801734202898137130) (lf 123709622460577) (lf 123709622460577)) (lf 3211559)) (node (node (lf 10671579275) (lf 83567179038744) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874309) (lf 9371873840927309676616) (lf 57729796874309) (lf 57729796874309)) (lf 15638241481) (lf 3162467)) (node (node (lf 97318121824421) (lf 918821190502924318) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192783) (lf 1004399483859370004) (lf 62128917192783) (lf 62128917192783)) (lf 7584161841) (lf 107212585271320))) (node (node (node (lf 84122371432583) (lf 109962102538312) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466419) (lf 139646432919596) (lf 1466419) (lf 1466419)) (node (lf 1777877) (lf 96767761055756) (lf 1777877) (lf 1777877)) (lf 7584096321)) (node (node (lf 114910844690577) (lf 1080943082922786832) (lf 114910844690577) (lf 114910844690577)) (node (lf 69823350956063) (lf 1080976068271767610) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 1044932980823097394) (lf 1876131) (lf 1876131)) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 900803493190172696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443753096) (lf 9371954907919625748556) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987) (lf 3457393)) (node (node (lf 8560118009301034123428) (lf 900806795214782494) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858316945) (lf 1004403883113906214) (lf 114912858316945) (lf 114912858316945)) (lf 9224480056519836713138) (lf 107213658357800)))) (node (node (node (node (lf 1335429) (lf 107214598045750) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 1008898681950535720) (lf 59926672416781) (lf 59926672416781)) (node (lf 1990867) (lf 1062972120357503038) (lf 1990867) (lf 1990867)) (lf 2023607)) (node (node (lf 5033517067) (lf 123156242071648) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 1008922871206674476) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 882802288551657484) (lf 1826971) (lf 1826971)) (lf 3375377)) (node (node (lf 2080579607) (lf 8855364976076177129488) (lf 2080579607) (lf 2080579607)) (node (lf 1663171) (lf 927853678659469376) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 6789194546121779052586) (lf 16443613413) (lf 16443613413)) (lf 3457357)) (node (node (lf 11342749829) (lf 1008889887736987672) (lf 11342749829) (lf 11342749829)) (node (lf 130305886871749) (lf 1144046255204171888) (lf 130305886871749) (lf 130305886871749)) (lf 1957999) (lf 3539327))) (node (node (node (lf 2483200005) (lf 13087244346) (lf 2483200005) (lf 2483200005)) (node (lf 16040583339) (lf 92367298756648) (lf 16040583339) (lf 16040583339)) (node (lf 679959) (lf 882793497022201864) (lf 679959) (lf 679959)) (lf 8523849851)) (node (node (lf 43432789794823) (lf 711647910256951312) (lf 43432789794823) (lf 43432789794823)) (node (lf 9076653868811560468630) (lf 954863182198341686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810645) (lf 7231952417295469838350) (lf 1810645) (lf 1810645)) (lf 3359007)) (node (node (lf 6789122479188201341064) (lf 8264852997332330070040) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1630279) (lf 123153624596544) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 7674728344649111994430) (lf 62129453998121) (lf 62129453998121)) (lf 3359067)) (node (node (lf 22542605918217) (lf 1008893184392396830) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191291231262545068174) (lf 122607358050316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114718443) (lf 107212048400400))) (node (node (node (lf 13356032135) (lf 8322023459) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446953) (lf 1080956277868068904) (lf 62126769446953) (lf 62126769446953)) (node (lf 1630359) (lf 8707745983091911983112) (lf 1630359) (lf 1630359)) (lf 1148555359906676926)) (node (node (lf 26939175837705) (lf 900799095143497744) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515673) (lf 109955995140154) (lf 1515673) (lf 1515673)) (node (lf 1013431976446263456) (lf 1044928582776586282) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195179)) (node (node (lf 120957017735316) (lf 1080947480969183256) (lf 120957017735316) (lf 120957017735316)) (node (lf 99135754527523827993837576) (lf 9371954905720602493000) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 132506789159081) (lf 3309923)) (node (node (lf 101716705222823) (lf 1144001175226892318) (lf 101716705222823) (lf 101716705222823)) (node (lf 62127843418185) (lf 122607358967856) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107185) (lf 107212987432990))) (node (node (node (lf 92918464454789) (lf 1008918479804039244) (lf 92918464454789) (lf 92918464454789)) (node (lf 11289920815357025861650) (lf 116553870213164) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101272217) (lf 114359947362316) (lf 15101272217) (lf 15101272217)) (lf 3195139)) (node (node (lf 936845490254913678) (lf 918813493921579024) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 69823216672799) (lf 1008922871206674490) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990851) (lf 1044936279357980728) (lf 1990851) (lf 1990851)) (lf 3375425)) (node (node (lf 10805780625) (lf 1008889885857677336) (lf 10805780625) (lf 10805780625)) (node (lf 5167996939) (lf 954876379022393422) (lf 5167996939) (lf 5167996939)) (lf 15772246187) (lf 3277173)) (node (node (lf 1400875) (lf 8855355976573503766558) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 1004400585250062384) (lf 132506252353743) (lf 132506252353743)) (lf 1675407238955417700) (lf 927848736896958504)))) (node (node (node (node (lf 1335431) (lf 1080971125167358006) (lf 1335431) (lf 1335431)) (node (lf 11879669903) (lf 8264961092519480180776) (lf 11879669903) (lf 11879669903)) (node (lf 102762089264516544363790356) (lf 87970057125896) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114783927)) (node (node (lf 13624500363) (lf 1144037463741677664) (lf 13624500363) (lf 13624500363)) (node (lf 34638441930791) (lf 123153624596524) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056347) (lf 1062947375842476044) (lf 2056347) (lf 2056347)) (lf 3490065)) (node (node (lf 10268893319) (lf 8855391997673941401616) (lf 10268893319) (lf 10268893319)) (node (lf 46734412128261) (lf 112158508154944) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 7010564485504485965872) (lf 16443547813) (lf 16443547813)) (lf 3408207)) (node (node (lf 10847144912192706764834) (lf 1143997876692549656) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1695823) (lf 1004393985495842824) (lf 1695823) (lf 1695823)) (lf 13503584177088541573222) (lf 107212047908880))) (node (node (node (lf 13221568645) (lf 112161125400640) (lf 13221568645) (lf 13221568645)) (node (lf 16040386703) (lf 900812292772921384) (lf 16040386703) (lf 16040386703)) (node (lf 1777875) (lf 7674611221371986198536) (lf 1777875) (lf 1777875)) (lf 17114816747)) (node (node (lf 10671497359) (lf 8855148803294062952464) (lf 10671497359) (lf 10671497359)) (node (lf 31339772715033) (lf 1144014369366474806) (lf 31339772715033) (lf 31339772715033)) (node (lf 1040479) (lf 936836693356052500) (lf 1040479) (lf 1040479)) (lf 3490079)) (node (node (lf 1269787) (lf 756688303235072024) (lf 1269787) (lf 1269787)) (node (lf 5302181895) (lf 139646433460288) (lf 5302181895) (lf 5302181895)) (lf 13282128667113555558440) (lf 3318163)) (node (node (lf 57728185999399) (lf 819741997492781086) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712209) (lf 122606285078542) (lf 1712209) (lf 1712209)) (lf 1974385) (lf 107212584779800))) (node (node (node (lf 40133852209157) (lf 139648916504640) (lf 40133852209157) (lf 40133852209157)) (node (lf 11216124835161333661736) (lf 100063880069164) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510288981) (lf 9002947931467330224136) (lf 6510288981) (lf 6510288981)) (lf 8523849825)) (node (node (lf 10035389090457605734408) (lf 79173159059472) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11585104751532957843482) (lf 123151745286202) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876647) (lf 801737501433020464) (lf 876647) (lf 876647)) (lf 3211569)) (node (node (lf 10551960982613777399822) (lf 8264961083723387158552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912455598217) (lf 7822347340931912024140) (lf 114912455598217) (lf 114912455598217)) (lf 7315742763) (lf 3342697)) (node (node (lf 101716705222821) (lf 954849988058808350) (lf 101716705222821) (lf 101716705222821)) (node (lf 62127843418129) (lf 1004393987374891044) (lf 62127843418129) (lf 62127843418129)) (lf 132506789224625) (lf 1008895937332641822))) (node (node (node (lf 110511187435657) (lf 1008919579315667022) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515699) (lf 139646432968748) (lf 1515699) (lf 1515699)) (node (lf 761931) (lf 134151156957196) (lf 761931) (lf 761931)) (lf 3285391)) (node (node (lf 46730922074131) (lf 1080943082922835984) (lf 46730922074131) (lf 46730922074131)) (node (lf 140200551833759) (lf 123153624596538) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315726437) (lf 6494019616045590200356) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 303139) (lf 7822320290746845429784) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 1080977168588996686) (lf 13758980235) (lf 13758980235)) (lf 68727060930605) (lf 3449251)) (node (node (lf 10994736881380184383522) (lf 8265096195010743402526) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912724066449) (lf 950367285326413872) (lf 114912724066449) (lf 114912724066449)) (lf 16443662549) (lf 107213659013160))))) (node (node (node (node (node (lf 90119) (lf 123156241842220) (lf 90119) (lf 90119)) (node (lf 26941055131661) (lf 1080950780309930014) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178546321) (lf 950363987328352312) (lf 132505178546321) (lf 132505178546321)) (lf 2023543)) (node (node (lf 7379454317793297612932) (lf 1144027568137027662) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515685) (lf 927853678659469356) (lf 1515685) (lf 1515685)) (node (lf 1007643) (lf 1062939679260966924) (lf 1007643) (lf 1007643)) (lf 3178761)) (node (node (lf 1220755) (lf 9371846788543219826704) (lf 1220755) (lf 1220755)) (node (lf 4362592305) (lf 918844280247222336) (lf 4362592305) (lf 4362592305)) (node (lf 7852564549) (lf 7010555471708161441828) (lf 7852564549) (lf 7852564549)) (lf 3408201)) (node (node (lf 1368227) (lf 918817895189413912) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 9371954912317672259668) (lf 44535388872717) (lf 44535388872717)) (lf 132507057823949) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 112161125400634) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243151) (lf 1144006672785031208) (lf 12819243151) (lf 12819243151)) (node (lf 9003002018649834406036) (lf 1062924286097981448) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 135256306680024)) (node (node (lf 9887797105876965343236) (lf 684626311150501904) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015642841255) (lf 100059853570102) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820749) (lf 1062953972912341004) (lf 6241820749) (lf 6241820749)) (lf 3277077)) (node (node (lf 1253401) (lf 9371954874934276915216) (lf 1253401) (lf 1253401)) (node (lf 125907840344261) (lf 113258019799104) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 8781478938181588418608) (lf 7449927719) (lf 7449927719)) (lf 3391829)) (node (node (lf 15503532199) (lf 756691607138664478) (lf 15503532199) (lf 15503532199)) (node (lf 61028197523471) (lf 950373879711924232) (lf 61028197523471) (lf 61028197523471)) (lf 140203907735783) (lf 954870333050617872))) (node (node (node (lf 1006706695) (lf 116561319460928) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605737) (lf 927833890537193512) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728711) (lf 8707655911099364409352) (lf 1728711) (lf 1728711)) (lf 8523800687)) (node (node (lf 13892706439) (lf 7822176171160722800656) (lf 13892706439) (lf 13892706439)) (node (lf 12416639129) (lf 8855392018564662329398) (lf 12416639129) (lf 12416639129)) (node (lf 1826975) (lf 792723705108496420) (lf 1826975) (lf 1826975)) (lf 3260709)) (node (node (lf 1269907) (lf 756688308603781144) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 9371864833728054919240) (lf 1646665) (lf 1646665)) (lf 15638257865) (lf 3490145)) (node (node (lf 57728185999397) (lf 819742001921966110) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412361) (lf 1004403881503293454) (lf 53331750412361) (lf 53331750412361)) (lf 7584210993) (lf 1080953530968047640))) (node (node (node (lf 79790579942186610048679940) (lf 1008916280780783688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16174686353) (lf 123151745237036) (lf 16174686353) (lf 16174686353)) (node (lf 5973286937) (lf 90170691190796) (lf 5973286937) (lf 5973286937)) (lf 8389533793)) (node (node (lf 97317584773257) (lf 819734305340571664) (lf 97317584773257) (lf 97317584773257)) (node (lf 69823350956091) (lf 1080973869248479290) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 1062946279820984368) (lf 1892581) (lf 1892581)) (lf 3178809)) (node (node (lf 8191210140627843104918) (lf 1080947480969297944) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560226109437932765320) (lf 954875279510765644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603) (lf 3285391)) (node (node (lf 101716705222793) (lf 7527172388865490616350) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912858317001) (lf 1004410480049553444) (lf 114912858317001) (lf 114912858317001)) (lf 7986913395) (lf 107212987924510)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939760684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 92363272060968) (lf 59926403964941) (lf 59926403964941)) (node (lf 696403) (lf 1071979319209607224) (lf 696403) (lf 696403)) (lf 2023667)) (node (node (lf 1006739467) (lf 1080987066810892384) (lf 1006739467) (lf 1006739467)) (node (lf 2007205) (lf 1080977167783411756) (lf 2007205) (lf 2007205)) (node (lf 2056413) (lf 1062942977795899404) (lf 2056413) (lf 2056413)) (lf 3195149)) (node (node (lf 1220741) (lf 9371864802941729341456) (lf 1220741) (lf 1220741)) (node (lf 614467) (lf 1080973869248479296) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 8707718976887310499876) (lf 16443580645) (lf 16443580645)) (lf 3342667)) (node (node (lf 10773348923201055662114) (lf 9371873814539030609944) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 100344827885064449117683724) (lf 1080987064193646688) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 131957302051020) (lf 3441023))) (node (node (node (lf 1409392645) (lf 123158389325882) (lf 1409392645) (lf 1409392645)) (node (lf 11476983951) (lf 954855485616947240) (lf 11476983951) (lf 11476983951)) (node (lf 729159) (lf 765699906710355976) (lf 729159) (lf 729159)) (lf 135255501242552)) (node (node (lf 1171471) (lf 684626316519211024) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 900819985864589366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 792721504877281294) (lf 15101305037) (lf 15101305037)) (lf 3473689)) (node (node (lf 10330573028832560988180) (lf 711652306961285144) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412634141899923931268) (lf 116556554731584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 8560145035292481929272) (lf 15503777959) (lf 15503777959)) (lf 3424599)) (node (node (lf 1384489) (lf 86865713922078) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 122606552645644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114734831) (lf 1080943082922860560))) (node (node (node (lf 11208302727) (lf 131952334995520) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446957) (lf 8855446054063609479208) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023647) (lf 7674701293364533772296) (lf 2023647) (lf 2023647)) (lf 140204310388927)) (node (node (lf 9346855575561) (lf 819734300642869264) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639129) (lf 1080963974449463350) (lf 12416639129) (lf 12416639129)) (node (lf 1013431976714764496) (lf 828755800662409258) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227943)) (node (node (lf 1319067) (lf 900803493190008856) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 954873080487510088) (lf 57729259970569) (lf 57729259970569)) (lf 15638241449) (lf 3195235)) (node (node (lf 101716168335525) (lf 1008893184392511518) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750412305) (lf 1004407180440879124) (lf 53331750412305) (lf 53331750412305)) (lf 111225344864161882050265136) (lf 1144021517937393688))) (node (node (node (lf 92918464454791) (lf 109964250021960) (lf 92918464454791) (lf 92918464454791)) (node (lf 11289668611578869858322) (lf 109955995140140) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14564368537) (lf 97867272699916) (lf 14564368537) (lf 14564368537)) (lf 1729451533659799616)) (node (node (lf 792721505079378056) (lf 79173159174160) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 34638576148511) (lf 112158508154938) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 855785095008075832) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 10805829785) (lf 918817891968090136) (lf 10805829785) (lf 10805829785)) (node (lf 1663051) (lf 1080976069077368908) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 3482023)) (node (node (lf 8560118005452542083208) (lf 9371846796239801221150) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 123709085573321) (lf 1004407181648838694) (lf 123709085573321) (lf 123709085573321)) (lf 2007157) (lf 107213658472488)))) (node (node (node (node (lf 1597573) (lf 1008906383028650038) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 1080956277062205480) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1071979319612260414) (lf 1744981) (lf 1744981)) (lf 17114783987)) (node (node (lf 10403045515) (lf 123153624596547) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930803) (lf 1080980466318344236) (lf 34638441930803) (lf 34638441930803)) (node (lf 2056403) (lf 1062946276330831884) (lf 2056403) (lf 2056403)) (lf 3408145)) (node (node (lf 3691192343) (lf 927820696397660176) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 954875276826345536) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 7010555475006696325162) (lf 15906676933) (lf 15906676933)) (lf 3490125)) (node (node (lf 15369314469) (lf 9371954879332323426328) (lf 15369314469) (lf 15369314469)) (node (lf 990906280989769924) (lf 1004380791356112904) (lf 990906280989769924) (lf 990906280989769924)) (lf 62129856929871) (lf 3277185))) (node (node (node (lf 4630683653) (lf 139651063988282) (lf 4630683653) (lf 4630683653)) (node (lf 16040419471) (lf 1144006672785080360) (lf 16040419471) (lf 16040419471)) (node (lf 581655) (lf 936836692550746120) (lf 581655) (lf 581655)) (lf 8389615675)) (node (node (lf 9731956875) (lf 7526983229984559317008) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 1008906378532094006) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 7674728318260832927758) (lf 1810637) (lf 1810637)) (lf 3408159)) (node (node (lf 7969822190145161576596) (lf 8855148807692109463576) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5302198343) (lf 1144037459110920256) (lf 5302198343) (lf 5302198343)) (lf 13282160193960349040712) (lf 3391835)) (node (node (lf 57727112241189) (lf 1080950779504066590) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297806) (lf 122607894986764) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773452495) (lf 878288798956634136))) (node (node (node (lf 1122313) (lf 10939760704) (lf 1122313) (lf 1122313)) (node (lf 62125695639569) (lf 1144006672785571880) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023575) (lf 8560226073697495678984) (lf 2023575) (lf 2023575)) (lf 1148553160883421374)) (node (node (lf 44531361882121) (lf 918813493921415184) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416524441) (lf 112155286831162) (lf 12416524441) (lf 12416524441)) (node (lf 843877) (lf 1062942981286101034) (lf 843877) (lf 843877)) (lf 3244331)) (node (node (lf 1302559) (lf 83571205570584) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877768) (lf 1080973870054113352) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638012073) (lf 3178857)) (node (node (lf 97318121824393) (lf 900806791725056030) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388905489) (lf 122607895838776) (lf 44535388905489) (lf 44535388905489)) (lf 132507192074449) (lf 918823944785068062))) (node (node (node (lf 110510650499205) (lf 1080976073842098252) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282388627) (lf 123151745286188) (lf 12282388627) (lf 12282388627)) (node (lf 1777865) (lf 127554087092236) (lf 1777865) (lf 1777865)) (lf 3219847)) (node (node (lf 936845490254913672) (lf 927820693310537744) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 11732696719620923932726) (lf 116556554731578) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1597603) (lf 1062950677867495480) (lf 1597603) (lf 1597603)) (lf 3408193)) (node (node (lf 15100813465) (lf 1080947480969347096) (lf 15100813465) (lf 15100813465)) (node (lf 99740291179273090748661770) (lf 9371900865823608832078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9224444023324234301610) (lf 3309941)) (node (node (lf 32438613270539) (lf 918821193724297246) (lf 32438613270539) (lf 32438613270539)) (node (lf 132505178595473) (lf 1004403883784994864) (lf 132505178595473) (lf 132505178595473)) (lf 1675403390463279188) (lf 1008898686447255592)))) (node (node (node (node (lf 1597575) (lf 100066497888310) (lf 1597575) (lf 1597575)) (node (lf 16040468651) (lf 8855256902879259574312) (lf 16040468651) (lf 16040468651)) (node (lf 102762974726248130400632852) (lf 792708304429219848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577798329)) (node (node (lf 909820593553129611) (lf 131952335093872) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 65425170178103) (lf 1144037459110920236) (lf 65425170178103) (lf 65425170178103)) (node (lf 9224371956932425629850) (lf 855785088431357964) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522833)) (node (node (lf 12282175639) (lf 954842294161932304) (lf 12282175639) (lf 12282175639)) (node (lf 97926681079912863791333380) (lf 1144026463994478656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 7010591507102250238000) (lf 15369543845) (lf 15369543845)) (lf 3440975)) (node (node (lf 10847144904496058220550) (lf 756691601769955358) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523139655) (lf 950356287525617672) (lf 44535523139655) (lf 44535523139655)) (lf 13503521126143666995278) (lf 918823943845543952))) (node (node (node (lf 11074183301) (lf 112163272884288) (lf 11074183301) (lf 11074183301)) (node (lf 16040583311) (lf 8265060171711282511912) (lf 16040583311) (lf 16040583311)) (node (lf 1827033) (lf 6789194527430081380360) (lf 1827033) (lf 1827033)) (lf 139654823035114)) (node (node (lf 113810124972175) (lf 711647914283483152) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737953443865) (lf 918834387863830582) (lf 35737953443865) (lf 35737953443865)) (node (lf 778271) (lf 1044923084413141012) (lf 778271) (lf 778271)) (lf 3522847)) (node (node (lf 2080595987) (lf 756688304577249304) (lf 2080595987) (lf 2080595987)) (node (lf 13893181639) (lf 7822338331533634011208) (lf 13893181639) (lf 13893181639)) (lf 13282160193960348811304) (lf 3375457)) (node (node (lf 31339370061861) (lf 819741997895434270) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523156041) (lf 1004392886386851854) (lf 44535523156041) (lf 44535523156041)) (lf 7584211053) (lf 918823944382414872))) (node (node (node (lf 22541666230281) (lf 139651063988288) (lf 22541666230281) (lf 22541666230281)) (node (lf 11216124826914660876304) (lf 4295442476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973385289) (lf 8707908112678497615880) (lf 5973385289) (lf 5973385289)) (lf 8523849793)) (node (node (lf 88520417992841) (lf 1143993478645383184) (lf 88520417992841) (lf 88520417992841)) (node (lf 94905178124557991190806554) (lf 131948912050234) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942183) (lf 828759099197292592) (lf 942183) (lf 942183)) (lf 3162419)) (node (node (lf 10551960982613777367054) (lf 8855256894083166552088) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595131529) (lf 927853681746493516) (lf 128106595131529) (lf 128106595131529)) (lf 7449960491) (lf 3244397)) (node (node (lf 97318121808009) (lf 1008893184392560670) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192777) (lf 1004396186398179364) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367919587504) (lf 1008913529518686238))) (node (node (node (lf 110512261177481) (lf 1080977171206242382) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466533) (lf 1008916274136809516) (lf 1466533) (lf 1466533)) (node (lf 761883) (lf 765702099425329164) (lf 761883) (lf 761883)) (lf 3293443)) (node (node (lf 46730922074117) (lf 79173159223312) (lf 46730922074117) (lf 46730922074117)) (node (lf 17114325151) (lf 1144037459110920250) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 6789167521225479897124) (lf 7852597349) (lf 7852597349)) (lf 3178821)) (node (node (lf 319523) (lf 8855337958876459368472) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 9372026966613175435342) (lf 15772278987) (lf 15772278987)) (lf 62129722466349) (lf 3187075)) (node (node (lf 10994736873683535806474) (lf 954849990743326750) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 132506252353741) (lf 1004410480854859824) (lf 132506252353741) (lf 132506252353741)) (lf 2007283) (lf 4295327779))))) (node (node (node (node (node (lf 155655) (lf 123158389325868) (lf 155655) (lf 155655)) (node (lf 59926672416811) (lf 9372026940224896368670) (lf 59926672416811) (lf 59926672416811)) (node (lf 132506252353681) (lf 1004407182856798264) (lf 132506252353681) (lf 132506252353681)) (lf 8523800631)) (node (node (lf 7379454317793767399558) (lf 1008922877850550356) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1515669) (lf 1080976068271767596) (lf 1515669) (lf 1515669)) (node (lf 104576584825608356753915930) (lf 792726996127137804) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211529)) (node (node (lf 14295408787) (lf 7822338300747308433424) (lf 14295408787) (lf 14295408787)) (node (lf 4362543153) (lf 927851479636181056) (lf 4362543153) (lf 4362543153)) (node (lf 7852564517) (lf 8707655926492527198244) (lf 7852564517) (lf 7852564517)) (lf 3424585)) (node (node (lf 1400995) (lf 9371864807339775852568) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 1080980467123880020) (lf 59928551661581) (lf 59928551661581)) (lf 1080994218402152652) (lf 3506557))) (node (node (node (lf 872488965) (lf 112163272884282) (lf 872488965) (lf 872488965)) (node (lf 16040583345) (lf 900812289283194920) (lf 16040583345) (lf 16040583345)) (node (lf 9002984002601856041108) (lf 7231763262812585050120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 135256306679992)) (node (node (lf 81000834017446539126980612) (lf 684626312492679184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135801968418983) (lf 1008906378532044854) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 936856480001851404) (lf 8389369941) (lf 8389369941)) (lf 3293461)) (node (node (lf 13745439023113) (lf 1080943083728535568) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289221) (lf 1144027563506122816) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 7674728336952530599984) (lf 16040927463) (lf 16040927463)) (lf 3473749)) (node (node (lf 12282290311) (lf 9371702681051725103134) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929465414) (lf 1004417075240370184) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192058063) (lf 1008913528579162128))) (node (node (node (lf 2617319431) (lf 123156241842240) (lf 2617319431) (lf 2617319431)) (node (lf 26941055115281) (lf 9371873823335123632168) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023635) (lf 8781442887394336833544) (lf 2023635) (lf 2023635)) (lf 8523735103)) (node (node (lf 13892837519) (lf 8264898028930557345808) (lf 13892837519) (lf 13892837519)) (node (lf 1515703) (lf 8855446061760190873654) (lf 1515703) (lf 1515703)) (node (lf 1843297) (lf 765703206855852070) (lf 1843297) (lf 1843297)) (lf 3309861)) (node (node (lf 1269899) (lf 819738698689380376) (lf 1269899) (lf 1269899)) (node (lf 40136939708425) (lf 8855365006862502707272) (lf 40136939708425) (lf 40136939708425)) (lf 15638257833) (lf 3514795)) (node (node (lf 31339370061833) (lf 9371765731446508404766) (lf 31339370061833) (lf 31339370061833)) (node (lf 62127843434569) (lf 1004407180038225934) (lf 62127843434569) (lf 62127843434569)) (lf 7584194665) (lf 1080971123154092056))) (node (node (node (lf 79791760605864921497911300) (lf 1080973872671359048) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132503030800529) (lf 131948912001068) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101272277) (lf 91270202834956) (lf 15101272277) (lf 15101272277)) (lf 8389533761)) (node (node (lf 114909770817673) (lf 79169132642320) (lf 114909770817673) (lf 114909770817673)) (node (lf 35738356211743) (lf 109959484866618) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925349) (lf 1071953479075741744) (lf 1925349) (lf 1925349)) (lf 3211577)) (node (node (lf 8191210140627843104910) (lf 83571205685272) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262138234951729288) (lf 9371900864724097204300) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091) (lf 3375473)) (node (node (lf 128104984289417) (lf 8265042151815214858270) (lf 128104984289417) (lf 128104984289417)) (node (lf 123709085573325) (lf 1004417077119418404) (lf 123709085573325) (lf 123709085573325)) (lf 7852679219) (lf 1144021518340046878)))) (node (node (node (node (lf 1106053) (lf 13087244332) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 918826688060948520) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 1004410481794383934) (lf 1745107) (lf 1745107)) (lf 2089207)) (node (node (lf 2885787659) (lf 1080987068958376032) (lf 2885787659) (lf 2885787659)) (node (lf 2007189) (lf 113258019799084) (lf 2007189) (lf 2007189)) (node (lf 1827019) (lf 828759092217905164) (lf 1827019) (lf 1827019)) (lf 3244301)) (node (node (lf 1745045) (lf 7822347307946563190800) (lf 1745045) (lf 1745045)) (node (lf 1614019) (lf 109959484866624) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 7010591501604692099110) (lf 15638241477) (lf 15638241477)) (lf 3375437)) (node (node (lf 10773348921001831055364) (lf 954846692208443416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827939109294114947084) (lf 9372026976508780085344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307833233612) (lf 3473791))) (node (node (node (lf 2483134469) (lf 131954482479162) (lf 2483134469) (lf 2483134469)) (node (lf 16040419495) (lf 1008898681950699560) (lf 16040419495) (lf 16040419495)) (node (lf 729111) (lf 792721504474628104) (lf 729111) (lf 729111)) (lf 134155989614776)) (node (node (lf 43432789811215) (lf 9371630615761105649680) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076626847213796245654) (lf 918834384642506806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843421) (lf 936836692953399310) (lf 1843421) (lf 1843421)) (lf 3490073)) (node (node (lf 10330573028832560988168) (lf 711652308303462424) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8412670170696942895236) (lf 1144030862041055296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 7674728341350577111096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473751)) (node (node (lf 26940786663461) (lf 918821190502809630) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644899552838074382) (lf 122606955347980) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16175194319) (lf 1080971122617221136))) (node (node (node (lf 13355786375) (lf 131948912074816) (lf 13355786375) (lf 13355786375)) (node (lf 62125695672337) (lf 1008898683830009896) (lf 62125695672337) (lf 62125695672337)) (node (lf 1826967) (lf 7674728314962298044424) (lf 1826967) (lf 1826967)) (lf 1148555360443678942)) (node (node (lf 26939175854093) (lf 79168729874448) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416524441) (lf 9372026953419035902006) (lf 12416524441) (lf 12416524441)) (node (lf 1013431976714764448) (lf 882798996190953514) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260711)) (node (node (lf 1319061) (lf 927825091356885016) (lf 1319061) (lf 1319061)) (node (lf 99135754527527676485877828) (lf 8855446071655795523656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16175145161) (lf 3228003)) (node (node (lf 92919941079177) (lf 1080950779504181278) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843434513) (lf 122606553661476) (lf 62127843434513) (lf 62127843434513)) (lf 132507192107241) (lf 107212987383838))) (node (node (node (lf 110512261111943) (lf 954875282128011340) (lf 110512261111943) (lf 110512261111943)) (node (lf 11289920815357227327522) (lf 112155286831148) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15101272265) (lf 101165807632396) (lf 15101272265) (lf 15101272265)) (lf 3162371)) (node (node (lf 936836693155233928) (lf 1143993478645497872) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 69823216705591) (lf 113258019799098) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892547) (lf 882806692772347960) (lf 1892547) (lf 1892547)) (lf 3211583)) (node (node (lf 10805829777) (lf 927825091357048856) (lf 10805829777) (lf 10805829777)) (node (lf 5302231115) (lf 9372026965513663807564) (lf 5302231115) (lf 5302231115)) (lf 16040943787) (lf 3178869)) (node (node (lf 8560118009301034123400) (lf 7822338308443889827870) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 132505178595529) (lf 1004399485335765034) (lf 132505178595529) (lf 132505178595529)) (lf 68727329415253) (lf 92369916002344)))) (node (node (node (node (lf 1138823) (lf 1008913531129298998) (lf 1138823) (lf 1138823)) (node (lf 11879669927) (lf 92367298592808) (lf 11879669927) (lf 11879669927)) (node (lf 64327135043605) (lf 1099000917376532542) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247)) (node (node (lf 11476787339) (lf 123158389555296) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 116556554731564) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056395) (lf 1098975073886666764) (lf 2056395) (lf 2056395)) (lf 3440913)) (node (node (lf 3691241495) (lf 9371873810140984098832) (lf 3691241495) (lf 3691241495)) (node (lf 46734412161093) (lf 1008918473160097856) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 8707655929791062081578) (lf 15906676901) (lf 15906676901)) (lf 3539277)) (node (node (lf 1026913085091496068) (lf 1080947481775046680) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062970472298815690) (lf 122606285029384) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 62129856897103) (lf 107212047859728))) (node (node (node (lf 10000343173) (lf 109962102112320) (lf 10000343173) (lf 10000343173)) (node (lf 12819161231) (lf 7822320299542938452008) (lf 12819161231) (lf 12819161231)) (node (lf 974871) (lf 7674584199774221926408) (lf 974871) (lf 974871)) (lf 8523833403)) (node (node (lf 113809185431691) (lf 7822131135164449013776) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737953558569) (lf 1080963973643763766) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 765699907515662356) (lf 794719) (lf 794719)) (lf 3440927)) (node (node (lf 7969822186296669536392) (lf 711652312329994264) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 6912811079) (lf 131949717749824) (lf 6912811079) (lf 6912811079)) (lf 13282160193960349040680) (lf 3440987)) (node (node (lf 31339370061863) (lf 86869740453918) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125265038) (lf 116011227922444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718439) (lf 107212584730648))) (node (node (node (lf 22541666164743) (lf 8322048064) (lf 22541666164743) (lf 22541666164743)) (node (lf 62126769446929) (lf 100059853537324) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798002143725928598) (lf 8707800026287440527368) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9408965512754617893054)) (node (node (lf 10035389090457605750796) (lf 1008885487811002384) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638576115755) (lf 113254932676666) (lf 34638576115755) (lf 34638576115755)) (node (lf 876645) (lf 1071950180540858410) (lf 876645) (lf 876645)) (lf 3260715)) (node (node (lf 10551960965571011592206) (lf 1143997876691894296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485861384) (lf 9372026963314640552008) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8855486620552901755048) (lf 3211625)) (node (node (lf 128104984289447) (lf 918821190502973470) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192781) (lf 122608298491966) (lf 62128917192781) (lf 62128917192781)) (lf 132507057856721) (lf 918841536971112478))) (node (node (node (lf 110512261111941) (lf 112161125793868) (lf 110512261111941) (lf 110512261111941)) (node (lf 16308953267) (lf 131948912050220) (lf 16308953267) (lf 16308953267)) (node (lf 14564270233) (lf 129753110380556) (lf 14564270233) (lf 14564270233)) (lf 3227907)) (node (node (lf 3422724115) (lf 954842291477413904) (lf 3422724115) (lf 3422724115)) (node (lf 12819292319) (lf 1144030862041055290) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 936856485370658884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961)) (node (node (lf 15100813457) (lf 83571205734424) (lf 15100813457) (lf 15100813457)) (node (lf 13893214411) (lf 1008919574550937678) (lf 13893214411) (lf 13893214411)) (lf 1941613) (lf 3252619)) (node (node (lf 58827831877675) (lf 9371864810638310735902) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556937) (lf 950363986791481392) (lf 123709085556937) (lf 123709085556937)) (lf 13724936101522781798484) (lf 1008913530189774888)))) (node (node (node (node (lf 1335435) (lf 10939269178) (lf 1335435) (lf 1335435)) (node (lf 12819243175) (lf 92363272175656) (lf 12819243175) (lf 12819243175)) (node (lf 134704470204565) (lf 882780298318807048) (lf 134704470204565) (lf 134704470204565)) (lf 16443580633)) (node (node (lf 42334217707533) (lf 131954482577520) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680295) (lf 131949717749804) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321749) (lf 882806686598234124) (lf 6510321749) (lf 6510321749)) (lf 3178773)) (node (node (lf 10671546515) (lf 9371900831738748370960) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115941660810297348) (lf 954876376337989696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 7231952435987167510576) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 88859811120682653817520134) (lf 756691602709479454) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028331806791) (lf 1004399483054063624) (lf 61028331806791) (lf 61028331806791)) (lf 140203907735787) (lf 918841536031588368))) (node (node (node (lf 13221666949) (lf 113260637044800) (lf 13221666949) (lf 13221666949)) (node (lf 1071953479747289230) (lf 8855355982071061905448) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1777863) (lf 7231916385199915925512) (lf 1777863) (lf 1777863)) (lf 8389566573)) (node (node (lf 13892722831) (lf 9371657637358869921808) (lf 13892722831) (lf 13892722831)) (node (lf 1405158271937331240) (lf 9371864823832450269238) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1843423) (lf 8707655917696434176020) (lf 1843423) (lf 1843423)) (lf 3178789)) (node (node (lf 2080595979) (lf 7822176175558769311768) (lf 2080595979) (lf 2080595979)) (node (lf 15503794375) (lf 8265060189303468556360) (lf 15503794375) (lf 15503794375)) (lf 13282160193960214593576) (lf 3408225)) (node (node (lf 26940786647049) (lf 7527091324072197799966) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412365) (lf 1004393985898496014) (lf 53331750412365) (lf 53331750412365)) (lf 62129856946225) (lf 918841536568459288))) (node (node (node (lf 40133852274697) (lf 918844286085726280) (lf 40133852274697) (lf 40133852274697)) (node (lf 11216124835161333661712) (lf 109955995090988) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5973385241) (lf 87970862497804) (lf 5973385241) (lf 5973385241)) (lf 8523751521)) (node (node (lf 114908697059465) (lf 819734301314039824) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564735) (lf 8322023482) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 882802294725836848) (lf 942187) (lf 942187)) (lf 3195187)) (node (node (lf 86441664369572064459407374) (lf 819738703387082776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107132035209) (lf 9371873843126332932172) (lf 128107132035209) (lf 128107132035209)) (lf 8255266859) (lf 3162479)) (node (node (lf 128104984289445) (lf 1080950779504230430) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750363153) (lf 1004399484933111844) (lf 53331750363153) (lf 53331750363153)) (lf 1085498367919390896) (lf 1080953531370700830))) (node (node (node (lf 6198790635083801870468) (lf 1080977173353726030) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466517) (lf 1080973869248479276) (lf 1466517) (lf 1466517)) (node (lf 680011) (lf 792723697592205324) (lf 680011) (lf 680011)) (lf 3318163)) (node (node (lf 1243006692703223812) (lf 1143993478645547024) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 139650796011678) (lf 131949717749818) (lf 139650796011678) (lf 139650796011678)) (node (lf 7047258149) (lf 7010528450110397169700) (lf 7047258149) (lf 7047258149)) (lf 3260741)) (node (node (lf 352291) (lf 900803496679899160) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 1144027563506499662) (lf 1679437) (lf 1679437)) (lf 68726792233005) (lf 3219847)) (node (node (lf 10994736881380117200906) (lf 8855446048566051340318) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085556881) (lf 1004417077924724784) (lf 123709085556881) (lf 123709085556881)) (lf 16443547861) (lf 10939269164))))))
set_option maxRecDepth 524288 in
private def p21012 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1240bd84d7033a135426d818d1aa2360a26bc17b0d921b2c3be877f0d7e1b4c0c684d71b05361e136818a9a8b10fc2208d449b0b089c62c4d83812207f2348c5250d2135f625584249aeb11d42aa862a9ac7002461b8217043230e462681b11af5358626d81a09ab70c2c1c383209aa3352c35f47018e761c026a4c08f011a30ec10d8c28989f35ac35f46dd82f606420e9c1d3035519d61048c208c47188c22b431f8616105c18f42798daa1ddc36181908033006413c4671801230dc317c20f184109b60048c3703f300bc61041e1811a033c05141cd8c42312a04bc053035500260f08097187600242ae8c5909b607e40e68c4b04fa31243388295189d00260fc81e103a2315413e8c490012148462c826d189d189e31384410c5d09b60fc81e1039a312c04b8c3b02fe358c0d6826d18820c046b082951a9207ea338c097187605fc145828d1856316c07b85e70dba19d2004c27d189207e40f081d118aa025c61d817f1ac60a2c1468c2b18b6179c27e86750ce21b443a581fd0012138a33ac1f903c2074462a84fd035a1d543b7853b0bea0d146a841e1850a025c61c8c3b02fe07e40d68c4b03c209f4624829703361b2c33a86df012e30ec0bf828b185603dc13885e71ab51a460bf86c90da20674337c00503f9078626e81f9012e30e461d817f035a1a4413e828b189230ac0f080f7000a19ba6a4c6d10ce21b9415f46919896352461c467998b208f461441e1812e30e461d817f1ac607e40d684db09ba148c0fe8c550da61b540f086750cf2312c36586e1052e1a440cc4d4d8aba3162337c2711a8e06622b7c66f0019025e0fc81ad04da31041428c4b012e0c04626828b051a09f46158c5b189203dc2f381810ade30e414b82710dbe19d43658d7d033515be1428c4b04da310404b83010456313204bc56f189a025c6ba4d49852e353204bcd6304da31046a48097184203c461480cf11a135260be856f189a0a146258d6303f206b41368c41046608c46148d810d9219c436c825b1a9216fa2b7c285189607e40d6856f0ce21b246c18d7b1871360e6c1822d184207e40e88c551ac609b46208c2901e2033c46c822f0b8631626c1c56f0ce21b241428c4b03f206b41368d7b1872074411785e08adf358c0fc81ad04da310436c856f0b76096a2b7c6d91b06358c136818314ee35242df856f040135260c18d489b07358c0fc81ad04da310404b8c211852033c12c4d819af601246268d7d033935fe339800c9aef05f40cd819d053e012462682311851358e1368c411aee358a6bec525046631626bdc17d0536066c0cc85250092316411a8c289ac70a2c6158d63005a30826bac22b1871358e1368c411aea358c6104d798616141420b83209ac70a2c6158d5b04da31041028c3b030615a40fc81ad04fa312407b858f06fe080404580970b1230a42dd80cf014a358c3468d510cea0d142a987570a7a31526b1c103014a1a8c3bb868e8dbb19c436e827083f309b4620818303f235e40cb8011184208141098d63187535e60fc826d188235de28b8d7598ae084c6104d738efa1b72358c12f0d071a0c35847758bee040c33fc67f0ee90cc618783309ae3149c2ab4d5f8dfe1d943b94c4f847231320fcc27d18920a2c615828d18b630840168573189e0c2c28284171ade0c841bf81f9070e315c28b85690b1d07e66108573189e0a3462d828b185600b420b827d189203dc61d8d5f011e0a2c615827d189203dc1468c5b0bce06041428c4b04da310436886dd03f207f41388d610aba0a5c6268c59047230e26b7c5e70cf71bfc33d87730be935b63bf86da9ad71df43644d698cf21b326b3c55b03f535962b285670939358e6a48c5683f3023c10281f88d4f1b2c3bf86d284db1a9c136821f189909b63538d651ac609b26b2c17f1ab9358e6ae8d6185ae3532136c285189609b414a8d4c84db0a2c35381cb0ae6313c146827d1856316c20b8035189203dc13686dd1abf19c434f81029abb085c61d46a78d4e356e1468c5a84db03dc1364d59811e07fc2ac855d0ab6316462b8d578ba616226aac6dd0efa1b926a9c30f008214741964d51882a105c6278d4f861e010428e832e9a9315a410046a79a9230e233fc67f0d4d35266a48d4d84fa31226a5c77d0da135260be828b18560a1462580f70bce0a5c13886dd0ce21dbc6a48573189e141420b85f49a930a14625829702fa179c1458c2b01ee09c436f86750d9606b40ef8c550a46066a6a3c6cb0efe1b7a0ddc18103760a5c1b58691800e09c22c8c73b0d2111a623484b3084915ce0c180410a3a065a04dc573013608022c6c58d09ce164262ec69318a31e2c3594c2398a231741c38c229a8b12fc265864f092e0ec25fec76d0e112fee25f8bb788e2133a0b1c14302c515b62608d3a8ad72ff45fd845682972edc5dc8456829305240b5814b00490dae291819e86cb0dac21f8364828f15b42b5849c828b05140a380248a7f1e14392453d8a7e135429e409d829602726a1c7850e7d35061b7838a9a7f060c0c281ec9a7b130419e837707ca0eca69dc33d076d0fde25f83f7095a13323c8c12f0d771acc3c586a882731aec3a38790826704e4221813281330264100459d8a4215742ce4149823e05240b54d3985ce34d269bc14302c934d608b81588b7f316462b85bf1881142628085091909) (ReplayFast.packedGroup 6 0x66c364877d0d7e30840048c37035e083c26b400b800631040048c37187206bc0008c490032313414f817b00920664364877d0d7e19c426b4003803231340008c49001230dc0bd808b18b6141c2f3800b05ae30ec10d8217043a30a461c8c5900920a7c29281a10d921b2c3be877f0d7e1b7c138800301ee063c61581b1050e312a005c0011892022c62d85e7001230dc2838019189a05ec5d28ba7036a30ec0e28c39030a088c11081cd18b230a404881ff0daa1ddc370874f04de09cc14982950016312c271851f0a42074c62a805300a2187431141c5836a30ec0008c490116316c2f38009186e0064626817b053e09bc37187650d9e1b5c0eb8c29045231642ae85250389075e04880491ac207fa0dac0011892022c62d85e7001230dc00c8c4d02f6086c10b821d185230e462c829f009214941378d470341022e0048c37011606d427c850309fe315c62a85d903ae15a42c441d7811606d400c8c4d000231240048c3718760b5c0fc8c29044230e40fd829f0daa1ddc0eb41fb803231340008c4905ae002461b808b02f619d40fd41d789b205ec0eb41f9803231340008c4918760b5c0fc8c59001230dc04581b509fe31540bd809103fe1b5436986210eee1dfc62586cd0dde191c12d41f9811606d426a8019189a00046248009186e05ec10e8223045230ec61c8c2905ae0a7c024809103421a9c0ff408b8ab2136c0458c5903f2315c2898d56811700046248019189a073461c829f09b613842ac8009186e05ec2ae8c3b030e086c1368c2900920684365877f0ce60804045800d01ee0a3c61541cd842e088c6a68c3a836b00646268001189206d40e6829f052a30e4625822318b214843108c54839b006462680011892002461b817b04f2316410e8223045230ec61c8c2905ae148c024809118aa07fc36a87770d9a06640d881cc84f3137400c8c4d000231240048c3702f6149461c8217044230ec61482d7012207fc36a877703af1b8413741b5836a315c0fc81d718b107e600c8c4d000231240048c3702f608741118229187630e46148279053e012436a8d690341075e0da8c57003231340008c49001230dc0bd81f90efe1b4c13c8c3b0436085c6148c3900920a7c0d086cd0eee1d8c0eb427982f60b5c1058d6684b70064626800118920a546b1830318760b5c17a41f9836a315c00c8c4d0ec2075e32385bd0b3506d600c8c4d000231240048c3702f6144c0eb8c5504b630ec16b81b51872088c1108c59185202440ff86d30efe1d8432385c10b3506d600c8c4d000231240eb8c5504da002461b817b053e06d40fc819a84b7006462680011892002461b817b0436085c10e8569185230e462c858900920a7c0da85bb06d61b3432387770ec6166a0fccc4f031d075e2ec851304da006462680011892002461b817b0b1215a461d82d71842082413c8d58838b068400281fe8033002461b8019187619d40e240198032002461b8219045631040d78c38838b00640048c3702f6075c3bb86d5038a31040d78c39047208dc6c341d783ae1b0c0048c3702f607e20ebc019001230dc2838c5b04b631040de81d684b700640048c37043e30e40d881d78512312a00cc009186e05ec00c8c39043e08ac11c8237188230ec62c8c290406354436a87770d86135a00cc1d7003230ec0048c3709ae063435f8c290efa08f43488c5883af006461d80090cea30da00cc0011892002461b82190466310462c85251aee1b243be86bf0c5e135a000c009186e05ec13d8c4b000231040de825b00321afc3be86c903ae30e413f8c4d053630ec1188d8118510a6e13f8c4d03ae30e412d80190d7e1df413d8c4b001230dc0008c41037a1a440c6867884ff075c61c825b00321afc3be86d10d9209ec6258009186e000462081bd02f60a6c6bd819b033230ec26d866e83af075c626825b00321afc3be86d1001230dc0bd822b047208dc6c38c3a84b700043388c4083af09ec625800118820c0412d8c3b045a30a4610827b1896002461b8001188206f40eb425b84f6312c0008c410602002461b81bd04060064360877f0db6096c12c827f047630a40678c2084ff31042e28c5883af083c067801904b235b436040a98a26163a00cc27b1896002461b8001188206f426b40018002308400c8009186e0a0413f8c5b0d821b0c36285070efe1ddc3b287570eba1a3c3b980a918ae085431f85f309be16042de8d848153002461b85070002308401780191a92086461d820901520dfc2c685d30bb2075c62c852118a9075e2dd85d90a6e31520e2c2271a9a002461b817b044a360a00cc00104f6312c0048c370362087c61c400180323134000828104f6189a000c1ad04f6312c0048c3703ae30e414d800106060afa00cc6e504f6312c0048c37036230e40e28c550a5600646ae8c570bb2142c2ab8475054f0a043144019831217a4153801903551b966268009186e1b9461d867504f6312c1818a0c8dcb09ec6258d630d921df435f827f801230dc0bd828104fe316c61585070066063a000c17b0dca1ba43be87650d921b140cd819909aa00040c74d5d801230dc281827b189605ec0d88c39044230a46ae82171876156c04881fd0daa1ddc36181f983f206426aec009186e082c6ae4d839b0630a2348c55d0d21361e62c8c291aa315746c144d7801230dc0bd8d86831b)) (q (ReplayFast.packedGroup 6 0x284c53b8a1914da018c1a98a730f0229e21a9ca1914da127c50a84630986183c508812f09b61ab41e883c507021db45378a71087e0ccc38482950c5a0c542988352943311d42a7862d142f183c50aca7b0cb629e2509c66514f1283e08989ac884b11ac212475d8eba04b2212c4b3081e043c21248c18b1a15e467a47eb94ea29e432d866514f629dc53c84a3056a252c04888c111a201745078a6d07be1faa507c94b0122017415a87eb0b37130c2cd48c18c1e130c4608a7909460ad44a580910ffe200c5088a0f14da018c26d83bb07a20f141c08a6f14e20d0425a83770b560e5c1ca864f0a2a0c02508c113022a26b404c8a56941f183c2a78a0d85121892505c3f5080229c45378335062e0d424cec4b502a524ee0ab84830751234e19e83f106d110963018424918329e4251894b012210f421f847514da018c32d866514f629dc1c082b50fd70b1c3f4ca570f1f045426dc463096e04bc26d804887030eec1e883c514de0e04538409989860bec04c47898c1e1e0e32d8a7a8f0311ac3ff88030cb6199453d8a770c1e18a431685fb03311dce33786b48ed7183c04447638c1e196453d475d822a295a38ac7470e291d3e2f686268a5b12fc2964745866a3504395c351036b06d438847258c1e0b4c38fc6290c5a17f40cc46fb897a044c0ac46f9878a1b42377c0630f211bb63bd87068dd30c24373c68d025d1b9608a86e388ca04ba370c06311a51b4e2d786d28dbf184c166862c8db70b4c31346d7898616ac3278451017e14da00cc4c505f60062369c4c5018e34ea20dc40d08351b4619a83548d9f184c16686288d9b183c31446cb94de0c5c53946c987ae0f741e58a6f14da34f4538467d801a1cec33e46c3822604b2360c4050bc11af625e82f31a69166e1dd83cd07b229c42cd8a6e86d70cf41b5469d8df61a7235dc4d90d2d1abe3c587188d4f094c12888d88d2302440438c3d00ba01844a6468d89b21bda019c40f006519e63b6876a8adb110c22a862885570fbc2b642a98552115415546758686020a339c11d058a042409a4671828a054a234c40f08d119be3c286ec8c5f103418b84188c4716cc2ff406b80d604ca30ec78b0e5610e22ffc6150c3213da2f9c4bf080611bc26645e98f1e174e3b6871e8b8710041cb45bf80be04ba2cdc5ab067a0ddc1d84581880e134229bc3f5076d14b625683fd0999147e21a812a8a07017c09544ff862e33da27cc46107be1322270c40f1af9137e37d86bc89b71d0426cc77b0d551356308860d09ed02460488a0c8963041c01240918122286432e8a1681230244506438186ee0dae2d583b0853f0454176829e84b7096c359429f88c612dc0a0829f02b10c0631d863909ed0bd620986390bd50b5e20784b108490afe2078424852b12d41f5837707290a4e08b81d283f3142c2c4409982420a52048c0910c1e02640fc862509860afc32782930baa285c3348a1302ee134a15fc60f013207e431287e90fd618e40cc8090854705dc26741f988e207e214fc6bb02590a6e08981d2852b05bc69b42938526267430780910113130c17e85ad0ca9021e043800f01110a4e460860f01321fa43f582931276044c14a86391416285c17181d30d661e2c379829f04ae28543348a1308e218940ccc54903310a5646082931276285c089860f0986194432782df05360a54359878b0de60a7e04c8309056a19a4314847114250a6e12b85ad14290a560e98a0a852711e4307809905a618a213fc53104f30ad431640918122285a139c5b30b6e13da137c59f04db17f430084f684bf167c2d284f684bb11e409a425b8f161cf2035c06b00e205120c8c479032108d60ba81fa843b1d143a386f883ff11d42a7862c814f1e2c3c440998132180c5084099814e283404c81fe839b12fc0e641ff942607ee25f84af176d029e50680a7133a05c40fcc0991425075e3c28782814f075c49d8175014e284a0ebc4bd02a2283420685ed08be044c505814103a61acc35a878b0f0a1c8c3c08735142e129c31a84190c82121c18a857706da0e041cc8a0e83a712f4171814102b1073625784ce838b1c940dac7850e09066e6a187828333183c261854109ee18ec2cf864e8323047409a4147815e0362067c40f0bfe051c27b40a7941a02663348a16812f1acc3c586f28123199c50a408b8c1e014e301846b0c51012623184c8806712c419184228033186c328400989fa14da001c1850a5a025a000c009186e000c620862f0001002e3a386ae8003000c6208019189a00046248009186e002c6258295037a0c0426b86c10efe1b9c15f400b801600046248009186e05ec1448c5b0a0e179c1438c2b006603dc0c882731ae61afa005c019189a000462482d71876002c117822d000603c46208009186e30841078c29019e01240d681bd1896070462a852b00a616fc017808b04be1b6c3bf868d03c1022e00c8c4d00060c146204053989a000462482d71876061c5d385690132080400b81ab054605ac45882e311a101260018c411842002461b820f09ae000c6208019189a000462482d71876002c1168c291842033c0468009186e00bc107822f18b21b04361877f0eee1b6c347825d014e16ec2df85c306fe15a462a850b0b15002e00c8c4d0002312416b8c3b000631040048c3702f630e414f81af001630a411a8c590a4a) (q (ReplayFast.packedGroup 6 0x1fac1aa40ab862a0c5c53680a58aaa0d9202cc049035a252c40087fd02de05dc4d68a750226118c05580e301ce03ac2128a7300b2127c35584db0e7a1cfc3a082b518a21abc29f86ed09b204ac07d80fd014a29bc0ca80b114da0c5c61f8c1f184e0e4c1a840b194de06b440087fd068a10141f884750aaa0d9c53b8a7108a20ccc1b7862b0e4a0e9c2f680b30162165c20c858d0ade0c6461187550a75029606588010ffa0dfc1fd83eb14da29c419a8725016602c42b7868b0db2029412c8c1c827b15dc2ee40599296118c02488010ffa29cc24f86ab0e7a1cfc3a0853f09b20a745378195027a29b402c805b062e106c09480fb05a2347c65981e1193d04f63578c51081a252c08984bd019601240d688010ffa0d1420283f108ea15541b38a7714e20ccc1b787250c3a0e9c02280b100ce106c20e812d06320c6c2f2813c832b0124168819503e215542878328832b06540c98330853b1004509413d8b2e16642ca84e30c161c6414e867d027a1bea055c347084a02aa083c395020e0dec01240ab929605dc53a846302de26b4089804910021ff4539840d093e1aac39e87410dda136409580fb01fa02ac537800101ba01cc03e80e5065629b418b83511a4e329c65a8393867207860f0808d0cee1a3a055c16f135a12f406581ad06fe12d405580dd00fa297453c81410c6a1b7c1b6839507260e5a055c4d718421b1c2c880aa868f05dc53a816f135a01241a3855104ce1cd43a9c42514e51cd602a894b08c6012424f86ab0e7a1cfc62886af0a7e1cd409f8a6d14de0c5c20d812905a234bc6a981f0868f05dc53a816f135a29dc212894b08c60124539849f0d561cf439f8c510d5e14fc39a8a6d027e29bc18b841b02520b4469783290a2a34c42bc8a78827f252c39a8a6d00b6016402a8113019601241bf813f08360c541a3829514e21c94056826101e104fe4a58113009220043fe812901f60b4465080ab0d1e19dc09f808d02ad1cd602a894b0226032c02481ad10021ff41a284750aaa234c1b4836514e20ccc18a8725083602c40598067805203ec03387350d0d1d4619e83608e9b12ac267474b85761e3a3a3c3b50b561e0a1c9ca6d062a00ec28a8351065a0ccc19a8393076629c239dc0370076108a027c04f08ad1ce653c866514e91cde1e0857907120e9c357870e819f17ec0674725897224ea353c4790e490526262814886d70fbc1b54649848a1a9a29bc4c10a6d13e625b84f8854712fc15142718a02356a0adc4bd02b506760c0827082fb05f40ce41a182fa06820fec17f03f90c76185831c86430c2c19043a989720ea220ec40d08391066206841882bf12f40af4157897a055a0aec4bd02b90ebe25d8648875b12e41d743ab89720eb21d3c4b9074d063e25c83aa82f705ec0c7418b82f6062a384c7470e111a6e3a3869a8cef1ddc33b46a38eee1a8a386c77f0e191cd63bf8d7e8e271dfc3b846a18efe1a82388c76d0e251a663b686988d031dec34046d38f0a1b4a378c7850e211b7e3c586de8dd71e2c37543758de20dd2399c6f10eb51a2639d86888c171d9430547318eca1e52352c7650d491cb63be872c8adf1df42b7472f8efa1d7a305c7790c15138e3a884e28e5b1d2c27147198ea6138a386c74d09c5121e39b84868e131ce424346df8e66121a369c735090d10e639784388d971cc421c46818e5a10e21bac70d06e90036340800c8cef19dc006419f82fa067a359c11702b312f40ac46ab88c6132625b84c88d2312f469c465788f21b7a32ac3ef0da5064616681908ca700d46bc45eb82fe35420b1c4c502c50ca61878328865f0c3c1974413882617aa0cbc183032d06ae0c281aa89a312fc26844cf897e133a266c4bf099910a620784288847103c2114427881e109a195c30f06550cb6187832c876713041d944d3897e134a100c18704010ed626083b4876313041d843b789820eda1dcc4c10771194626186568c9f130c32746218986194a0b4c4c502d116f62628d3682cb13140b24167898a059a2c0c4c30ca10fde261865485eb185417a409b830e026a0e4c46f07ed01260e48048884312bc25f81770b01072625784bf1296024423882a3099e13344688171077601744d684bd084217cc29683f314da29bc5388465066a0dbc05783a90e321e2c38186930d520d5406c81c9141d10864a584af097e11c42678171135a044c04882a311a201742668a7704d209543598a6d010e14cc6218421056a0aec52b86130c5214342ab84ed0a4e162462385bd1889108604884af097e11c415188d114ee09544a5805d04d213342678171135a044c3598087173a29b42998c4308ca0eec50786910d561ab4310877b0eda1a5c38480d906ae02bc18a8a7108420f9c36546b3897a0eec1f68a71015e0364349878b0d66055c0a08a5c941f05c4507812e942300ec1ca47eb8a62189a1a9c4750a9e18aa024c7eb14ea252c04883531426012415d8a1114ad1c1e31d86390b4a06641368626809329d4509894b0122234402e8a1914da021c1ef8c31174205e450b8a1914da118c25b87ff1006285426d8049086a04543a08a570ef61c1c1aa85310c4e18042fe8a790cb629ec17d825f0ca928562518a789427284c53b416b898a05aa1a9ca7501220d4c15d8a57142629dc508ca790cb629ec1c0c613098616b417c865486a7) (ReplayFast.packedGroup 6 0x7ec05e43678dda0d5214ac6ed06a107a61ab8355082e147a019c03314f10296090861b05f60ab2019c753094e252c1b38a6d08ca07a401983bb009215440528a7509920dec1e9873f0c4e12d429f85ed0c5e29ba052c1e900921544206894b06ce29b423280330776016446884cb07e605c414a8a71135a181425c8335015e044c05243d383d201242a884a712960d9c536846500660eec3ff880309920dec39f86270a7e075c2f68419062a0c5c2fe860114de297432d863514f61904307825f0aee193c1bec49707310cae024855308ea0caa1b3ca7908ea07a4019840314ea01242a9832b8f120a5214ec61b05f619420f4c0bd02e20a7453c8033017a29dc4d6832b14e20f9c537858d0af212a432c8a7b0c1e1d4c537894b14da119402c88d100be00cc26583bb0092105418b82950a62153405983290bda314c0f486288657252c089829d14da119402c88d100be29e401980bd099629dc1dd8335015e01dc3b186ed09b20d5413f812e853b01242aa8033017a29e453b84cb0ec60a7216bc5810c9e0b7c2c9815d031e0a8e2e986b8853b0b44316429586f618b20f0c2f70635075630b8277082507161be85a1076100ce0378032820f12bc2f940b386ae071420c40a58d0201de35b871d0e4901be25780ce806729d453c84a312960164468803314de0f6405e80b314e611ac03b80490aa2128c4a5846300b223441ec84c90e7e1bc439e86af014a01bc3c4862c814b0164468804900aa02941b4831506660cf4538836f1a8203341d440b380921544251894b08c601644688a6f07b2132439f853f06f602cc53683170e9e1062059c05911a229bc1ec837b009215444a584750946118c264873f0a7e189c2f68419062a038c1b04033817a29d453c805911a200cc03ec3df14da166c3c1403380b205e405e807d14e629d453c84a31296234402487ff100600cc03bca6d00be1e04037c04912960ad416587e8806711ac25a8323016600cc03b806f020d01f653a8a79096a050c03e4193866a0ea203ec37b00921544251894b08c6132402c88d10ffe200c03e8a6d00be189c00085fd0c02196c53d860f04be1c7c2f0864f087e0754297830080fb01242a8873f0a7e128c262894b08c601f43c140eb80760caa05bc5130c5501f623a87ff1006183c31585ed08320c541b08445067e1804136830106f2127202cc059084202da02cc0b700b203ac5378a7707a629b41e08a71009211bc03e819281d702dc02c83bb095a13440bb80b6819f11c426640b794f2012402c8a7501d629dc13383bb0ffe200c06781e100da01cc03e8a6d078a0f445388a6f06ee12d414a8145072e03cc0a98585016e12c41974259896a19c20f0c04900b203ac53b8267077603d2075c3dd079629b4538807d03c1033e53a80590776012412c8a71054629dc2a8829d14da0f445378377019e03743a340cf94ea128c12c8a7100b201241518a770aa20a7453683d114de033c4a5846306ee01242a8829d04ce01641dd84b5052a0e5c2c28753062a012420a841b065e1ca4020868301d607c2151c6c907ba037453681e188ea064e2aa88d2819f130402c83bb00921ffc40180f903c229dc2a8829d14da0f445378377096a0a540c9839701ba01b4039858507660ed40a2832f087e0d0406782d683270ddc0248551053a099c07c805907761ffc40184b5052a0e5c2c28583032629cc23582d70bf613dc2d385e08327012420a832f03260b440f8429d80fa11d446941e180b21b241ee80e103c229b212cc05900920f141e58a6d14ee099c0f0c04900fa01641dd855508ea0b4412c81b5851a07c20cac7110e4d04ee1a78127836a0e2202cc05901bf11c4055c4af0545016653a8127129602ac0f0874109b2118c02c819500aa037c09d812a83c3285435541958ea60dec4a584630156012424f84c90e7e14fc20e841b0bda0c540ca8a6d062e0a74537419588ea15540f08366824f29d43a9894b024e04a423180ab093e13243a086ed142610145058a6c824f1d4c05580591296127c1bd81271862136c06f813b8222044c0b189ac824f252c231849f09921cf4628837b082a03e402c804900aa049c0ca813b028626b40ab80ad04c203b20cac05501560164024899d09a61544202826719e629b40ca834d19dd134e5378a77118229e21c9c6810f1a0eba055c05907f602aa196ca6d021f11bc26940ab865a016465d80ab021d0cb60558a7312960e4c02c80490ffe200c07c8129186a01b403984b30ce102c628c832c815729d405580b0827f15dc32040b189ae127c4a5846307260ad402c8049186a132403e873f0e8229b429f86ed09b2107409585ed086a02c2055ca75093e252c23180ab099102f639c8a768157012402a84d70e7e14fc20d80ab14de1cf43578c5100b202f409f89ac89af10541c980590092252c3ff880301f204a461a806d00e601f40a28a6d133a135a271c3770761135e537832b09fd0fee25784d0821f043c53943a789060ea2077c1c506a102f639e873f0d5e14fc20d8315015602945378a6d096a0a541ca80bd01de29c41b680ad07510e4e02c804905a233c21bdc2d100910d1e33e87188637068c158431986de0e9a12cc07d0aaa0da40f0c4510c5503ae024894b056a0b2c3ae40e388a218b205ec333066a29c405e8377076502ce19180a48163)))) (q (q (ReplayFast.packedGroup 6 0x39e13e838281a3011422684c3097e131421e893b11aa05e40a782ff142601142478489036206f411c822b054a039c212835d0ad61e144a580d117ea0af42f540d189820c1c1228c0d01a2302a46ac0450986049446a81b1037a013411c822b029e0a940b985eb04a2091446e865d11b517ae5d98bf317962f7c6008bef005a03dc10485eb01fe1a8c36a48d5889e10f414581e3026d1ff60a086fa83c714440f181d98072065a026c1d900991a1e1408383889a130c22784c50ff901160228bb906062ed2022c0450387070c5fc81e7860e301a0e1c30506062fd2068c3a11509011625f844f098a10f402281790b2204dc247844d091210f40e1862d0c52180c50581e706ba0a3460889d3072a303c5f180d118260e0c10a88d483871134227843d03850116226844f087a032c0728a0f005e01140e1c6c700cb0a9c1564045941e113421e8c071746070c02286291746301c140828f18062f3407b812900ca03fc3508686941f283c226843d14270a343144a0f97c60c0c5f045d98bb21622249c4930912054c143828f089a10f43144a0b83ce176c13449d38bb209a24e3cb930cc62e320e3c1ad179e06bc0e08bd1009a2f620dec9c7037a2f7c0e18b9e837b071c0de8b98938f2fd45f081bf17411b7636e82a117ad1b765e881af179d028e05186dc937721744d6c8590cb621224d3c4c3098a208442e82f10fa5267e4ed831713a9252e4a5899f037a2ffc1c28bb2933f2ed41c28c0a92972eb41c28be68ad7112c226844f087a2f942b581bd18111c260578bba8d8f130c26286c70e1223443ffc7ff13c51c2636384c3098a26f455d852b85e22a920dbc44d089e0acc13d82b0836306dc5fa8bdf03622fa20dbc1b717b606f45f541b7836e06bc5f0404d8a5601340d541b98e1206bc0dc8b988e132e6c0df8bda8ac323fc32d88f88abf157c2b087090c8124ee226843d0c591b1e26286c705d60ba417289ba8d8f130c26286c715560b8c4e346c78986131417082e713a5028e05186c68b2312fc262810902f1028e2c880a28f2b130c26287950986131449d89a105e228d249dc4c3098a0b8c17289a691a71134261844f098a0bfc11b82ae91a30bcc17789c89183130c25f8a4f0cba2942401ca33146a196c51748019466199451747ff85da2b823fec2ff043e0aba3f5c66b0cc2199c5c8419f808e067a3f4c7e9044a087c5df47e9978e06361108bec800b00146008239047a2fa40c68bc2800b15742f581fd1786001411b817d17d11e5650f899f05d628920bec52502f919de16186768f1f1cf4364478d8c5a18a42a0826c8d93116c364478b88f218b22d3c5a706820ec21aec35d0a1e00ec197419588ba0652289c50b0a2618923c4c54d0c551e160738394810b042c2114037806e02123c1c517032d1e0634e874884b7116c12d477f87ce13323bec18f0ef711ec264447f8d72174c35b84bd015e0cd4340847f07511de62ff83f680e702d405c802480db01cc03680248c47160431186208edb0f7c3b647778ee60b623b8c0bb02cd134625683ff09a11ce639c815e832b129418b81948e131c243c3476d80be136a1c9c335072504b608a812c88370c5c20d476587e613423b1c33d07de0da2394c62708a218041b4872906c11d7e2d584e284b7096c36446e180ba1b823aec4750a9e0d82383c60f0b021c1c1fb40f1880203c23adc1d70d691d4e02e80d88e9b031c1dc47478b5e178239cc2a307551cd62d7873387d20ed2394c03b06611c9e189849c8e3f16b41fb400d8e660032388c06101b11b662f6862e8d93127c26446b38b560ec2347c54d0c4d149e29383008a1b16041fb86cd0c5a18ec31c85270a1a13da345c3010c9d19de0d181ea865702bc195818e88e7155431641cd8aaa02420bac0af02ad01260a08048817b01743a54033817a00cc23981cd006605d405e46718b6a16c427b460b8c9e16042c982df0c160eaa0c9c0af0325065620c81950721185e31a86de8c171c8426f815a8bf73144357837b86f6055a2f2cc5102b5168628c83288b370cf41d8459782e601ec099459586de1b7a16ac47905aa13fc2b7c455026914ee057815a817b02f453a80330ffe200c53c865b0d4e29ea28fc335063113fe23c855105aa18b2061c32f0a2a0e5a060c0c10186009226bc60f0c59134e307871e80f301e409944b18c1e193a22cc43f08a604da1bac375001910762a684f687f71474198437b886a0ea2087c109021d0cb617681410d650cae241815682cb158c2c5410f85a604ca03ec04d03d5016617d816480930bc437d403394f201240878a77077600cc02c83fb14e9016602c807d11a1043e1dd803300b223441f183e1065a29d2024c0331296012422c845f08c629cc3a68a74809301243a940ef89b201da024ca7906f60cac25380330962043c5368049095e13441fe83f314de29c418b833501de1062024ca7906f6043c5368049135a050c25884a7006629d4264873f0a7e106420e831701f22674537410f8066043a024c033009207ec53a4049894e0cac264873d18a2252c08984a709b60ad402487ff1006154432d8a5d0c4e29ec0a085fd0c02183c12f86fb05be0fda258c049088b17b41e9c55107a50cae019805911a2252c02f8a6d021f043c1958a7487a70b44313410f8806043a1b3c335015e0d9c03b437b8066) (ReplayFast.packedGroup 6 0x51205ac77305b5009607980f5016a012c01246dd8226045c4af40c381860e5236ac72d0edd1b1e2838a53048a2a7a2f5c5eb02b51afe20080f28a77192429d8507119106e60a081b88d7717642d583f3091612341d884510c9d147e1de851e8d47068c30d82f905610c8e1918084852b0a543a045e58bca1bca2fdc4050bc5035e1b780af01ae17ec349452b866a0a8a179c2f30a550a8e057836f0545185e28a8328871f0f6c04f8617071d174623785d08c4316bc1da42a382ba0a8c3104433815e0dbc25484bd02820b8c31a815b08621ad421986d28d0f1d6c196462187860ea20c9c3d506de064a270c5790afa236a233c46709c118661ea80da8c2f035c34e87168c2b1a4c06b43618a2a142c1b0438f87b6027c2be838e8bd7317406b45d98b560fcc3b28d45099910c625e84308a1b186c327443186de02bc1e1850d02ae10c436986b48ba30fb426645c38c6618d4570434986de107a033c34900cd0c661b786af0dbe10c418c45bd8b7a2b6c1758afc8b7b0b8c1788b348b2324fc03088a8890f1744327447b8d02121a16ec6bb01b105fe0bf818105b90e462be824f013e32521c6c38d08f60e422c3c11302e911a630d83f6887b10f424e42d786de0b5a167c4bd059d10a6259846908510d0e1a183b88adf16bc05f83b480fb07c403e8080883b15fc04f838e87df0fbc20e456b83520c02214cd530851094e12982571195157617382e3155514ee324824b0121149638687608a1b0dbc057815705460ea2283c253049a0242249c9b9152202bc46e448f8622104422b42198432085c1584449992e105c63043a19a4232c41d08d24826b10ec2248134891311042b74477891a126c0a9446d83120614157444b8b5a193a20fc40d094a1b4a20ec5af0b350b3e0a0861685930be430d811d05920c6a03cc2cf00f105a609082f702d10ede05f85b9076d106e09082f70b790e0e252841a86d703a4505436385d22342153c4b50b8508c626182308147146405142a5895a1dfa150c4710d990166090805884e3130c1b54031806209c2068c46701a1098630c86150602097c31041d398a212f431a81d3028210cc36f425b86de12a439b423188220c4423c860f08ad086e4228669111507f60b781430ee1079e1878313096a10041ca41c782120642042c4b30109070e0ee81968383015407641bf880a06da0dec4c308220c440bec61b02f906e6178853a810b11b404241b7861e0c4403d847706c506ce1fa81b186260c4435941a1861e0c443ae40e789ee039c332866b10b106360a08164831711e420883110c2605f608e845682cb096c0ac414b82420ac2073c4f71092199c44b40e182ca161c2b2864e81bb0fbc3a840d18956108a051c41f065d023e2a3841c811b11c4307850c809b16a42d184f6808b068c157402f865e0e52002c045000a0134068804d005e001402281c3014609f4469404d808a112c226844f087a01345d482250442052c0db86c6809b124c0178005098212fc22784c5087a013407081790b220894110821b026e06dc02586c701922fc40088209041a2f8c60981dd0f0501360178005008a2f140268303178d013602680e7177900be0028045011a00bc5dd8bd717aa08941838bd2805f023400280450896113425f844f098a10f401780dd01c205e42c88225043608a43f48125180e052c5e68bf1182a1494016808f0aba07f436a8d690d4603fc003817d056e068206ec02f011a0014022844d087a06c45e3402f811a0014022802f01a32f141838bc2805f03440178bf881a3079c017c44d087a0a9c4694005808a0014142802f178e2ef45d486c7178e0b0c3ca808d048a08245e18bc1042e06da046c4c3098a0372017c285000a130c262802f05860b1404680d101bb03744dc82e314d5037617582e5135503460028285005e0b0c162808d0f2a09140db822d04422fbc5d9820917bd0236225844d097e113c262843d17ae052c5f180dd02f22e8c07080d1011a2fe2017c285000a112c226844f087a00bc06e86c702962f8c5d182d101a20244104820f17e2086c5fc40d1837e06cc0c68bf8805f00143638bd6800b0a140228005005e08945de402f808a001416f802f17522eec0688b95009a062c04881b30fd1062e25f84c5059e09840bc404d841208645e0402f808a0894002c4c3098a028c0028bab175206f45d9400581460a84017804d17a62f0c06e8b9f000a06cc11b8be8800b062c35f8d6b1a9608c40028bee809b130c26281b9054a07040df81af17922e540268bbe83730b7c1c181bf03721b740e38b968373037411b81b88707130c26282a581220b0c17f42a1898613145e78bbd17be06f60de82fe81bb12fc262813101ba05e20dec4bf098a0a8416182c5012205e406e81b88147028c0de8bbd17be08141188bdc837b083c1048bc304622fba051cba917662eb41018231175d02361078090808b0114249808d0986131416382fe811b112c22684bf089e131421e828505120b4c163862502f21b1c065814b182e2f8c0468507005e028c226843d041e082410a8bf917e2304c2b485130bb1039654d86631545034625f84c5026203940bc404d85420132022c493008a131426180d1054a0bfc226844f034606f415742a589862304331866914a906f6226843d054d034602280d1089a10f40d8c6870c51)) (q (ReplayFast.packedGroup 6 0x80210dc3bb02c9068e23c862882cf050c0b3415d8b5e0faa0adc15d02b610d421b8483090a0eb42f483ae82631cf40d14027804e13ec1c3834d0639042e30784fe81bb197401940c582820b8c0ad4065941e019406284790982032c28a80dd023a184c16684ff03fe1d741ef86c911aa103c042810b08ae0c9c33a813681bb01945078515064a031423c8365065a1ad429f821b0eba0c8c2a788d501ba1d8c18a81310e9e157a10dc3df0d92109446a40c580ca032c39e8c51141e09c40a0832d085a0c6c307842f037a0474166821b018906f655b86651571031623c81bd059a04743078377096a16e416482f90a1a031415886390c7604240d4813709ee020c01d83990c02142c31540c5818a0d0a217c60f0b561e141fb80ad05be056a18dca0f0e7a314413887490d3a0194196851506ca0c6c30982cd07be07fc3ae442d90220f9608e861308590c6e196814106ee14541f48365023a184c166831b05e21d6c0ad43659576196c55c431b84362c441bb83e90b5e0ed4056877b02b628d416f831a84e3283c032832504e20cfe56e866515bd09c630783770f0a09c427f80ad15a60f7c3a8432595c2196c56f421b9a7a0f9411d823d0561056630d85b905f20fda032ca0f00ca0eec1e683df07c6056433186690436183c23c88811276220c5a481ff0a9e04c41b4836508960cfc192421b879a2dfa0acc841107e2c8c0ac86a7164d056632d8b2480cb283c032821b02b219a4440893b11061a9a216c2cd08d90566216821b00ca283c21781590e7a1b242ae41598282183c62886eb065a05645588111059a0be41568b2504d618d416c442f8c1e0b7c59286650e3e2c8a216c21b15de086c3348ad68437019450780af085a10bc0a082e302b60fc41d4873d0d9219a42cd832304362224353893e8b3710945a6442f885a02bc507859b07e21cf436481a30cd20ea4217459b885a019430782df0cd219ac1fb85ad15fd10be573832315e910b605780650c1e283c23c865f028210bc1f8815b0e7a0ea421686c90b26193c212884510862c240dc82d30c5910be32f8141015e019430782df0b361b241fb8593085a055c21784c909461094596465f941e166c3648ad906462b7c5098ad28b370194307832b0e7906e62a5854506010196507806503721b242ae866316ea0c8c5bf8a131695157658f8323164a284c58341b9941e01940dc873d0e823144376855d02820cb40ac842f086a197c3318ac30cd6195c5be85310aa2153c523859b1695197e628832d164e2ac432f8657164614c42a8854f1456166c583455d80ca2b5c3318af0837306e417882e3164d06e656b82eb15e101960578a0f00ca1b240dc855d03460ea43ae832311ab2354331866917152356596865b165d1d7646a865b0cd22c422aec2f105c6109459741b980ca1b240578a0f0aba1d740d183a90cae06e42a783230a2a198c57b475d884a2bdc1758ad88abb1b24057855d03460ea40dc832315ee2b6432e8af483732ba432d88d4834705740ad842f0eb901960578a0f0e7a1d2462883f10d3a0b7c0328141065a06e417181571576044430982cd055a0ac40d18a350a2a28543bd8b1080cb1cf41f882df141e11e42ae811d0c260b3403247718d5e31443b84a1588f2153c140862a8e23094438847518e921a743bd8a1e8abb15741798ae0885b1ae43a885d3085a0eaa195c0af18a21abc1f882df07ee164c195477b80c203641238032864b0c941804745811e18b22afc45b0ef50e0e22e838283d311940f4455b8ab6157a23fc3c908fd02ce22e80b289d70ef43a2439589d60e52509c4a309f1284612780d8941f055426380cb02f10ea623083df015e0ea2505c5a304d90de61bc857481c710fc071478f879a252c3c744ed8cd6249a0c7c0af09da063a1d4c33507510d761ae803b065e1464315494b879a0fc249fcb870cd62cb249dcb7b0cd62c9246acb0f0cc62d62392c3cd015e118427c83350e7a0ea4357872491a716b425848d18aa218b2462c8c500be28da460c5b907d51fa64bb866512e9145628a8b3b0cca2ce228ac65f0cb62cda1a1c37706850afe28a82bf161914561ee85148e33017438c479587c602f2095c0630e95016e02d80fd02551c6615d812e8bdf17bc2f8871887e31abc62880af074f05740ad8435074d0cf61f8833c8e4f104439347858b561cca3c1c78311e20f8c586478387be0f7447d43eb817e0fac3bfc37707691df635286fe8ef7127c20c477384960944048473386ee1cca39ac3770e691dc6057832b865610d41d5476f80be00022cdc06106a90f961bb83e50b351d9602f8b5687531ae462885d30e7a1dec1d4476187d216bc2ef437b879a1284264873d18a21abc1bd475d88fa13221bdc36f015e0dea3adc0ad0c410fbe1bb83ee8ea31ae462885d30e7a1df2359c37707d21aca15fc3dd057d14561e58b06827304e40af442385861a8a130c2610b010cc60f38850857f0f1459140a38a2a0cc201fc03f014502c621180b1057d01e608480788e87045c173815c8e6f03b407a80ad07760ea22aec2eb0ab91c5e17182eb15d1141e283824514990cf619e83b68a6f02fc2d785368e1b2ff43a146df866a0ef41a844ed8e42137c0ab44eb8a2a1622035c4ed0b1100be25a899d026601ac24c807109d600ba035c06b1339051625a84991422) (q (ReplayFast.packedGroup 6 0xa3413e8d6b1ae6336466585e70375001e0148007199900a606682851985001e0668cc30ae606b401383450062331c0e581d11992334c2e4853d05161d5c3ac8cb70d421a240148129000d00c60668cc30ae606b40138345008e00c465b8029025201a4342803f04fa332a01fc0f7033d00c6066828b1985009e0668cc3006230b40688027035a072c0ed8cc7199a00f4667828b007e336465b812904fa332c07b8094807f010428e832f082a00fc1418cb7199600a409480f70202067c34f403d81a20334661802703be334c01884fb185a0d34015828b051a32dc66c80d3063d009e0668cc30ae6333c280802719a614440cb8c69007a0a341c38cb719b2034c3294027819a330c1458031185a03346618573199e140465b8c69004e15cc66780d3851a336420b827d1ade332a068c577029100c62bb8149019a330c0f18cd309f600e428d851d19b2333c634827d051600c2066c20b042a31a204ac2970339001e034800701fd00c665b8ccb082e35bc01840398072070a016c09501a200b41458041007203341028cb7199e30b4069828d19b2105c214855c819b025406880cd051a31ea066c09501a200b4020814918d217b406640d181a231a41018c6481a3083c1028cc2805b052428b8197035a0a3413e802d18f631b463485e7019a354c1fd8345082a16342dd855318ea13f406a853c819b31ec13e8c6d0bce060428b828b18be31c401a84170a0a35bc329831f0b1e0d1463d8c710a0a317c20b830b0ab2158c2b38c79019a0344213843f0b1a040c1d88c7307aa0ef41e88910820716ec20485d7073631d42ce85210a4903362b18c790ab215741ea8c730b1a175c63a85210a2900b60a4851705160a340cb8095040a336465b80cd0ac6335c0168415082e1cda066c5170b1d00b604a820504fa332c0a4828b196e336407b85e7030200b428b858d0b1e15640668d53199e0c2c2828d6f0ca60e140818cd10d3e175c396852119a503362dd81ad068a154c66984fd0a42035429c4095829233246358209198a145c04a858d0b1e16ec2b18ce7051a33a40668d530ae601041fd83450aa606b420a8ce304fa13f42908cdb0a72179c06ac7570e2617d2066c209198a0a2c65c802d051a33a466f84170966157404f86530dfe1a9413e810301ee336a04acc6b0412331428b828b02a616342c7856319ce0a346358209198a0a2c65c842919d202541fd827d19be336c20b85051ade157404f8652812b33a46358209198a0a2c21485bb1972003c020803919be30bc20b855d013e033406a8653195a338437e80950bae1cbc1cd859d19c5052638d81488e6f0fec66741ab882e00d40d5471b8e36084c1068cc88e3733541028ce4829331ac63b820718d1030606081488d1b1a3418443a78e361ad41d3447388ea184c165847282d302ec0b446eb866a0dbc39b46e5813e15fc1c646d5866a0f241d5441d86de1072365c7810e211abe17382ed15b919ee3078d748ceb11e416981368cbf0c2404b829a860f017c193830701b112160b684848aeb2b345548ab70cbe15d41718675138515d632f8ab70aea19d60b886748aeb19ec4718ab70c6a206440d89c3097a0504334865d158e2b3c23882350c1e10944ae8ac50536103425386b50cde075c36982db06da07cc33f8a1d05a21b3431685ed0c0217f42a3864109ee09cc18085770ae919fe08982bd0b3519ee32f8ab702ee19d63348ac68cbf2adc33481fb158d194623a862c8c63143c312436988ea0da20d7cd0b1a1e06bc68e41898312061415445f98af217322fbc2eb02260a8a24dc2fd018e194424b849b0772114c0b545e987a21b222e3c23110b916fe16f871e80b3050c02c453b8a7600cc2df8a31049e230a2dfc247049223ea066cc6b019a30ba0bec4c302f9013e08d804e812b02540a180c889cb083467d406b89ca01aa11fc185030e08fa2cdc05d08be1e443fe45918346115424140b387aa0c5c059458b866a0f2405787388583175428f419d858235540ce455f823a0ab22aec00b11ed145636a85f48017247432e8667123e246c2d6800a87fb144c2c541d3895e074a1d6c4af08e2074e0b884ce80171e943d1851f0962103c48e88e9091a0b7c005851508e22fec2ec80cf07fa135c4878907056a0dbc25483090de6074c0b888b68017103c17c87a30f4a147c12185dd0aee1784307891d096218c424688e10a2a11c42f983fd060e189426b8901120e17b4254864105a60b443c388a9075a002c372451f833218e425845158cd22462242c1190907042412ec2d304b908f6112823d0bc110de19a8465022612f4354868318a21abc37d851f09021914365443588e2183c312442f8b0a13da14ac461066a0f1414a84c881631cec058442d8c02142c31340098b8e0022207c60f07ed0d96282836487d714545988b350cb22cca1d6c3ad118a018c02e8900875b16444bd435986b20ca21b2c417063e357c2fc431d882e19ec18f41ab8bce03dc3ba40518cd22a62001c0030356014422b401798be0c746364011802e0044041410181ee04020cec5e70339067e14b819e8687126c0b5412d857204b2193c4650b7d0c9630286808277170409d4323828605aa18ec0f7082e179c080867f0bed0c6e080877d06410b2607b80fe833f35ac6b9819f09ba06720afc141022e0bb40af42718ae2) (ReplayFast.packedGroup 6 0x7f203cc17300f1024623888d080ef1b7c02a86ea804f30840758ca68017002c1d68026803f048430981e08017002c00f80dd136d002e00f802708e20244005852d00661974544400b803e024400586610065002e07f801f0976009c238800b12a62a1c08984ad03920a942668a7f151a0eec1ff8465066a236402f80af06ce01dc298862d0c0a11fc340848102e902460488033003e19743308a9e8123024400f80330cba067446d40918122007c013806f0066197433080c5151e0fcc54f40c5803e009c01986610cba12bc0cf8027153e17cc540409186fe007c013800b0122031401980270cc208d44a940c588e217cc201854f03fe12ac3944091804e024411a894c8123024400f802700de08d44a7803307e619844a9409187aa064c39084df0d3a00cc057801f004e11c400586610e861c4406280910376184c316855114cd06ee0138235128d06ae2328502833f0cd42fb419d8842009a098c2fb08d103be05783c9066a044c077832681ff08d4013404788ca017c1b3403d830a060c0f5401f807a00cc013847103a6007c02389b70cce26d2023c1550016009c15084710c1e18b429885ed006608d403780ab003e011c15283ed01fe04c4333895511b62a0402f80690c062a5a098c033004e11c415280ff00de0fb4055823500160a84307862d0a6217b446c895314fe017c03486031529011e0aa801f008e009c11a8471015601bc1dd860f001604c440588d912a62a3408980af06561a4c354830714fe072408082d7150d04c6013823508e202ac03783bb0016183c316866712aa236c547811304ae02bc19586930d520364183805d039a2a02023c80d0cce202200fc02708e202ac03782350016183c31684bf07e617542ed838103020b0400d801f019208fa01ec033004e11c40378235095e02ac0e989571372044c5518667154214b420183f3008e0c0c01e40ff950e199c54440e587b20592068c0af0752252c09840318c2215043164027804e00c201fc3171a3d009e0138033007e0344005880d101e189c2d6851e81a3009c019800b007e203440780d10c3e134a068c02701ca00cc01f819d0c1e002c0ff880d101e1054316878b087e25542fe860101fe097c29782f9034a0344048419d901a203c0058706832f0f7c0b240e5804e03920c0c01d0046048c24741498572040e34683268203183c23a81b90c5903fe300830104de12c207bc807100a1a9a06ac60f081e149c2c0402781ee009c0058805100e03542d6860f0a3e1e2a013c02707020352013c0f7004e035601f8032804f1dac4d98a650c6a16b440388050016183c258840f0a3e18b4019863b0c4e10fc23585ed152603fc253826d0d6a14bc0eb821f027a1902005c2b505a20244013860f00160404019803f0b5a0e04044871f08960b7c31c81030cd220144038a591366066408b82d301aa03fc35b8c5109b21bcc18482430ee6178446b840514fa018c37141038c1e02241c085ad056a2a6c407880d14b626dc0cc8117065a1adc26c810305a62552081c463019a04bc46d806304ca1b0454041018016299453480f78cd200ca005c0270c1e0b4423883ad046a12bc055803301ee199c00589491356299c46781130a5a16fc2f985d914c2297c2958a6280170ad411a8471015600cc2578091058e1094005892d135226c4458811505c2117c3b9868d0e31002e04882e301fe1adc62884d90de60c243248773001617cc46688a508be1b8408b812e81ff0a6c196894681ef02444aa8a6911b626dc171867f01cb109454b40d592aa19a44a840d3862e13aa068ca9b14b62a0454b849f02560eec1e283d1151e1d7c5444027806600c411a80d10cc219740188471056a2a7c4aa852d00de074c54483f3136e2a3c1758113004d0346068803108e20ad4551866715420eb44dc8235095e00f2068c031006603445518667020e2a82068c65d0cc2041c54f4031806200ca066c4630167045438c409587b202f2034c4a5016501462f28308807b255c08980331506055429684cd01560eec1f988dd008e124c182803c808f23745418a8b0a562a42020c3bb0bc100fe01f8a9b0cd62a7a01fc66700a100f602f82dd064d00e6184821d0d9100c607286690cba2a72015c48d096100a625084c8804f198454f86631536101c20188db150210dc19340178a16173c2c44007819a001c1068c65002e001c1068c71004e001c106820718d6147413e8573035a0a34145820d0072072c60d8c6f18f6317c6368c67052e04a407b819c804f001c10680cd007d005e003820d019a00fc066803d004e00ac2808007041a0a2c6378c5f02520a3413e8c7b18da105c00b80f70afe0c6a013c027000e08340148c1b03c60a3467c828b04fa32f40188cea807b001c1068c64804f001c10680cd007a009a01fc28518c900f61458c64804f001c1068c5f000e08340668c65000e08341468c7b082e09f401a802706960d341a28501000e08340688c1b18e631b40ee80e91ade021c19081250afe005a018c417006a14046b783210afe06aa013c00700520834145828d18be009c63d4029800e08340668c64804f00d4280802706ca0c74380857b09ba1d6429a4007800e00f46674027806a0c7a003c027068a0334661851d0ae606b40148ccd000e30b40f18039039e334c6648cc709f6172429185390eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x32a20fec2d30b2102262548088812b128404a40178ac6005a0d8c1b1000106ce0d9800083bb093c1c741db82de03ca02dc45f00b5073617582f283431b2c27c41819a3634241078c9881130f0c20e40238b72126a000c1cd00021f3c01180011041008e0448001004606040d0883503b60e0441741db897e062c3db847103b602ac3cb41db8c2602bc1e7825706561a4c06c805d00be1fb423988228343000432e8832830302240e68001030220cc32e8834830311c425f860f046a0602044c0890341073604483ad03430004416417d813e32aa068c0550529022600088210cd220ca042c5330da101fe0be86630cd2228a00fc1130b350076090842280330bec00c81210685000606881a1010a02240ed81cd10b2128c00087bb00460f34355873d18a20074409832d0fa61dac06881a109e213cc27a84ef09d2094a00ec2cb0d46007c08887d3028205d2000c7bb00460f3435587490d3a032c00a801d00fe1fc402e874b102600041c088510816095423a80d903ba02bc3e941db839a03440bec17d10b9073606881a1109106fe2c5864508fd04ee0a08586811306fc0d080d109e213cc27a84ef09d21e6c42e825b03420344424883d0942008c0e68839078a02143dd84b910b218d404487d302821aac39e8c5106321bec2c982df081d02260e6860f0112034442c883d004620e404287bb10a204ec2128844839b03440d084f109e613d427784e903fa094a0dfc1a101a226b20bec65b10b1058e0b780bb02c503260e68d0519fe08146414085819206fc0d080d1004621243cd80850fa6076c42c408590920f341878141022e0bb40b28085108903260df84790342034401184110622008400e88490f36204c08e817d031607742e389a70fa6032431b870904de019441e426f89420dbc1e684b9028202bc1d3837b08561b4a0dfc1a101a2008c42c84f109e613d427784e9037e20f412dc0e70661094e073885083b7046432d85c6837f0dbc42483bf061e13c427984f509de13a404288450cb6039c2e38851023206fc3e982511071068611a80d103420eb43e941a181a2008c0ed81a0847f0ef412841db90b205043dd8635095206dc06f879a836f044c21841a18282034401181b7015e20f410e87bb10a2044c1e781750d72174c34c81c9034106de41e8471095a094c3cd41a190720cd402f83ab0b8a0362068c0d1034206dc11a87ca836f068423884bf047e03440db81db0302183c32e87cc84a70ffc26641db8cce19743e383810f9906de11a81a1847e06dc0d080d100460c3c3e181db06de225c21987a70cce223c0df8865077a0944042888684a312a4206831708ba0b3c3878723071218fc20c41db81a206843e1823f036e008c43981db111e079c3d380af04a2226c32e889684a311e40a082e308220c44085817d0fee205c15b825100a108fe0d080d1090a0eb43e141b783421f7406882350f69068611f86690fca094c33482e30282198c33581a104b6059408882311145068601183bb078a0f340d08869036e1eba12dc30f010a222a129c66901a21f2a11fc66901a208fc3e58119046108fe33180d1090a1f32068c23f0cc619a4451823f0cd213cc27a84e909e213bc06883ad01ce183c044889e847f03441d6823f112d05a60b78168847f13cc27a84e909e213bc06883ad01ce223c32e876b1135068601183c50776068443640d18046096c06886690cce08fc3f387dd0fc2183c09284c308e209ba11fc0d10cce19a40118253111e08fc1dd81a110ca0f241de87a703ce21ca11fc0d10cce19a40118253111e096c44d829b0d721a6435b84d90d6a050431a812500420074141887303ce03243d38179015e08fc65783f910c90a0e30784c309720dbc20f888708d609be1c0818084a70a6c35c86990d6e136435a81410c6a199c25c8471095e01bc05583bb04de0dbc20f825284df09bc11f828310ea17cc4304283843a0724434426f8f3e08743d74253886610942ae40d18fca0a6c628873d02820b8c27884f309ea13bc274825301ce04940118021003a225c44f8463005221e40f380c90f6602bc0684029877e00a2068c89701960f341bd80d102f221e443683f9195d094e3f2829b0d721a6435b84d90046096c09284bf08e212bc03780ab0776228c3d9860f015e08fc0c0886d0be611cc44f87fb04a61d4a12dc6630cba1f9414d86b70d72136434c88970cba198423884af00de02ac1dd889f0cba17cc43687b3047f044c0578306843b11c429641fd880a06820f0c2cb003d077e23a840a824717b415a82a08047210401181e110f5008e4208023110a19744414023895e12fc0ef87c11082008c00e84710c1e123c0e980ab022220a43ec81230f420a6c35b84d91106199c43f85f30122218c3f982bd064d07e615c830883bf077c42081e18cd2220a0efc23510f5077630984c50242123a0edc4f309ea13a427884ef01cd074624a849108ad073e23086f880eb01d407a41cd839a083c1048d14839b32441018c8a839724a450380af16f9070e1718b00808f044c02341bb889a111c0a8814d1ac906766b281f88277117c2bc84a906de0f0419a831702760cd418b825a8327323c6408203191101de25c8335081a0c5c30e84390e06174c03b40ff84ce15442f140c7818e1cd2048c6130596024206ec6130aa20b2c31640c585fa) (ReplayFast.packedGroup 6 0x13c61348c9489db19745a244dd92521d944cc44d585a209a20bec3db0afa05f20abc1410226055c056813b0c422c9a069c4a501a511262548106885f10bc2034185830a12ac224448d885a13540ff442f89ba13021e0c4ed07a20efc58343b1885a0f521cdc4f1073610bc1e0439b891a23e2073c4e30b6a039a119c5b90002061c11943418c1e0e6a082c5fd034501ce0828072850b0ec414283410d1513b658583bd1641123633288fc86fb12341be44e389f613b2259c4f30965113622684e308a21c7a279c8010cce19ac52742238446087c20743138a2235c2166c54d044e13cc1898273059908a61148225081d089e2a3854d01aa089c1ea44fb89f6199c335889289f7211c332885489db227444686691099130627684c088472c1459f866916850d26211834889db1d7427d865d16a513762768317084508ce119831a8823137432c866112ed039e2d8867101ce104227ecaf9072a2b7227dc75d16a10c0e18189de89eb2d543348b4e89e3248421788fa89df23fc32c88fc89db130418b834889d3184c16381fe89cb01fc44d88970cba26ea26ec9750cba265a259ca31149a19a4529441190a2227c334888e880f104425942a5880e10fc15244d182ee1342264c4251a9d131647d89290cba249a234c2f908d1110621f84410a5e1a2a260c75d161512ce58d8b1d0cb62c5a041c45f094a017c069404f8106021c23c804e89570694180416182c205e224dc54707a90b3618882cc859304a4164407788ba01da249cb1716520c5c58542e985d22bf41708aca80c3018449e449193d60c5c4fe43b38c720eca0e1c4930922070c59c449393be281c17289ce89230bac1788adc891f0bc41758ade890f15c431e4481933e275a23fc47f132e15fc4c1447f8af615f44c2447388e615ec2be8b1a88e72cdc2bf8b1887d72c3418b8b188297052c461806311e1052e02f805d144d033e09082fb0c36052c06741a187be0682167c601059d0866309821884cf099c1f54415862210520b5c2f702d511ae2d2859f0b56000427b402f82e600ba1e4c2e30cfd011e1e4804688cf02b4057873316fd118605785ea85af047416b445985fa0c6a22bc2870512119a226c761044a1cd220ac4e909e61052224c5ff090d111e188831305990c6e18d8622887b1984504436987be1dba03dc07b0a9e11641b4443b85f214340c48272885309b41e944238852108a21cc05d14a510de333899888630f843b7442f8cd213b2215c2f504e510a632e88d51705109e30982c70c5504ae1e8812a884723545c2442184f22e043338b82883f0ae415e8a1a80a7184c1638052883b35942c44419897216521b4c07b080a0da204bc09704350ba617482e5154d105602683130e9a0002208c4110cba198c5b4441196d619a45b8440b933619a44ca4275953a091452841a78c26157a060c2f7055a0ac413a81a7018110261f081e8880f0f9c27142b3926e0af44d242678fd6271c334865d171d086e1228406829709ec15940cf8c360bec0a5402b8bae173c01580ce8103086c0d8401b8036061400981831a7e07ac133808084e716e40008272880f0adc18444038bfa0fee2a3827307ab0c0425843c380aa19d21e0c66712450ece31d808e87570ae42ba439b88ea1892042c3c701090c0e1cd830287530cbc35a43a78cd619a44cb439b8cd619a45024303860628021cac66b0cd22bfa1c7c5750cd6199c5644387858e02321c2c05f079203621bfc11505720ba4374437b810a018c358870a86cf0fd42b740e18c1e144c0704241817e026c120436587c2284209cc1410c6e0bc409c426187c2119402f80af04c2011a1adc0af066a0f2430541bf8092050408981be84c317041f083350daa1c7439086ed0d3a0d542e580d884bf097c13043598bda068a1a6c583085d0b361dc80008507115422182d10aa218aa13cc93f0cd219945954107962a041c4f7834d075a2d8210cc11d059a0862083c35910e221bc1ad8b6308e208d41418b670c1e1084037855d058209e44c086bb16b603bc0838b3c86b7199c5b2435996c20d363348b64810b119403180848697200c1a58a550cc6293a1a5c65d0cd229421a4c8d516510d1600084c10e4d08261898208868701342f043318b52150c2f04295894a0a52104c31104120002026c5af00020132197c4b906910856101800a84130fd41d9420384060822105c6130ada0ac2104c20904160854272420b98fe082c64343298c6e05041788777009102d60a080b506590c86307865082730ec41d98593015a04e41d742098406341c68b820919290836190832919fe08346414329842a082c6454321994a34341048d18863f07fc23a8a0c863b24145a580af13d90c6e31c863b04e61de218cc74f0c81097e31c863b04be1de20bac47f02e90c3e1f2881486170f14095430787ca2072182c45107ed0c0e33389fe85e70e542c6416b824202ec0b5408d85f2023216ec4790d9d0b5e1628136859f0b443c442cb8a1e0d62109c35b01d5028e0f1862a807700ec05142118a16175c2ab420f887610f2101c203041e084c1028d0084070844642820319190846103821118f90a5622e862e818712d4061428588a219341d842838cba2d92137cb0f062e2cb212dc4491925064e0c9825b1a06081467e425b841e08246894255865216843184253862e)) (q (ReplayFast.packedGroup 6 0x10cc5804083804e11c40e9806f01a60fb404184250016092c09d866116b22e2c02f814903862b4209dcb55170e017c0a481c30ae9034e23881d3004e01bc1dd80830016027c12580d316062dfc171813a81a7198427d8b7b02762bfa041c43d1409009e23884af00de074c2f983f3004e020c47e88b311e223d4212855d02b6239a041c02700de0fcc25785f308e2074c212855d0106197445f8905122e056c4774083917a24ac48a88ed0c6e0a6c0a083a8804f01bc1f9847103a6011c041802707fe2cea013c08300de0fcc25785f308e20eec0e98047084a002c04f80270952170c069846500be067c0db8ad7163e012418b86b50de21b920dbc4990e1e02220cfc48109d62762069cad3160e06dc4ea4027895e17cc587846500be009a041c06f07e612bc2f984710776074c06984250016027c1258083033e003434a86f10dca022418b8b74833f2ba418e89ed0e2e05042f5408397162d640418b7e81a701bc1f984af0be611c41dd81d30cba10940cf800b08be027c12581c900be070c069837f158107264f58b49015e126430a419f93fa2d340cf8b7281d731340758d328387184c163862d0c5214c42f6806882eb011c0ba8425020d05d623880470392070c11a806f03a608740ba83f303f108764b6865d130d05d622f821d11e62b544eb8b13160a044c0a0827f0c0a05d210ec00b0cba13b44868b5f13ee092c13f81490c262afa0e1c471008e2c6c4858b71168608d403781d30cc2261400583bb13ea2db412581c307e62d720e4c047039212bc2f981f983f22c743338b6e83f3196432e8b1883932c6c5b884af0cc217cc5b6415b86de08fa09dc14108c1009e5968317095e17cc02380d3164a0fcc013400d80be1862004c465094a0e0c18b829501f603f41c58351071a0d5c1b98337067200340044047846a011a030c33706720d1a023c4d1008e018445381c911e201bc1f388f5066a12e410e88fb11fa239c32c88ff08e2074c459814111fa18d408988fb00de0eec232879b0f32109407783870066157429888df06c61034253832d05da1ad435b866f03ae1bb426c868105b219041a78299082e1b0a030c047043a018445681238cce22aa030c04700c212b4238806f07ce00040e983bb043a072421280ef0aba14c4206845f0016048c33384a71176244c47589030f5612f419a829b0c6a050435a86b70da61bb41b6834f06aa0c540318399119201ac00b82d10761048e00088bd0f6223b4493829b05c6093462883870de607e44724061843a011c028c4c50cc2199c495404780a2011c03783e712de0eec0e4896b043a11c40e98123125e183c1958693015e25d44b0814106b618ec31c87b90f7603bc019808f00c20d92091c92f12de02bc4ba89790b321b5439084df09e6056a028c12304ae011c0e4806f08e20eec1f381d30002098430786670f9225fc4c58937015e0cac3498711128a259c0a082e306b604ec02842618cc2199c4cd41238246011c0e4806f08e2087430783bb07ce074c3e387c512fa262449a832b015e1a4c388894312ca05041ad86390c76023c07741cb895611020dfc38112bd04ee31c863b056a1d12091c047043a10444cc4047875a06fc023813b00de0f9c0e5812304c20c9c592431b85f20c6a193c83f0002017c21280ef00662b5c58f85310af618d4253838715620a9619686b50d6e075c37684d908121902091c06f07ce00044ec89e1139218d43e883e100be119421280ef070e00cc4ed8531137a15ec25386d1022a1c1438581d70d06190409183268397072c1308b270cb22c920e5c9e10cb2278a09dc3ad037e011c0e489d5161e196458882a5160e183c03783bb06561d9c2388839106e03bc0198ad30a62093c2bd813b0b9a052c2c982cf093506fe02383ad00de0f9c3308667037e072c333800104ae0e14130814911020e1c56043858c1e00042388257095a1f8c4e88449138a0be42c0831b092e144c1cc85190a1e10d20e5c6670cc228241308b7e837f095c0e48b590c1e01bc1f383bb039227ac5a480af06561a4c06c805d14760724435860f08e201bc1f3800101de0b441678547054209b42d983d481df183c2388435051218b2023c1c9075a06fc10e81cb161a277c1528b2301de011c15a853108e2135a152c5b90549072e10e81bf075a072403783e70002183c238800b04960e140e5814904fe15d443e83868397092c000886715ca2d1c0a082e3015e072c0284385849600044f489cf0fbe11241c3857484ff03bc13f804683970e1c1d5414982260b9c0a441bf875a0724037821d07760f9c0df41c3815e12641c241bf8016070c0e58b39161a2b744ef8b2308ca06fa0e5c24b0a0219745038b5716fa072c2784501940a2d545bd80af09e30fc41c2c693070912663b8864707e1115e22b808a88930ae408a82e10205051e2538448827704ec62e8146801f26742788499001e030a06dc09f0f0e1a6c06d44fb85d60b9432e89d089e3267424c81450026030a1e7c63705b5028e14680a2808b09f40224147879e051a247c57d1951107629d84f087ff170c58e89e315c22c9c25481b7828206da154c56b0551059e115822d02cd0d8e239857b07fe23f20e6c1cd0ffe2aea0cec363167502de0ce80b708390d8e24789e0839b07341b144f392c20bc4497437b878e0dea1b1c3631379) (q (ReplayFast.packedGroup 6 0x180405540af802e00242a6855109c602ae18d81590001022e2fe81d4802f022c004884710920b4430780170c4e18b42fe860104e6072c2584017811600243078849108e151c2a6830107aa002c00b8227046609cc2fe841304fa080a045c2d10c1e022c055855107a607fc26b85fd0c02006c23584b11042072a055c08b067d024e56f866509f9022e168808b0c1e002404980b10bfa180414680ab0aa207fc225801b0c7611ac1fb826303d617842ee8185046e111a055c1bd04f202ac07183210fd2045405c80af166d02e608a866506060bb40a0816507761e0c1db82be8157151c2aa80aa81630b4404583d30c4e19ec13c85470a9a02ae3f481bd022a02ac33280af93c22c3c176814107ba0592055c1bd022a138c428830307aa0bb40a081650b720afa050c9770cca1dac4ba4093801202843b5860109c602ac300809281430b4400483d30c4e138c2a680a10157199442c845881430024271809390a21162020c551008101ce47d80c513bd01be20085510bc1018636b849706cd016e2d3834c80a3103425386d2808f099425a84010d7e03d405c814502a6043403940278b5a009c1bb83e9050a161422640358afe12a4320402b8cca277a013c5ab060a1aca004c0df001600ac257805b001215fc030803517f6239c31a8235114e1e643cd80470b1a12bc01384bf02e20534459814101de115c03782cb0aba0eec206805111e20c5c60c825106da127431c863b011e021c0a58c5280a314c43cc88fb0f3612a42e88555037223d429d84b10832164c3b385f8806b12bc5fd805b013e00ac03080090afe011c2c684af004e190c25f84c7029a053c631841d035a024c238860f01de115c037825505a232a41508ca3006a0a041468c9b190a14240bd86c50d4a1cc4164866d184a0dac0284061895e2fec05580090afe011c2c684af046a009c0b8814f0c1e03bc22b85310aba02bc238806f04aa0eec091866708be15fc3d487ad120622ec475831702820b8c14d863504a232a466086b50d6e0dc41b980a101f619bc29f86ed05b20a541a785e70be20182057c02708ae1574077804708de1334165855506be14ec1348c451a5232fc3338417115634ac09482891a4502ae2578bfb0496027c004857f008e163411a8027029e318c64a866704d203bc03784d504520dac1668ca3184a04a43e24093804e15540774009895e2fec023858d095e08d40b8814f012623f459b8adf12ee278404f83db02fa093c0a084cb0012174406b8b24812705c411a8027012622f43d887b3124e22b447680ef00de138412682e3053614c41dd86b918a219e437985cd0612164c15e84b10766232a049c14d02e2011c2c684af046a009c04f809308e2183c077845700de095405580af0162263c23f82528163092c04f805f02760e442be836b184902be5028491091d02ae435886d16aa0e4411382688127092c04f8027008e12fc23784cd0c1e03bc1af855504d2014460e8439132d00ae01386bb000211c4077806f015e00ac2ed8183030e0852046c96112de056c4b8405b83f605dc0558027008e02c411a847101de01bc1dd805b11e61e7c3ce890b015e034a02dc047004e115c08380ef0a6211c4046814700b620f441d896d00662b54057805f0c6a2c642398387054a2aba02dc027008e0234077847100b61efc3de80af0cce260a02dc02708ae011c0a3810708ba103407785310c1e11c425e811300be09fc07081410c6a0b8c14d86b50d6e19bc36986ed09b20b6c0bf830d06aa07a40d5805b0ab6024c19c80fb06e9038601380ef08e2011c4138825015e199c575408d804e011c58d887910ee2bb4005898505c6092c089810302920ad40468abc816302ac0138047046a05c449889d7116a1f543eb89af1396092c2248387137d02be2698199051209ec17a40ab808e009c22b810701de02ac11a806f015e02c4479879f0f3a0b04069c667121102c623880b1107a20ec582896d00660b042aa835f01c211cc514853b04d2017462240b1815e199c069854f0162260a069c85f10c20b045a040b18a9e155457583c9147d02be58d890b16862bb44c2855507922902055c027008e03bc0b889d713ca153c4fa866713e5024651982bb1571009e23880ab004d014612785bb013e0e445d88d6507f9009e0ba8027046a01442088979086e266a028c471095e01bc1dd81d3046a17cc1f98051012225e44578939131a10cc4b440918cba229c497818f12dd01464cd80511159020e16e811d03860a3c1e14051926e25dc4bf898b05d602bc1f883350d260a8c38886dd01222512013c175004e020c262805109dd020e0138471095e133c0a7806f0776074c023808301a612a40cf83ed036e2ce42bc8b1100be119459c800b0b1a027c1278391184a003413481e506d602c434a8627165e14fc36c41b78cb22c3402f800b0b1a11cc04f8c250162084c59583eb1951067e1ff865913be2c8c0c7c1b70065034e041802708e212bc267814f00de0eec0e98047166e278459d811301a62c941f68009961e017c42b8853166e002c2c68473013e093c1c88c25001a09a405886950d2e06b459686f10a7e1bb400440d386de02bc2cc818f08fa07740194083804e11c403781d3024a020c32e866701a60fb426e8b57084a2e240058b010386092c224857481a719743338a0716fa) (ReplayFast.packedGroup 6 0x1094092811300d6006c03987f90026005c334800b00b601cc092842505c60504089806b00360a6c628873d02820b8c30780af004d01ce1718245057a197a013c06b1476292c2f4816514820f140138a448037183c168855100ae07fc00d406b8102222a02dc0130046005c334800b084a183c4fe87e30fca116c02b86a7134a09141c08937134a0acc4e280af05c204544f580598612018c37340578c1e0b441e985510896180426b825f0c96072a00bc013072a005c01184250c1e004c00484e304f219ac24f8a05113e0b8c02b83a705a604240d1878b0bfa180402c8a5300b6249c3c7893b01ce193c1ea849700e614a427a83b9015a068202dc60f0f1605cc2cb84771ae212c202cc2d30c1e068c30085fd0f16227c03c8547011e249c1ea85b10f1e2dea02bc023002e004c3358a0502820b8c44f842504f20024271811302ca015c32f82b9057a0e3c02784b280af19ac44f84e30016183c363824b05a20e6c02b86cd0c5a0b3c2014057877619ac21f8475076e13d41e28b7a809f02c42a3854d0602015a011c76b004500ae057806315cd008e0098485002e00ac4cb8425170e2bfc005860f018a008c00e892716f615d412583cd05c20ae401c402b8cd6004a00ec01d00b1005e3348013802e00240158013108e212435340138056005c307844b010a125430782d303fe004c2128485021611e408484c30e3e016c16f804f026e04440354085903e2084353406b8c1e0b4c0ff806b0d4e1f4442188370f3205040cb406b83621f4c42283bb0319016e084817308ed004e00980150d4d01461578281034500ae00b802b023a0b142618109006611e40c584830cea05cc008c05104d2186c05182f901160ac431581a900b6155c00884e70a1608041014051823a1a8a015c085002e00240158b3316622ad44ee82d30c1e01aa015c085002e0b4c084842500562ae456f8b3713c22cb408b814105da05941f183dd11fa165c587402b884a005c30782d3096e0214004802b037a138c049866504f21e2c0d186af022e18d40a0832d10a2180404c81650d6a02341dd805107aa0db42a28285057d026630080d480d710940198adb1652129c34386350af601aa048c4790516028c099408d8c1e04141394085890a005a035c3590c81007e2718458802f007c1c0800900d6212400f8017011602445988a2f00660924599857b12e62c2c046846880d7007c1c087e9002e007c212806b10b228cc596849f01160214587809188ea016c2134085966e0f7435587410dda02140ac8b2481170b1c17c81890c020a04154805680b70b1c17c818900b501ae01982c705f2062430d8665081e02ac2c088510c0210b4080862704160c4c111822f0405016e2a581b900ad0166163861b0986002417d8121019e026402c80a502860c8c134815104fa08b411d8203053a125424b863b016e0bcc01181de80af0b1c045843a8033033c098823b0031007e00b80090c1e015c55a8b3312e628bc15d805b13ba109456d8b2905da007c47c806b015e112c24b8b0b165216b4030826501862c840ad8b1680d7002455a89dd145e00242128b2915b60aec176801f11f20454424884700d611d403984b10b6e16cc13683410d9a152c13d842a80e706e40808289068101ae0198b3104922ccc2bd8b290c1e2c2c031808d081e12c40398497044a01ac59088c107720ed42c68493087e03a412a8c52811b14cc2c985b9164202141e386ed0ed21732039cb3300662ca459882491616018c2bd84b1092e01ac59088c1017e163424983b51a52084c622406b88be0dea02dc76b002e002402b80c500b60024424884708b2152c300834080b709a447c8b31145e00cc1248b330af625cc58580630a66021c2188c45188601ac10840578c1e109402b897712b225844b8805b125e045c0a082ed0fd202bc225896b092e01cc0cb88a680e725ac2d6806104ca030c046896c80b7028402bc4250c1e005c0398057015e112c24b863901222b7c4e48aa5143e207c4108ad30946044c15d80630eda136c09588e707760f1456a8ad700b60a9a048c0170c1e10940398057015e118c06b809114662ae44f08b0f022a034a06bc60f002e10940398057089618e405780d71022204c55989bd155a066408981410e3e16b416f816507760f7c2f0826511bd035e3078017084a01cc02b844b0c72125c057800901ae0aec06f8009029605e40438c31050e11da06fc60f0e3e0b7c2d6811500c2099406180df08462c244ea83c10319037e251812b06162c4a061c1b30802178406180130a3d035e08a860f134228b43f887ef144e0504176819902ca0eec1e283d10e3e16b45158a29047a1dfa02bc0090126015c5198ab9165a2cdc4f08115093e1e540a082ed11fa05941eb83cb163623045924057801212cc0de86350946118c01984b70012045415d80d704f21994206884f1096277c0a0832d05da02d414f81650d6a1adc00f81f703ea03f407d83bb03ae014426c839b06da04bc19e8057164619f41df839d16321a0425a8609072e17bc09f40d785760454231866513be2c34069c6ef065901ce00b876b00e502e62bf872b071101ce212860f001206f42598279093e01cc3328795018a23f2039c1bd096601cc05e83cd00462c8a039c15500e502be2a7831e802f005c05780b1858600241c084e30c4e)))) (q (q (ReplayFast.packedGroup 6 0x1974272884713ba01340a080590df62c5c35a81d70069007e2028265003e0092007c003001201ec009800302d2011421282c70c260d4c03a8009001e01ac32e8629009610fc29b406b829e0994163861300121974313856d13ba1524194826b055e0a44156823703b203c2007c2650012003c035865d00972ca458b8b0b13ba056c59040378b7a0b944ee400f83ce100435f80f5009600dc0074075801201d203dc65d15b501d632e897280e30bc431984a7002d01ae1fa80bf01e5018e32a8b20802f045c303840d0976005c1c94061808a098c02dc28d0ced000e334865b00060044570402b85a611e401886db14161772001c0030015009e08c81628007009c0088009090a109400181730cb600ac02d81410cd2158446a81cd1576019408b80e5163900ae0098027090a109400181730cb611e416980110012184c02d86690ac223540ff80651622020c58e4003804e11e41698425090a04240098011001219cc244825d0222114c32d800300b6050403f86690ac223540fe803103fe216c0e68165005609b2001c01304ca00440138109090a097408d865b05a604cc038801300f611e4244842506ba01e422780910ce60bfc09a800903fa00c4140800300fe19a41a5885b039a2aec0d78259030210bc14b8d1080af0a3414586db0ada078c33a40438f161b6c1478488804f18d425184b70026004432d8043004e015c17f805b0282044c334842510b62aec0e68b2f065a059420686b50d6e0eec369806104c60f4c01185510bfa0d0a030c4d91576002423184b7146a033415d88ff025e099400d8063164e13041ce8325015d016e33489e280af0024008865b0086009c31a84a3002601fc33484e9084a0b1c309885b13c62c44597811300ae17b42fe8601009a016c20380610ac21c9427c8b270e7a0fa41bb8c5102ad0186132805880b700d40cd85e880b310042ef85e10a820d3202bc6691622128c31383d30c5214c451a843f00c6015c593853702f21584043824706d2176c6174057878a073c38686aa808b004c13182c30c26154433b82830089010e32d86350946004c0088009004e01fc33480211576010c2b0805707b20f3420380c7164d015e42d84a30d5602f439f8a3503ae098c1e98551004617b42fe8641009a04f2021c85b084a01fc0b780bb04ca011c0ed840507ea2c4421780ed01a22c9a013c0090022196c013402b87760f341ef81c51695009e20589788043048417b83230836053c0a1816b084a184c16381e108da0ac415680c1045a06a4110828104fa09dc1a98203010e0d3430b8042803f101403a401b8b5e09041b3401980122b6a00bc117081a050422e83350d0211ec35b83a302bd005616e8281034d004e008800904cd004600d8009002e0064449889700221a9c4c9801315f6002c00a801d940201cc527401b8ed6004600b80190012002c44b801b132611e4084801d038e0b5c0b98010803b005c00c80091592007c00e8a4e803f004c00b801900122bec00d8993090a280417180810015007600c8009002e006c4c982d308f2225c44980268037006400480170026002c5c6824d15f6224c00d8a0105c601cc32f8a4f0572008c0558ac88037002c00e80190012005c56480130572045400b801900122bec1708143084a2e0c22f800b171a093430784c3018a0bf4491844906122d4437b847509b204bc0598055149e0b4433d8555180a3474676828d03da085c0a880b70419006630780170026002400c801b003e1094415882d15e61a9c4b1845f0ed600544e68a21048a0e04004896314420af40898aa7015e0b9c02c8ae28023047416984790021007e0098017003200243338af8803700245324019802e004c00c802b0012006c00f80150c1e234c1c0871f0c720b7c02b82d303461e2c146805b00421a9c18780810fb500860108817036209c415b85db0325016e3fa87f70331015e0048933128202044ad401f81ee254200dc015084a183c00483810e3e02bc20f82df0016006c00f865f1382279c22488b8803f09143b988c68037002430780af11a6125c2d6806104ca030c0a3801b00e627ec4f389f9003e27c2027c36f024e1b7a00dc9a31492290c51c815b1479005630782d102160f4c2a8801b03fe0a3400a81b304c601f2015c76b0031007e22f8063062e0ef419a836f0171006600b80130032007c004866713fe00ac526814105c626441698a99111a223c30781a30f16026417c8575012e1a42015c00913220b4c23c888d111e009e30782cf0f16151c04683d4803f006400b80130012109400f866713fe2a640398a4c803f18d400482d10cce223c4ff888d15322e0417181410536129c35a804f0cde075c2ba82d905b60ae4135865f040e008c32085ed05ea0fec3134019802e004c0048019090a199c4c84019802e004c0048425003e002c210866709660064283845f0aea0b8415e800906121bdc26c80b3018a248200fc01700260024333888f003e008e16886010d1d005e009860f084a008c00b86690016009c4188af513a220cc02b845b0d4e288c4b38245057a044c2df83090dee1364015812e804f004c00b86690016109402d82e30282009c045810b00d61a9c3fc8085060d01ae118811100d5022e00587c90f96015c4a281bf010b0b8c040c0970525009e02d814100260b8c00b86690016) (ReplayFast.packedGroup 6 0xf7c58d83ef161d00362128b2d08f2042432b82dd09d2064416b85310bda2c3c032805500d22c6a003c425165a127c169819d13c22b7c31b8859021205cc2cb8007038e043c5878b1b05fe2ae402a800d07a209bc59283f501d500562428002800b009400940038cc612dc000800315be25dc55c863705de118c3038115000a27840a086bd0d6a1adc62884df084a1cf43c98b2d0d920ebc206849f07761a043698333073e0db409c8b24800b050c000897700062ae442a88590016004c2128b2d093e001447e80151466098c2a882d100460f4c2fe828d009a07ac2ee81a504da0d342b485650ace00b40a881bb041e18b200ac095017a2c6c1e680c7164900160008425165a127c55c897710aa2164009816f02c6003c0238455146602bc58d812b161d000e000801315be25dc00189e10092314427480530e7a2c3c59686c90bd20f7c1e28b1b11fa05745924003800221640058021002500060048003002e0004008800505d22b2c54e80130032042457e8899113612141698479140605043488c510de600c410d8a510aa20b5427f8263085206ec0154005800600040088009002e00640178a03023a2a74009801f124a092c0848afd000a11e421281910cea2e140a8814d00aa00cc5b5809f0afe10cc5bc85af006e005411282ab03862d4a00ac2c5002900de5d88c951aca00ec054825a8067006423c80010022002400182c50c26042408e86750146004c0178a030b7a2a7444c889b0066086401b821f00a100de30982c5023a069c158820d04ee06a41a64033803211e400080110012000c00b82c50c26042408e8675014606440a68151005e280c2de8a9d0026007c492824b000a226444d803305ba00d630985fd05020abc0d4822b069a080a019c2c517ee069c06482770136121c24e402f82da106a00fc10902e6099403c8a5104ea0644565802705d20adc17f82d31a39006600080090022000c4ca801715fa2a740098425170a117c00c89250496007c56582e905720454224865f06122d4c50186f50dee153c32a86f109b22de4059812f0112294402a8b6b05a2098c1fc8d1d03de33740b082390741007e00080090022000c4ca801715fa2a7444d80130042280c039802514a1006600080090022000c4ca8017084a2e1422f84a715fa2a7400982650032007c1688a5100e6280c0b780bb006a076c5b583bb080a0fd4076857f16a62de402a8317009d007e00b8011001200040018acb0572004c1328425170a2bf431a801f16d600bc50182ff0536050400d86b5065e2de2017c003001200440008017153a2dac2bf801304ca10945c280bb001e076c13a84051a462d4c30b803e803f005c00880090002000c56582b905d22bf431a8a9d1132226c009804702de280c17f80b50cbe081464e401980260004004801100062654132801715fa2a7444d8021140601cc528855100b6011200bc001000600440048b34801b117400b40018006000400f40078b2e1004017400180020b4c3198003002600440048007006e109400682ff003205cc32e800b0692015c55a89dd094e0cb405a86b503e6075c064820d04c615dc4e9831880330044003800d084a00040848009000611e416980130906043c244845300aa1974272834903fa00c402181ff108e2ad44ee85ed04da14c4585845d00e22c8429b81c511f20fa40348406801b1094000810908f20b4c00180130022002408e83e50c26071c16b817302a20534006865d0ac20d24274803105ba1e34585835d0bfa0a042d18083034e0abc58b822b069a0df41bc400d862207441a24007890a0006001801f0cba006400086330006004c004803312e62ad447c842505de2ca4253845f001a05e44ee8049016a1ad435b81f303ae136400380b30c821114517400d8026000c0198009000223e42128b29094e21244238633001a090c1238a2f0aa20b441e980230bda17f4146804d03d617742f081a50aee0eec1a68641162e1e1c04f81950e2a2c2c0448062801b004c00180330012000447c84251652129c42488470c6600342a882d104c60f4c01185ed0bfa0a3402681eb03e217742f081a500aa15dc1dd834d0c82036c58b400d8026000c019800912e6006455a800111f21094594845f081a0bbc08a86070c6612ec517805d01661aa435680a70c3a1a641d7803d1642031c32a8b171616027c006403d874a0e7c06c4035828612d414381528033197400c40258aa2018200cc0030c66000421282c70c26004c0088009006600644248973165223e401084a702f200dc4ee81130282012419486b50d6e09ac33781d709b20f3c0ff81f31616001c02f81ab0c8203e420b85ed07a60a4404384c9186500060018001003f197400c400f802609941688551007a058c0a1816f0176105408f8283051e0a34076815303d601b424581670139000632e801304ca0044001800f084a007c17f801b0002002442389731652277455a8b2108be01c458584050a9e11d4012831f0bf60cc4228860d03760d8427b402588ea004c2a7840500060024423826500220bfc00d8001008e0c7c2fd85e108a20d842d1858e803f0994004816302de02ec0888453023e082435f85370cba09944238b29156a2c5c590860700ee007c585400f8006002403d800b0026000c0b4800f0bda0024008803700ea099430085fd0c66)) (q (ReplayFast.packedGroup 4 0x1adc527866f09b200141688551079e2b2417f81f50c0e0ae4096801b0d0204bc6968b770676019a003c01304ca0024001800116660044212800b112e224c0b780bb02c6003c02381db08861154527840504aa09142178cde8007000400980110006001c504800d00162c0c0a082e3002a24ac00b899b084a2e2c3c78b7f0b5e00645688085022e29540b28263008100662128b8b093e11e408480dd05ae195c16e84e914aa015429885ed16b201a40d0846716e1005e00880010006001c0068a0900160054495824b16060b8c039865f057229540028ad0802b00040088003001a2c0c005800714120054084817300f22954042819115a1005600982650022000c00080071412003458182e30282002c45188a11336044c14d807318a2295439e801516e210040ae8b7f084a0b445c5816500de0f1407f85a3091a2d6200ac463094200a43558b7f077615443a3400d8022000c0008b3a800f000400880031676002c003892b04962c0c4518013090a10944cd8b8b00422b4415c82e1089200e45ac83cd0caa2dfa003c0110006000459d814311462284009816f004e266c0b582650176011c56881db16e20ae408a83bb0942070426d40038cc6000456f801513c20504008819d0006004c2128b2d000e23f43c78b25001a2ae408b816507b2) (q (ReplayFast.packedGroup 3 0x2e44599800b15f618dc1728005000e28040a082d3001a2b2417f8691016a31440f986f300ae086c52782630191003600282c5023a000400480030212002c44b88930026109423c81910c2619d45c181730146248c16e84e905022d440d382af0106087c01a8b68800f1214002c0010012000c5998afb0016225c0098993000e2b2401080050039001e004800100062ccc00580071246092c4c9801117222bec2128b8308be004c224837f16a2015402e854f149e098c16881b507a5001e00480030002264c599801117222bec17284251706117c206800b097622544488013019609940038a01022601240a080730d6a) (ReplayFast.packedGroup 0 0x12004400980010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21012 : (runProg 6 (evenMask 217) (s21012,get4 s21012 0) p21012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h87 h90 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4331 u86 86) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z5305 u126 126),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2091,Z6484,Z2091,Z2091⟩,(R u124 (R u90 Z2987 90) 124)⟩,⟨⟨Z189,(R Z4666 u126 126),Z189,Z189⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (R Z5479 u86 86) u126 126),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u45 Z2308 45),(R Z6936 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3327⟩,⟨⟨(R Z483 u26 26),Z4870,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1630,(R Z5749 u93 93),Z1630,Z1630⟩,⟨(R u49 Z2528 49),Z7419,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5030,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1949,Z5853,Z1949,Z1949⟩,Z2756,Z3873⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4516 u93 93) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1180 87),(R Z5368 u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2202,(R Z6725 u70 70),Z2202,Z2202⟩,(R u124 Z3093 124)⟩,⟨⟨Z266,(R Z4730 u126 126),Z266,Z266⟩,⟨Z1391,(R Z5505 u86 86),Z1391,Z1391⟩,⟨(R u45 Z2331 45),(R Z6995 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3413⟩,⟨⟨(R u107 Z557 107),Z4894,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1756,(R Z5769 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z7646,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3688⟩,⟨⟨(R Z962 u23 23),(R Z5198 u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2006,Z5992,Z2006,Z2006⟩,Z2816,Z4024⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4564 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1198 87),(R Z5395 u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2229 107),Z6823,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u87 Z340 87),(R Z4784 u86 86),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z5691 u126 126),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7274,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3489⟩,⟨⟨(R u45 Z634 45),Z4947,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1827 107),Z5792,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u124 Z2659 124),Z3760⟩,⟨⟨Z1002,Z5253,Z1002,Z1002⟩,⟨Z2052,Z6120,Z2052,Z2052⟩,(R u64 Z2845 64),Z4096⟩⟩,⟨⟨⟨Z160,Z4592,Z160,Z160⟩,⟨(R u87 Z1233 87),(R (R Z5456 u86 86) u93 93),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2247 43),(R Z6905 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3273 64)⟩,⟨⟨Z387,Z4843,Z387,Z387⟩,⟨Z1573,(R (R Z5716 u93 93) u96 96),Z1573,Z1573⟩,⟨(R u49 Z2500 49),(R Z7337 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3557⟩,⟨⟨Z758,(R (R Z5002 u93 93) u96 96),Z758,Z758⟩,⟨Z1884,Z5823,Z1884,Z1884⟩,(R u49 Z2700 49),Z3820⟩,⟨⟨Z1030,(R (R Z5275 u96 96) u126 126),Z1030,Z1030⟩,⟨Z2068,Z6312,Z2068,Z2068⟩,(R Z2891 u128 128),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4354 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1101,(R Z5312 u126 126),Z1101,Z1101⟩,⟨Z2097,Z6544,Z2097,Z2097⟩,(R u43 Z3019 43)⟩,⟨⟨Z193,(R Z4686 u126 126),Z193,Z193⟩,⟨(R u94 (R u90 Z1346 90) 94),(R (R Z5486 u86 86) u126 126),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u109 Z2313 109),(R Z6961 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4879,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5755 u96 96),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2532 49),Z7436,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5038,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1964,Z5859,Z1964,Z1964⟩,(R (R Z2782 u86 86) u126 126),Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4528 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1184 87),(R Z5374 u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2206,Z6742,Z2206,Z2206⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R Z272 u14 14),Z4745,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1407,(R Z5659 u93 93),Z1407,Z1407⟩,⟨(R u45 Z2337 45),(R Z7018 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3432⟩,⟨⟨Z579,Z4900,Z579,Z579⟩,⟨Z1778,(R Z5774 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2604 113),Z7669,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3715⟩,⟨⟨(R u87 Z980 87),(R Z5210 u86 86),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2018,(R Z6032 u70 70),Z2018,Z2018⟩,(R u87 Z2820 87),Z4033⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4572 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1214,Z5403,Z1214,Z1214⟩,⟨(R u107 Z2234 107),Z6833,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3237⟩,⟨⟨Z348,Z4795,Z348,Z348⟩,⟨Z1447,(R Z5700 u126 126),Z1447,Z1447⟩,⟨(R Z2457 u16 16),(R Z7320 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3498⟩,⟨⟨(R u109 Z657 109),(R (R Z4955 u86 86) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1847,(R Z5800 u126 126),Z1847,Z1847⟩,(R u124 Z2665 124),Z3764⟩,⟨⟨Z1007,(R (R Z5258 u93 93) u96 96),Z1007,Z1007⟩,⟨Z2056,Z6152,Z2056,Z2056⟩,Z2853,(R Z4114 u126 126)⟩⟩,⟨⟨⟨Z165,Z4608,Z165,Z165⟩,⟨(R (R Z1253 u86 86) u96 96),(R (R (R Z5462 u86 86) u93 93) u126 126),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u107 Z2270 107),(R (R Z6919 u16 16) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 Z3280 64)⟩,⟨⟨Z398,(R Z4853 u93 93),Z398,Z398⟩,⟨Z1579,(R Z5724 u93 93),Z1579,Z1579⟩,⟨(R u113 Z2509 113),(R Z7341 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3585⟩,⟨⟨Z775,(R Z5011 u93 93),Z775,Z775⟩,⟨Z1888,(R Z5830 u126 126),Z1888,Z1888⟩,(R u113 Z2714 113),Z3828⟩,⟨⟨Z1035,Z5281,Z1035,Z1035⟩,⟨Z2078,Z6356,Z2078,Z2078⟩,(R u113 Z2934 113),(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4474 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R Z5321 u86 86),Z1108,Z1108⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6608,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u1 Z206 1),(R Z4701 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1357 90),(R Z5493 u86 86),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 Z2320 109),(R Z6974 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3378⟩,⟨⟨Z512,Z4884,Z512,Z512⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5760 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z7539,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3672⟩,⟨⟨(R Z908 u26 26),Z5047,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1969,(R Z5868 u126 126),Z1969,Z1969⟩,(R (R Z2786 u86 86) u126 126),Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4546 u93 93) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1188 87),(R Z5378 u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2216 43),(R Z6769 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3105⟩,⟨⟨Z315,(R Z4769 u86 86),Z315,Z315⟩,⟨Z1411,(R Z5665 u96 96),Z1411,Z1411⟩,⟨(R u109 Z2360 109),Z7108,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3439⟩,⟨⟨Z608,Z4929,Z608,Z608⟩,⟨Z1782,(R Z5779 u96 96),Z1782,Z1782⟩,⟨Z2628,Z7755,Z2628,Z2628⟩,Z3724⟩,⟨⟨Z991,(R Z5216 u86 86),Z991,Z991⟩,⟨Z2043,(R Z6054 u70 70),Z2043,Z2043⟩,Z2827,(R Z4042 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4576 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1218,Z5411,Z1218,Z1218⟩,⟨(R u107 Z2238 107),Z6864,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3260 u128 128)⟩,⟨⟨Z357,(R (R Z4803 u86 86) u96 96),Z357,Z357⟩,⟨(R u124 (R u90 Z1454 90) 124),(R Z5707 u126 126),(R u124 (R u90 Z1454 90) 124),(R u124 (R u90 Z1454 90) 124)⟩,⟨(R Z2485 u128 128),(R Z7326 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3517⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R Z4961 u86 86),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1859,(R Z5809 u126 126),Z1859,Z1859⟩,(R u124 Z2672 124),Z3771⟩,⟨⟨Z1019,(R (R Z5266 u93 93) u126 126),Z1019,Z1019⟩,⟨Z2060,(R Z6240 u16 16),Z2060,Z2060⟩,Z2869,(R Z4214 u96 96)⟩⟩,⟨⟨⟨Z178,Z4628,Z178,Z178⟩,⟨(R Z1278 u26 26),(R (R Z5466 u86 86) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6925 u16 16) u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3318⟩,⟨⟨(R Z402 u70 70),(R Z4859 u96 96),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1588,(R Z5737 u93 93),Z1588,Z1588⟩,⟨(R u113 Z2516 113),(R Z7356 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3613⟩,⟨⟨(R u78 Z807 78),(R Z5015 u96 96),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u45 Z1898 45),(R Z5837 u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2725 113),Z3843⟩,⟨⟨Z1041,Z5287,Z1041,Z1041⟩,⟨Z2082,Z6420,Z2082,Z2082⟩,Z2963,(R Z4276 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1176 87),(R Z5326 u86 86),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2176,Z6638,Z2176,Z2176⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z237 65),Z4706,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,(R Z5499 u86 86),Z1364,Z1364⟩,⟨(R u109 Z2326 109),(R Z6984 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3395⟩,⟨⟨(R u107 Z545 107),Z4889,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1748,(R Z5764 u96 96),Z1748,Z1748⟩,⟨(R u113 Z2556 113),Z7608,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3680⟩,⟨⟨(R Z957 u23 23),Z5053,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1994 u70 70),Z5972,(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2795,(R Z4010 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4556 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1192 87),Z5385,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2225 43),Z6800,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u87 Z332 87),Z4779,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1419,(R (R Z5670 u96 96) u126 126),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7176 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3464⟩,⟨⟨Z617,Z4936,Z617,Z617⟩,⟨(R u43 Z1793 43),(R Z5785 u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2651,Z3739⟩,⟨⟨Z995,(R Z5221 u86 86),Z995,Z995⟩,⟨Z2048,(R Z6072 u70 70),Z2048,Z2048⟩,(R u87 Z2833 87),(R Z4082 u96 96)⟩⟩,⟨⟨⟨Z150,(R (R Z4584 u96 96) u126 126),Z150,Z150⟩,⟨(R Z1222 u23 23),(R Z5449 u86 86),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2242,Z6871,Z2242,Z2242⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z378 u16 16),(R Z4809 u86 86),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1489 u30 30),(R (R Z5711 u93 93) u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2492 49),(R Z7330 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3545⟩,⟨⟨(R Z747 u16 16),(R Z4992 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1875,(R Z5816 u126 126),Z1875,Z1875⟩,Z2681,Z3799⟩,⟨⟨Z1025,(R Z5270 u96 96),Z1025,Z1025⟩,⟨Z2064,(R Z6276 u16 16),Z2064,Z2064⟩,Z2879,Z4228⟩⟩,⟨⟨⟨Z184,(R Z4644 u126 126),Z184,Z184⟩,⟨(R Z1306 u93 93),(R (R (R Z5471 u86 86) u96 96) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z6929 u16 16) u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3322⟩,⟨⟨Z459,(R Z4863 u96 96),Z459,Z459⟩,⟨(R u87 Z1616 87),(R Z5743 u93 93),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2522,(R Z7390 u16 16),Z2522,Z2522⟩,Z3618⟩,⟨⟨(R Z828 u96 96),(R Z5020 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u109 Z1924 109),Z5846,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2748,Z3855⟩,⟨⟨(R Z1063 u23 23),Z5293,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2087,Z6464,Z2087,Z2087⟩,(R (R Z2972 u26 26) u60 60),(R Z4306 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4332 u86 86) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1096,Z5306,Z1096,Z1096⟩,⟨Z2092,Z6504,Z2092,Z2092⟩,(R u124 (R u90 Z2988 90) 124)⟩,⟨⟨Z190,(R Z4668 u126 126),Z190,Z190⟩,⟨(R u90 Z1342 90),(R Z5480 u86 86),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2310 45),(R Z6938 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3339⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4872,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u64 Z1632 64),(R (R Z5752 u93 93) u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2529 49),Z7424,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3652⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5032,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1955,(R Z5855 u126 126),Z1955,Z1955⟩,Z2763,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4520 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1181 87),(R (R Z5371 u93 93) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2203,(R Z6726 u70 70),Z2203,Z2203⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z268 u14 14),(R Z4732 u126 126),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1394,(R (R Z5508 u86 86) u126 126),Z1394,Z1394⟩,⟨(R u45 Z2332 45),(R Z6997 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3415⟩,⟨⟨Z559,(R Z4896 u126 126),Z559,Z559⟩,⟨Z1768,(R Z5770 u96 96),Z1768,Z1768⟩,⟨(R u49 Z2579 49),Z7648,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3707⟩,⟨⟨(R u87 Z967 87),Z5203,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2012,Z6000,Z2012,Z2012⟩,(R u87 Z2817 87),Z4026⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4566 u96 96),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1201,Z5398,Z1201,Z1201⟩,⟨(R u107 Z2230 107),Z6824,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3211⟩,⟨⟨(R u87 Z343 87),(R Z4789 u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1441 90),Z5692,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7294 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3491⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4948,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u107 Z1828 107),(R Z5794 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2660,Z3761⟩,⟨⟨Z1003,Z5254,Z1003,Z1003⟩,⟨Z2053,Z6124,Z2053,Z2053⟩,Z2847,Z4104⟩⟩,⟨⟨⟨Z161,Z4596,Z161,Z161⟩,⟨(R u87 Z1234 87),(R (R Z5457 u86 86) u93 93),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2249 43),(R Z6913 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u64 Z3274 64)⟩,⟨⟨Z388,Z4845,Z388,Z388⟩,⟨Z1575,(R Z5720 u93 93),Z1575,Z1575⟩,⟨(R u49 Z2505 49),(R Z7338 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3559⟩,⟨⟨Z772,(R Z5007 u93 93),Z772,Z772⟩,⟨Z1885,Z5824,Z1885,Z1885⟩,(R u113 Z2708 113),Z3821⟩,⟨⟨Z1031,(R Z5276 u96 96),Z1031,Z1031⟩,⟨Z2069,Z6320,Z2069,Z2069⟩,(R Z2892 u128 128),(R Z4246 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4356 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1102,(R (R Z5316 u86 86) u93 93),Z1102,Z1102⟩,⟨Z2100,Z6548,Z2100,Z2100⟩,(R Z3021 u60 60)⟩,⟨⟨Z194,(R Z4688 u126 126),Z194,Z194⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z5487 u86 86),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u109 Z2315 109),(R Z6963 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3372⟩,⟨⟨(R u78 Z498 78),(R Z4881 u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5756 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),Z7445,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3660⟩,⟨⟨(R Z904 u26 26),(R Z5040 u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1965,(R Z5862 u126 126),Z1965,Z1965⟩,(R Z2783 u86 86),Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4534 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1185 87),(R Z5375 u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2210 43),Z6758,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z273 u14 14),Z4747,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1408,(R Z5662 u93 93),Z1408,Z1408⟩,⟨(R u109 Z2356 109),(R Z7023 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3434⟩,⟨⟨(R Z587 u16 16),(R Z4903 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1779,(R Z5775 u96 96),Z1779,Z1779⟩,⟨(R u113 Z2605 113),Z7683,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3716⟩,⟨⟨Z986,(R (R Z5211 u86 86) u93 93),Z986,Z986⟩,⟨Z2020,(R (R Z6040 u16 16) u70 70),Z2020,Z2020⟩,Z2821,Z4034⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4573 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1215,(R Z5406 u126 126),Z1215,Z1215⟩,⟨(R u107 Z2235 107),Z6842,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3252⟩,⟨⟨Z353,(R Z4797 u126 126),Z353,Z353⟩,⟨(R u124 Z1448 124),Z5701,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2479,(R Z7321 u16 16),Z2479,Z2479⟩,Z3500⟩,⟨⟨(R u109 Z659 109),(R (R Z4956 u86 86) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1849,Z5801,Z1849,Z1849⟩,(R u124 Z2668 124),Z3765⟩,⟨⟨Z1016,(R Z5260 u93 93),Z1016,Z1016⟩,⟨Z2057,Z6188,Z2057,Z2057⟩,(R u64 Z2858 64),(R Z4116 u126 126)⟩⟩,⟨⟨⟨Z172,(R Z4614 u126 126),Z172,Z172⟩,⟨Z1254,(R (R Z5463 u86 86) u93 93),Z1254,Z1254⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6920 u16 16) u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u64 Z3284 64)⟩,⟨⟨Z399,(R Z4855 u93 93),Z399,Z399⟩,⟨Z1582,(R Z5728 u93 93),Z1582,Z1582⟩,⟨(R u113 Z2510 113),(R Z7348 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3589⟩,⟨⟨Z776,(R Z5012 u96 96),Z776,Z776⟩,⟨Z1889,Z5831,Z1889,Z1889⟩,(R u113 Z2718 113),Z3829⟩,⟨⟨Z1037,(R Z5283 u126 126),Z1037,Z1037⟩,⟨Z2079,Z6364,Z2079,Z2079⟩,Z2942,(R Z4256 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4476 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,(R Z5322 u86 86),Z1111,Z1111⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6616,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u1 Z213 1),(R Z4702 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1360,(R Z5494 u86 86),Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z6975 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3392⟩,⟨⟨(R u43 Z519 43),Z4885,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5761 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z7568,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩,⟨⟨(R u90 Z923 90),(R Z5049 u126 126),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1975,(R Z5871 u126 126),Z1975,Z1975⟩,Z2787,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4548 u93 93) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1189 87),(R (R Z5380 u96 96) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2218 43),(R Z6772 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z318,(R Z4774 u96 96),Z318,Z318⟩,⟨Z1412,(R Z5666 u96 96),Z1412,Z1412⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7130,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3460⟩,⟨⟨Z612,Z4932,Z612,Z612⟩,⟨Z1784,(R (R Z5781 u96 96) u126 126),Z1784,Z1784⟩,⟨Z2647,Z7797,Z2647,Z2647⟩,Z3733⟩,⟨⟨Z992,(R Z5217 u86 86),Z992,Z992⟩,⟨Z2044,(R Z6056 u70 70),Z2044,Z2044⟩,(R u87 Z2828 87),(R Z4044 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4581 u96 96) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1219,(R Z5413 u126 126),Z1219,Z1219⟩,⟨(R u107 Z2239 107),Z6865,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3261 u128 128)⟩,⟨⟨Z365,(R Z4804 u86 86),Z365,Z365⟩,⟨(R u124 (R u90 Z1455 90) 124),(R (R Z5708 u93 93) u96 96),(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨(R Z2486 u128 128),(R Z7327 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3519⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4962 u86 86),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1861,Z5810,Z1861,Z1861⟩,Z2673,Z3773⟩,⟨⟨Z1020,(R Z5267 u93 93),Z1020,Z1020⟩,⟨Z2061,(R Z6248 u16 16),Z2061,Z2061⟩,Z2870,(R Z4216 u96 96)⟩⟩,⟨⟨⟨Z179,Z4632,Z179,Z179⟩,⟨(R Z1279 u26 26),(R (R Z5467 u86 86) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2275 107),(R (R Z6926 u16 16) u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3319⟩,⟨⟨(R Z403 u70 70),(R Z4860 u96 96),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1591,(R Z5738 u93 93),Z1591,Z1591⟩,⟨(R u113 Z2518 113),(R Z7357 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3614⟩,⟨⟨(R u78 Z814 78),(R Z5016 u96 96),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u45 Z1899 45),(R Z5841 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2726 113),Z3847⟩,⟨⟨Z1042,Z5288,Z1042,Z1042⟩,⟨Z2083,Z6452,Z2083,Z2083⟩,(R (R Z2968 u26 26) u60 60),Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1177 87),Z5358,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2177,(R (R Z6715 u16 16) u70 70),Z2177,Z2177⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z239 65),Z4708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1365,(R (R Z5501 u86 86) u126 126),Z1365,Z1365⟩,⟨(R u109 Z2327 109),(R Z6988 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3397⟩,⟨⟨(R u107 Z547 107),Z4890,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1749,(R (R Z5766 u96 96) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z7635,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3682⟩,⟨⟨(R Z958 u23 23),(R Z5056 u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1996,Z5976,Z1996,Z1996⟩,(R Z2809 u23 23),(R Z4012 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4558 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1193 87),(R Z5388 u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2226 107),Z6812,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u87 Z334 87),Z4780,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1421,(R Z5671 u96 96),Z1421,Z1421⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7182 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3465⟩,⟨⟨Z618,(R Z4937 u86 86),Z618,Z618⟩,⟨(R u43 Z1802 43),(R (R Z5788 u96 96) u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R Z2652 u60 60),Z3756⟩,⟨⟨Z998,(R Z5247 u93 93),Z998,Z998⟩,⟨Z2049,(R Z6108 u16 16),Z2049,Z2049⟩,Z2840,(R Z4084 u96 96)⟩⟩,⟨⟨⟨Z156,(R Z4586 u96 96),Z156,Z156⟩,⟨(R Z1223 u23 23),(R (R Z5452 u86 86) u126 126),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2243 43),Z6872,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z379 u16 16),(R (R Z4811 u86 86) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1490 u30 30),(R (R Z5712 u93 93) u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2495 49),(R Z7332 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3546⟩,⟨⟨(R Z748 u16 16),Z4997,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1876,Z5817,Z1876,Z1876⟩,(R u49 Z2688 49),Z3800⟩,⟨⟨Z1026,(R Z5271 u96 96),Z1026,Z1026⟩,⟨Z2065,Z6296,Z2065,Z2065⟩,Z2885,Z4234⟩⟩,⟨⟨⟨Z185,Z4656,Z185,Z185⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R Z5472 u86 86) u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u45 Z2299 45),(R (R Z6930 u16 16) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3324⟩,⟨⟨Z463,(R Z4864 u96 96),Z463,Z463⟩,⟨Z1617,(R (R Z5745 u93 93) u126 126),Z1617,Z1617⟩,⟨(R u49 Z2523 49),Z7411,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5023,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1925 109),(R Z5848 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2749,Z3861⟩,⟨⟨(R Z1064 u23 23),Z5298,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2088,Z6466,Z2088,Z2088⟩,(R u124 Z2975 124),(R Z4308 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4350 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1098,(R Z5308 u126 126),Z1098,Z1098⟩,⟨Z2094,Z6538,Z2094,Z2094⟩,Z2999⟩,⟨⟨Z191,Z4672,Z191,Z191⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z5481 u86 86),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u45 Z2311 45),(R Z6942 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3351⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4875,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u64 Z1634 64),(R Z5753 u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2530 49),Z7426,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3653⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5034 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,Z5856,Z1956,Z1956⟩,Z2772,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4522 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1182 87),(R Z5372 u93 93),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2204,(R Z6727 u70 70),Z2204,Z2204⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R Z269 u14 14),(R Z4736 u86 86),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1397,(R (R Z5653 u93 93) u96 96),Z1397,Z1397⟩,⟨(R u45 Z2334 45),(R Z7012 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3417⟩,⟨⟨Z565,Z4897,Z565,Z565⟩,⟨Z1769,(R (R Z5772 u96 96) u126 126),Z1769,Z1769⟩,⟨(R u49 Z2588 49),Z7649,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3708⟩,⟨⟨(R u87 Z969 87),(R Z5206 u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2015,Z6006,Z2015,Z2015⟩,Z2818,Z4028⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4568 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1212,(R Z5401 u126 126),Z1212,Z1212⟩,⟨(R u107 Z2232 107),Z6825,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u87 Z345 87),Z4793,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1442 90),Z5694,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7295 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3493⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4950 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1837,Z5795,Z1837,Z1837⟩,(R u124 Z2662 124),Z3762⟩,⟨⟨Z1004,(R Z5256 u126 126),Z1004,Z1004⟩,⟨Z2054,Z6132,Z2054,Z2054⟩,(R u64 Z2849 64),Z4106⟩⟩,⟨⟨⟨Z162,Z4604,Z162,Z162⟩,⟨(R u87 Z1237 87),(R (R Z5459 u86 86) u93 93),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2251 43),(R (R Z6917 u16 16) u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u64 Z3278 64)⟩,⟨⟨Z396,(R Z4847 u126 126),Z396,Z396⟩,⟨Z1576,(R Z5721 u93 93),Z1576,Z1576⟩,⟨(R u113 Z2506 113),(R Z7339 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3581⟩,⟨⟨Z773,(R Z5008 u93 93),Z773,Z773⟩,⟨Z1886,(R Z5826 u126 126),Z1886,Z1886⟩,(R u113 Z2712 113),Z3823⟩,⟨⟨Z1032,Z5277,Z1032,Z1032⟩,⟨Z2076,Z6324,Z2076,Z2076⟩,(R u49 Z2895 49),(R Z4248 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4362 u86 86) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R (R Z5317 u86 86) u96 96),Z1105,Z1105⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6560,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u1 Z195 1),Z4694,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z5490 u86 86),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u109 Z2316 109),(R Z6967 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3373⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4882,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5757 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2550 113),Z7464,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3670⟩,⟨⟨(R Z905 u26 26),Z5041,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1966,(R Z5864 u126 126),Z1966,Z1966⟩,(R (R Z2784 u86 86) u126 126),Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4536 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1186 87),(R Z5376 u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2212 43),(R Z6766 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z300,(R Z4749 u126 126),Z300,Z300⟩,⟨Z1409,(R Z5663 u96 96),Z1409,Z1409⟩,⟨(R u109 Z2357 109),(R Z7056 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3436⟩,⟨⟨(R Z588 u16 16),(R Z4922 u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1780,(R (R Z5777 u96 96) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2617 113),Z7743,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩,⟨⟨Z989,(R (R Z5212 u86 86) u96 96),Z989,Z989⟩,⟨Z2021,(R Z6044 u70 70),Z2021,Z2021⟩,(R u87 Z2822 87),Z4035⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4574 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1216,Z5408,Z1216,Z1216⟩,⟨(R u107 Z2236 107),Z6857,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3255⟩,⟨⟨Z354,(R Z4801 u86 86),Z354,Z354⟩,⟨(R u124 Z1449 124),(R Z5703 u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2482 u128 128),(R Z7322 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3501⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R Z4957 u86 86),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1853,(R Z5805 u126 126),Z1853,Z1853⟩,(R u124 Z2669 124),Z3767⟩,⟨⟨Z1017,(R Z5263 u93 93),Z1017,Z1017⟩,⟨Z2058,Z6204,Z2058,Z2058⟩,Z2863,Z4120⟩⟩,⟨⟨⟨Z173,(R Z4616 u126 126),Z173,Z173⟩,⟨(R Z1275 u26 26),(R (R Z5464 u86 86) u96 96),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2272 107),(R (R Z6921 u16 16) u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 (R Z3289 u60 60) 64)⟩,⟨⟨(R Z400 u70 70),(R (R Z4857 u93 93) u126 126),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1584,(R (R Z5730 u93 93) u126 126),Z1584,Z1584⟩,⟨(R u113 Z2511 113),(R Z7354 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩,⟨⟨(R u78 Z804 78),(R Z5013 u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1890,(R Z5833 u126 126),Z1890,Z1890⟩,(R u113 Z2719 113),Z3830⟩,⟨⟨Z1039,Z5284,Z1039,Z1039⟩,⟨Z2080,Z6372,Z2080,Z2080⟩,Z2946,(R Z4272 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4494,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5323 u86 86),Z1114,Z1114⟩,⟨Z2155,Z6620,Z2155,Z2155⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z231 65),(R Z4703 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1361,(R Z5495 u86 86),Z1361,Z1361⟩,⟨(R u109 Z2323 109),(R Z6978 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3393⟩,⟨⟨(R u43 Z522 43),(R Z4887 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1731,(R Z5762 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z7570,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3677⟩,⟨⟨(R u90 Z924 90),Z5050,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1991 u70 70),Z5960,(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2790,Z3890⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4552 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1190 87),(R Z5381 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2223 43),(R Z6773 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u87 Z329 87),Z4776,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1413,(R Z5667 u96 96),Z1413,Z1413⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7152,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3462⟩,⟨⟨Z614,Z4933,Z614,Z614⟩,⟨(R u43 Z1789 43),(R Z5782 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2649 u60 60),Z3735⟩,⟨⟨Z993,(R Z5218 u86 86),Z993,Z993⟩,⟨Z2046,(R Z6064 u70 70),Z2046,Z2046⟩,Z2830,Z4056⟩⟩,⟨⟨⟨Z141,(R (R Z4582 u96 96) u126 126),Z141,Z141⟩,⟨Z1220,(R Z5417 u126 126),Z1220,Z1220⟩,⟨(R u107 Z2240 107),Z6869,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3262 u128 128)⟩,⟨⟨Z366,(R Z4805 u86 86),Z366,Z366⟩,⟨(R u124 Z1459 124),(R (R Z5709 u93 93) u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2490 49),(R Z7328 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3521⟩,⟨⟨Z724,(R (R Z4964 u86 86) u126 126),Z724,Z724⟩,⟨Z1862,(R Z5812 u126 126),Z1862,Z1862⟩,(R u124 Z2674 124),Z3793⟩,⟨⟨Z1021,(R Z5268 u96 96),Z1021,Z1021⟩,⟨Z2062,(R Z6256 u16 16),Z2062,Z2062⟩,Z2872,Z4222⟩⟩,⟨⟨⟨Z180,Z4636,Z180,Z180⟩,⟨(R u90 Z1283 90),(R (R Z5468 u86 86) u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6927 u16 16) u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3320⟩,⟨⟨(R Z405 u70 70),(R Z4861 u96 96),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R Z1594 u23 23),(R (R Z5741 u93 93) u126 126),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2520 113),(R Z7358 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3615⟩,⟨⟨(R u78 Z816 78),(R Z5017 u96 96),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1913,Z5842,Z1913,Z1913⟩,Z2731,Z3848⟩,⟨⟨Z1050,(R Z5290 u126 126),Z1050,Z1050⟩,⟨Z2085,Z6456,Z2085,Z2085⟩,(R (R Z2970 u26 26) u60 60),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4506 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1178 87),Z5359,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2178,(R Z6719 u70 70),Z2178,Z2178⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z244 u70 70),(R Z4714 u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1367,(R Z5502 u86 86),Z1367,Z1367⟩,⟨(R u109 Z2328 109),(R Z6993 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3399⟩,⟨⟨(R u107 Z548 107),(R Z4892 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1754,(R Z5767 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z7644,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3683⟩,⟨⟨(R Z959 u23 23),(R Z5193 u86 86),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1997,Z5982,Z1997,Z1997⟩,(R Z2810 u23 23),Z4018⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4560 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1194 87),Z5392,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2227 107),Z6819,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨Z335,(R Z4782 u126 126),Z335,Z335⟩,⟨Z1430,(R Z5685 u126 126),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3467⟩,⟨⟨(R u45 Z631 45),(R Z4942 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1815 107),Z5790,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2653 u60 60),Z3758⟩,⟨⟨Z1000,(R Z5248 u96 96),Z1000,Z1000⟩,⟨Z2050,Z6112,Z2050,Z2050⟩,(R u64 Z2842 64),Z4090⟩⟩,⟨⟨⟨Z158,(R Z4588 u96 96),Z158,Z158⟩,⟨(R Z1224 u23 23),(R (R (R Z5454 u86 86) u93 93) u96 96),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2244 43),Z6874,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 Z3268 64)⟩,⟨⟨Z384,(R Z4812 u86 86),Z384,Z384⟩,⟨Z1492,(R (R Z5713 u93 93) u96 96),Z1492,Z1492⟩,⟨(R u49 Z2496 49),(R Z7333 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3553⟩,⟨⟨(R Z749 u16 16),Z4998,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1879,(R Z5821 u126 126),Z1879,Z1879⟩,(R u49 Z2694 49),Z3813⟩,⟨⟨Z1027,(R Z5272 u96 96),Z1027,Z1027⟩,⟨Z2066,Z6300,Z2066,Z2066⟩,(R Z2888 u128 128),Z4236⟩⟩,⟨⟨⟨Z186,Z4658,Z186,Z186⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z5476 u86 86),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u45 Z2301 45),(R Z6933 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3325⟩,⟨⟨Z474,(R (R Z4866 u96 96) u126 126),Z474,Z474⟩,⟨(R u87 Z1618 87),(R Z5746 u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2524 49),Z7413,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5025,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1930 109),Z5849,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2750,Z3866⟩,⟨⟨(R Z1065 u23 23),(R Z5301 u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2089,Z6468,Z2089,Z2089⟩,(R u124 (R u90 Z2976 90) 124),(R (R Z4329 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4352 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1099,Z5309,Z1099,Z1099⟩,⟨Z2095,Z6540,Z2095,Z2095⟩,(R u43 Z3018 43)⟩,⟨⟨Z192,Z4676,Z192,Z192⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z5484 u86 86),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u45 Z2312 45),(R Z6959 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3352⟩,⟨⟨(R u78 Z492 78),Z4877,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u64 Z1643 64),(R Z5754 u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2531 49),Z7430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5035,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1962,(R Z5858 u126 126),Z1962,Z1962⟩,(R Z2781 u126 126),Z3878⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4524 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1183 87),(R Z5373 u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2205,Z6741,Z2205,Z2205⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z270,(R Z4741 u96 96),Z270,Z270⟩,⟨Z1401,(R Z5658 u93 93),Z1401,Z1401⟩,⟨(R u45 Z2335 45),(R Z7016 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3418⟩,⟨⟨Z567,(R Z4899 u126 126),Z567,Z567⟩,⟨Z1775,(R Z5773 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2602 113),Z7667,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3712⟩,⟨⟨(R u87 Z979 87),Z5207,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2017,Z6008,Z2017,Z2017⟩,Z2819,Z4032⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4570 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1213,Z5402,Z1213,Z1213⟩,⟨(R u107 Z2233 107),Z6826,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u87 Z346 87),Z4794,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u124 (R u90 Z1443 90) 124),Z5698,(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,⟨Z2435,(R Z7307 u16 16),Z2435,Z2435⟩,Z3495⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4954 u86 86),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1841,Z5798,Z1841,Z1841⟩,(R u124 Z2663 124),Z3763⟩,⟨⟨Z1006,Z5257,Z1006,Z1006⟩,⟨Z2055,Z6140,Z2055,Z2055⟩,(R u64 Z2851 64),Z4108⟩⟩,⟨⟨⟨Z164,Z4606,Z164,Z164⟩,⟨Z1246,(R (R Z5460 u86 86) u93 93),Z1246,Z1246⟩,⟨(R u107 Z2269 107),(R (R Z6918 u16 16) u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u64 Z3279 64)⟩,⟨⟨Z397,(R (R Z4849 u93 93) u96 96),Z397,Z397⟩,⟨Z1578,(R (R Z5723 u93 93) u126 126),Z1578,Z1578⟩,⟨(R u113 Z2507 113),(R Z7340 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3582⟩,⟨⟨Z774,(R (R Z5010 u93 93) u126 126),Z774,Z774⟩,⟨Z1887,Z5827,Z1887,Z1887⟩,(R u113 Z2713 113),Z3826⟩,⟨⟨Z1034,Z5280,Z1034,Z1034⟩,⟨Z2077,Z6328,Z2077,Z2077⟩,(R u49 Z2902 49),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4364 u86 86) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R Z5319 u86 86),Z1107,Z1107⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6604,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u1 Z200 1),Z4696,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R Z5492 u86 86) u126 126),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u109 Z2319 109),(R Z6972 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3375⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4883,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5759 u96 96) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z7523,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3671⟩,⟨⟨(R Z907 u26 26),(R Z5045 u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1967,Z5865,Z1967,Z1967⟩,(R (R Z2785 u86 86) u126 126),Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4540 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1187 87),(R Z5377 u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2214 43),(R Z6767 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z309,Z4750,Z309,Z309⟩,⟨Z1410,(R Z5664 u96 96),Z1410,Z1410⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7062 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3437⟩,⟨⟨(R Z590 u16 16),(R Z4927 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1781,(R Z5778 u96 96),Z1781,Z1781⟩,⟨Z2626,Z7748,Z2626,Z2626⟩,Z3721⟩,⟨⟨Z990,(R Z5214 u86 86),Z990,Z990⟩,⟨Z2022,(R Z6052 u70 70),Z2022,Z2022⟩,(R u87 Z2823 87),Z4036⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4575 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1217,(R Z5410 u126 126),Z1217,Z1217⟩,⟨(R u107 Z2237 107),Z6863,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3258 u128 128)⟩,⟨⟨Z356,(R (R Z4802 u86 86) u93 93),Z356,Z356⟩,⟨(R u90 Z1453 90),Z5704,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R Z2484 u128 128),(R Z7325 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3503⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R Z4959 u86 86),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1858,Z5807,Z1858,Z1858⟩,(R u124 Z2671 124),Z3769⟩,⟨⟨Z1018,(R Z5264 u93 93),Z1018,Z1018⟩,⟨Z2059,(R Z6236 u16 16),Z2059,Z2059⟩,Z2867,(R Z4212 u93 93)⟩⟩,⟨⟨⟨Z177,Z4626,Z177,Z177⟩,⟨(R Z1276 u26 26),(R (R Z5465 u86 86) u96 96),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2273 107),(R (R Z6922 u16 16) u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3317⟩,⟨⟨(R Z401 u70 70),(R Z4858 u93 93),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1585,(R (R Z5736 u93 93) u126 126),Z1585,Z1585⟩,⟨(R u113 Z2513 113),(R Z7355 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3608⟩,⟨⟨(R u78 Z805 78),(R Z5014 u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u45 Z1892 45),Z5834,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113),Z3842⟩,⟨⟨Z1040,Z5286,Z1040,Z1040⟩,⟨Z2081,Z6404,Z2081,Z2081⟩,Z2952,(R Z4274 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1175 87),(R (R Z5325 u86 86) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2175,Z6624,Z2175,Z2175⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z232 65),(R Z4704 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1362,(R (R Z5497 u86 86) u126 126),Z1362,Z1362⟩,⟨(R u109 Z2325 109),(R Z6980 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3394⟩,⟨⟨(R u43 Z531 43),Z4888,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1742,(R Z5763 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2555 113),Z7574,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3679⟩,⟨⟨(R Z932 u86 86),(R Z5052 u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1993 u70 70),(R Z5968 u16 16),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2793,(R Z4008 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4554 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1191 87),Z5384,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2224 43),Z6787,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z330,Z4778,Z330,Z330⟩,⟨Z1418,(R Z5668 u96 96),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3463⟩,⟨⟨Z615,(R Z4935 u126 126),Z615,Z615⟩,⟨(R u43 Z1792 43),(R (R Z5784 u96 96) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R Z2650 u60 60),Z3737⟩,⟨⟨Z994,(R (R Z5220 u86 86) u126 126),Z994,Z994⟩,⟨Z2047,(R Z6070 u70 70),Z2047,Z2047⟩,(R u87 Z2831 87),(R Z4080 u93 93)⟩⟩,⟨⟨⟨Z149,(R (R Z4583 u96 96) u126 126),Z149,Z149⟩,⟨Z1221,(R (R Z5444 u86 86) u96 96),Z1221,Z1221⟩,⟨(R u107 Z2241 107),Z6870,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3263⟩,⟨⟨(R Z377 u16 16),(R Z4808 u86 86),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1477,(R (R Z5710 u93 93) u96 96),Z1477,Z1477⟩,⟨(R u49 Z2491 49),(R Z7329 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3522⟩,⟨⟨(R Z746 u16 16),(R Z4965 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1863,Z5813,Z1863,Z1863⟩,Z2677,Z3794⟩,⟨⟨Z1022,(R Z5269 u96 96),Z1022,Z1022⟩,⟨Z2063,(R Z6264 u16 16),Z2063,Z2063⟩,Z2878,Z4224⟩⟩,⟨⟨⟨Z183,(R Z4642 u126 126),Z183,Z183⟩,⟨(R u90 Z1284 90),(R (R Z5469 u86 86) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2277 107),(R (R Z6928 u16 16) u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3321⟩,⟨⟨(R u1 Z414 1),(R Z4862 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1615 87),(R Z5742 u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2521 113),(R Z7377 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3616⟩,⟨⟨(R u78 Z818 78),(R (R Z5019 u96 96) u126 126),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u109 Z1918 109),(R Z5845 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2734,Z3854⟩,⟨⟨Z1051,Z5291,Z1051,Z1051⟩,⟨Z2086,Z6462,Z2086,Z2086⟩,(R Z2971 u26 26),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4514 u93 93) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1179 87),(R (R Z5363 u93 93) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2201,(R Z6724 u70 70),Z2201,Z2201⟩,(R u124 Z3092 124)⟩,⟨⟨Z263,(R Z4716 u126 126),Z263,Z263⟩,⟨Z1371,(R (R Z5504 u86 86) u126 126),Z1371,Z1371⟩,⟨(R u45 Z2330 45),(R Z6994 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3412⟩,⟨⟨(R u107 Z551 107),Z4893,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1755,(R Z5768 u96 96),Z1755,Z1755⟩,⟨Z2575,Z7645,Z2575,Z2575⟩,Z3684⟩,⟨⟨Z960,(R Z5197 u93 93),Z960,Z960⟩,⟨Z2002,Z5984,Z2002,Z2002⟩,Z2815,Z4020⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4562 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1197 87),Z5393,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2228 107),Z6822,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u87 Z336 87),Z4783,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5686,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7234,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3488⟩,⟨⟨(R u45 Z633 45),Z4946,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1818 107),Z5791,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2654 u60 60),Z3759⟩,⟨⟨Z1001,Z5250,Z1001,Z1001⟩,⟨Z2051,Z6116,Z2051,Z2051⟩,Z2844,Z4092⟩⟩,⟨⟨⟨Z159,Z4590,Z159,Z159⟩,⟨(R Z1225 u23 23),(R (R Z5455 u86 86) u93 93),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u43 Z2246 43),(R (R Z6901 u16 16) u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 Z3272 64)⟩,⟨⟨Z386,(R Z4839 u96 96),Z386,Z386⟩,⟨Z1572,(R (R (R Z5715 u93 93) u96 96) u126 126),Z1572,Z1572⟩,⟨(R u49 Z2499 49),(R Z7336 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3555⟩,⟨⟨Z750,(R Z5000 u126 126),Z750,Z750⟩,⟨Z1882,Z5822,Z1882,Z1882⟩,(R u49 Z2699 49),Z3818⟩,⟨⟨Z1028,(R Z5273 u96 96),Z1028,Z1028⟩,⟨Z2067,Z6304,Z2067,Z2067⟩,(R Z2890 u128 128),Z4238⟩⟩,⟨⟨⟨Z188,Z4660,Z188,Z188⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5477 u86 86),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u45 Z2306 45),(R Z6934 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3326⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4867 u96 96),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z5748 u93 93) u126 126),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u49 Z2526 49),Z7415,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5027 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,(R Z5852 u126 126),Z1943,Z1943⟩,Z2754,Z3868⟩,⟨⟨(R Z1068 u23 23),Z5303,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2090,Z6472,Z2090,Z2090⟩,(R u124 Z2986 124),(R (R Z4330 u86 86) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21012 ok21012)
