import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s29484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561319952468) (lf 57349) (lf 57349)) (node (lf 128654337392778) (lf 954873081829687368) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085556937) (lf 918829986595848236) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712114419) (lf 1153037515835310142) (lf 16712114419) (lf 16712114419))) (node (node (lf 7379454317793767399556) (lf 107213658521640) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416606373) (lf 7379481339386699038744) (lf 12416606373) (lf 12416606373)) (node (lf 15101272277) (lf 9150485876150976970798) (lf 15101272277) (lf 15101272277)) (node (lf 115457101795695841518534718) (lf 6789167512429386874900) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237015) (lf 136350381572160) (lf 1237015) (lf 1237015)) (node (lf 69823350956079) (lf 756691602709479454) (lf 69823350956079) (lf 69823350956079)) (node (lf 827459) (lf 1117004865827602490) (lf 827459) (lf 827459)) (node (lf 3326247) (lf 7231979454286396899370) (lf 3326247) (lf 3326247))) (node (node (lf 10773348921001831055364) (lf 86871082631198) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485861384) (lf 9150512888952648220702) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846250155) (lf 9372062994310682837068) (lf 16846250155) (lf 16846250155)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 878297595049787416) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 116557897236564) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 113254932676652) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 7010555456314998652936) (lf 17114783987) (lf 17114783987))) (node (node (lf 96216999387275) (lf 136352529055788) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855654) (lf 9371765728147973521432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007691) (lf 1008906378532044854) (lf 1007691) (lf 1007691)) (node (lf 70926889590881) (lf 7010555471708161441828) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1677893641) (lf 927853686511222860) (lf 1677893641) (lf 1677893641)) (node (lf 105015575691422) (lf 1008893184392396830) (lf 105015575691422) (lf 105015575691422)) (node (lf 7852597349) (lf 1008916274136809536) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 7231979457584931782704) (lf 3424567) (lf 3424567))) (node (node (lf 127005875314855) (lf 1008898685172187176) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893214411) (lf 927833887449907240) (lf 13893214411) (lf 13893214411)) (node (lf 69826438094895) (lf 1144050653250683000) (lf 69826438094895) (lf 69826438094895)) (lf 3178857))) (node (node (node (lf 10134560903) (lf 1116999920173121560) (lf 10134560903) (lf 10134560903)) (node (lf 105015105904807) (lf 7600770210677578252312) (lf 105015105904807) (lf 105015105904807)) (node (lf 974937) (lf 112158508154924) (lf 974937) (lf 974937)) (node (lf 113643749955257345633878072) (lf 765693303332175884) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7600842271574581174406) (lf 100066497396790) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 66524816023607) (lf 83571205734424) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956932425629850) (lf 900819989354315830) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 6789167522324991524902) (lf 3547567) (lf 3547567))) (node (node (lf 1302683) (lf 1144027568137027662) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 7822239229252087496734) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1117009263874179136) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 9445615775728450175038) (lf 3195205) (lf 3195205))) (node (node (lf 57728185999399) (lf 95667175768110) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062963875027697860) (lf 954855485616898088) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17248936169) (lf 1004403882979688484) (lf 17248936169) (lf 17248936169)) (lf 3473785))) (node (node (node (lf 110510650499207) (lf 927848736225869854) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416605737) (lf 9371702677753190219800) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826967) (lf 9150404811357684154414) (lf 1826967) (lf 1826967)) (node (lf 8255266875) (lf 855781789896425484) (lf 8255266875) (lf 8255266875))) (node (node (lf 46730922074117) (lf 136352529055802) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622809) (lf 9150512885654113337368) (lf 16711622809) (lf 16711622809)) (node (lf 1040479) (lf 109955995140154) (lf 1040479) (lf 1040479)) (node (lf 3522841) (lf 9445561719338782097446) (lf 3522841) (lf 3522841))) (node (node (lf 4362330137) (lf 139651063988348) (lf 4362330137) (lf 4362330137)) (node (lf 4899528711) (lf 954849988058808350) (lf 4899528711) (lf 4899528711)) (node (lf 15638257833) (lf 1008916276016054344) (lf 15638257833) (lf 15638257833)) (lf 3457359)) (node (node (lf 97318121808009) (lf 1144014370574942262) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125265038) (lf 918826691282436136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153052362329948336) (lf 1098994318964588586) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 136349106503747) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 1144024266179592264) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 1116988373152940076) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712114389) (lf 7010501413119470108680) (lf 16712114389) (lf 16712114389))) (node (node (lf 11476787339) (lf 1008913530189774888) (lf 11476787339) (lf 11476787339)) (node (lf 1515685) (lf 9150368770466037219352) (lf 1515685) (lf 1515685)) (node (lf 15101272265) (lf 9150503890549486485550) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099734106334) (lf 9445588731040941719572) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3691175943) (lf 8322048064) (lf 3691175943) (lf 3691175943)) (node (lf 69823216705591) (lf 7822176178857304195102) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925349) (lf 1008922871206674490) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 8707746001783609655338) (lf 3359023) (lf 3359023))) (node (node (lf 1026913085091496068) (lf 86871082795038) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443769540) (lf 9371900839435329765406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792478765) (lf 1008919574550937678) (lf 68726792478765) (lf 68726792478765)) (lf 3375457))) (node (node (node (lf 10000343173) (lf 107212584730648) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585063) (lf 1144037460319125600) (lf 61027123585063) (lf 61027123585063)) (node (lf 102762089264516544363790356) (lf 8322023468) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372063017957968363702) (lf 7231952413996934955016) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 113809185431687) (lf 95668450885678) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802505339063) (lf 927825091356999704) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827037) (lf 900819985864589366) (lf 1827037) (lf 1827037)) (node (lf 17249067257) (lf 7010564478907416199204) (lf 17249067257) (lf 17249067257))) (node (node (lf 84628054252196339615170568) (lf 954875284275494988) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362592313) (lf 6715398556030482104350) (lf 4362592313) (lf 4362592313)) (node (lf 7852564549) (lf 927853678659469376) (lf 7852564549) (lf 7852564549)) (node (lf 3440955) (lf 9445615768031868780592) (lf 3440955) (lf 3440955))) (node (node (lf 8486322024707362447522) (lf 100065222246444) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388921925) (lf 92367298592808) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 116009885581324) (lf 17114718439) (lf 17114718439)) (lf 3391851))) (node (node (node (lf 11208417415) (lf 1144021517937393688) (lf 11208417415) (lf 11208417415)) (node (lf 105015105872015) (lf 711652312329994264) (lf 105015105872015) (lf 105015105872015)) (node (lf 581655) (lf 1008922871206674476) (lf 581655) (lf 581655)) (node (lf 141303956054201) (lf 855774093314916364) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 114910844559497) (lf 927848737836482614) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737953443865) (lf 7822320290746845429784) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389402717) (lf 9150503894947532996662) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 8707628905994274553894) (lf 3293449) (lf 3293449))) (node (node (lf 10671579275) (lf 1117015863829921888) (lf 10671579275) (lf 10671579275)) (node (lf 117111747322053) (lf 9371765731446508404766) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 123153624596544) (lf 15638257831) (lf 15638257831)) (node (lf 3408201) (lf 9445831948510564352062) (lf 3408201) (lf 3408201))) (node (node (lf 31338833158153) (lf 1008901983707070510) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806791) (lf 918826688061112360) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248936113) (lf 950356289807319082) (lf 17248936113) (lf 17248936113)) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 1008913529518686238) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702673) (lf 83567179038744) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002143725928598) (lf 1116988373153038382) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926889558125) (lf 1062953972912341004) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268876947) (lf 109962102112320) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751532957909034) (lf 9150539907251877609496) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2089183) (lf 123151745286202) (lf 2089183) (lf 2089183)) (node (lf 3490079) (lf 9445669805729839185958) (lf 3490079) (lf 3490079))) (node (node (lf 158333969612824) (lf 819738704729260056) (lf 158333969612824) (lf 158333969612824)) (node (lf 13893165191) (lf 1144001175226941470) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899593) (lf 1144024264971616328) (lf 136904835899593) (lf 136904835899593)) (lf 3391829)) (node (node (lf 8560118009301034123428) (lf 123154966773818) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 53331750412365) (lf 927833890537193512) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 1004403883784994864) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212585435160)))) (node (node (node (node (lf 1335431) (lf 139651064135806) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 112159850725452) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399313) (lf 1008906378532012076) (lf 14027399313) (lf 14027399313)) (node (lf 8523817079) (lf 9445480638052814864392) (lf 8523817079) (lf 8523817079))) (node (node (lf 909820593553129611) (lf 10939269164) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 2007205) (lf 819738699360550936) (lf 2007205) (lf 2007205)) (node (lf 14564270233) (lf 9150593962542034059310) (lf 14564270233) (lf 14564270233)) (node (lf 9408965512754617893054) (lf 8560036937906308562980) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12282175639) (lf 918844288233209928) (lf 12282175639) (lf 12282175639)) (node (lf 34638307647519) (lf 9371702681051725103134) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990887) (lf 123153624596538) (lf 1990887) (lf 1990887)) (node (lf 3506479) (lf 7010564485504485965872) (lf 3506479) (lf 3506479))) (node (node (lf 56628540203047) (lf 1008893187614048286) (lf 56628540203047) (lf 56628540203047)) (node (lf 8560262142083443769480) (lf 1116979577328959518) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726093) (lf 1008922873085821012) (lf 15906726093) (lf 15906726093)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 918841536568459288) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 6198817661073102192664) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470204565) (lf 954873077803057196) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621122617) (lf 9445561702846107680776) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 96217938911371) (lf 954870335063883822) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 83571205685272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 1008906378532094006) (lf 1810587) (lf 1810587)) (node (lf 141304291852512) (lf 8707691955289546227748) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 972878684850667668) (lf 112161125793868) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8657575985) (lf 7822203200455068467230) (lf 8657575985) (lf 8657575985)) (node (lf 15638241477) (lf 112158508154944) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 8707718987882426777656) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 112159850332204) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 9150368779262130241576) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 129757338238988) (lf 17114718383) (lf 17114718383)) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 107212987269150) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715651750) (lf 6715371531134182948888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827033) (lf 123153624596524) (lf 1827033) (lf 1827033)) (node (lf 9445854497302812229816) (lf 828755793682972684) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 936845489248256136) (lf 10939269178) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416639145) (lf 9371846792941266337816) (lf 12416639145) (lf 12416639145)) (node (lf 15101305045) (lf 9150512902146787754038) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 7674638259462424887334) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 123153624596547) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 954849988058759198) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 139646433460288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244363)) (node (node (lf 57728185999369) (lf 100065222279222) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 1116985074618204200) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248919761) (lf 1004403883382341674) (lf 17248919761) (lf 17248919761)) (lf 3441021))) (node (node (node (lf 110511187435657) (lf 107212987924510) (lf 110511187435657) (lf 110511187435657)) (node (lf 32439284424723) (lf 954846689523761176) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120901717) (lf 918829986595995694) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227553884) (lf 6494001589552452780046) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1253525) (lf 113260637044800) (lf 1253525) (lf 1253525)) (node (lf 35738356244535) (lf 1008889887736987672) (lf 35738356244535) (lf 35738356244535)) (node (lf 106390194929471084095537232) (lf 927851479636181050) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178789) (lf 8707655929791062081578) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 918817896531591192) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 9150485867354883948574) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638012073) (lf 8265096220299510841420) (lf 15638012073) (lf 15638012073)) (lf 3539285)) (node (node (lf 8560118009301034107016) (lf 109960827043904) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027448525) (lf 1008898683830009896) (lf 14027448525) (lf 14027448525)) (node (lf 68727329415253) (lf 1153044111965552688) (lf 68727329415253) (lf 68727329415253)) (lf 107214598701110)))) (node (node (node (node (lf 7158066364012550996100) (lf 878294296514854936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1117005966950203470) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 123151745237036) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 8560054936911655288840) (lf 7986798647) (lf 7986798647))) (node (node (lf 43432789794823) (lf 123156241842220) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339772796967) (lf 7822239225953552613400) (lf 31339772796967) (lf 31339772796967)) (node (lf 761939) (lf 1144009971320455214) (lf 761939) (lf 761939)) (node (lf 70927023841345) (lf 7010528450110397169700) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12282224791) (lf 1008916280780783688) (lf 12282224791) (lf 12282224791)) (node (lf 105015642808479) (lf 86865713922078) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925283) (lf 139646433460282) (lf 1925283) (lf 1925283)) (node (lf 3309875) (lf 8560118009296671146032) (lf 3309875) (lf 3309875))) (node (node (lf 88859811120682653817520134) (lf 92368640770088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181279307) (lf 92362869407784) (lf 7181279307) (lf 7181279307)) (node (lf 69826438324271) (lf 1144030862041382996) (lf 69826438324271) (lf 69826438324271)) (lf 3195235))) (node (node (node (lf 2617368583) (lf 954870333587488792) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155303) (lf 711652307900809240) (lf 105015240155303) (lf 105015240155303)) (node (lf 9002984002601856041108) (lf 1144024264971190316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445950943288) (lf 8560172030501967134728) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 113811198828687) (lf 95668451377198) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653868811560468630) (lf 927825091357048856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 7527172402059630149686) (lf 1728667) (lf 1728667)) (node (lf 3252619) (lf 8781505953182282924068) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 954876383787122766) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 819741997492781086) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1117005965339246656) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 9445615772429915291704) (lf 3473729) (lf 3473729))) (node (node (lf 57727112241189) (lf 136349106503724) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 9150404808059149271080) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960233) (lf 950352990869733412) (lf 16040960233) (lf 16040960233)) (lf 3375481))) (node (node (node (lf 9740205152083657170950) (lf 89620801388574) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1450033) (lf 7822176175558769311768) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 139646433460268) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 828759092217905164) (lf 2056315) (lf 2056315))) (node (node (lf 3422773267) (lf 113262784528442) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297257) (lf 9150503878454858579992) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810645) (lf 9150593966940080570422) (lf 1810645) (lf 1810645)) (node (lf 3408153) (lf 7010591501604692099110) (lf 3408153) (lf 3408153))) (node (node (lf 999903581552459926) (lf 136350381604984) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 1144001175226892318) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004648) (lf 7822347338732888768584) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490125)) (node (node (lf 128104447402149) (lf 954863186225037366) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858267791) (lf 9150485872852442087464) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248886961) (lf 1044951123436044330) (lf 17248886961) (lf 17248886961)) (lf 3359103))) (node (node (node (lf 7379382255801213173892) (lf 107213658357800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282388627) (lf 1143997876691894296) (lf 12282388627) (lf 12282388627)) (node (lf 6510288921) (lf 1116988373153087534) (lf 6510288921) (lf 6510288921)) (node (lf 115457138711704186634747998) (lf 7231952417295469838350) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14295441557) (lf 123151745286179) (lf 14295441557) (lf 14295441557)) (node (lf 35738356211759) (lf 1143997876692549656) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214564942040) (lf 109959484866618) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 7231952432688632627242) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 1116976280136253464) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877828) (lf 8265060166213724373022) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742795) (lf 9150593979034708475980) (lf 7315742795) (lf 7315742795)) (lf 3473751)) (node (node (lf 32438747488267) (lf 123154966773824) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858284177) (lf 1144006672785571880) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727329300565) (lf 1153037515432656952) (lf 68727329300565) (lf 68727329300565)) (lf 109964250185800))))) (node (node (node (node (node (lf 155655) (lf 123156242235488) (lf 155655) (lf 155655)) (node (lf 26941055131685) (lf 1008916277358231624) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432137) (lf 927837185984806956) (lf 14027432137) (lf 14027432137)) (node (lf 16443662549) (lf 1153044112905076798) (lf 16443662549) (lf 16443662549))) (node (node (lf 1138699) (lf 1008898681950502947) (lf 1138699) (lf 1138699)) (node (lf 1466533) (lf 7527055291976643887128) (lf 1466533) (lf 1466533)) (node (lf 14564368585) (lf 900815591307804718) (lf 14564368585) (lf 14564368585)) (node (lf 141304358985975) (lf 7010528441314304147476) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 2080579607) (lf 136352529055808) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 756691603112132638) (lf 69823350956063) (lf 69823350956063)) (node (lf 942183) (lf 1144026463994478650) (lf 942183) (lf 942183)) (node (lf 3424553) (lf 7674701312056231444522) (lf 3424553) (lf 3424553))) (node (node (lf 10773348923200854310916) (lf 783713206245113886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514274869385) (lf 927828392979054622) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 1144026463994871884) (lf 15772246187) (lf 15772246187)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 819744752580083736) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 1144030863249358932) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 116553870213164) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 8707655911099364409352) (lf 16577880247) (lf 16577880247))) (node (node (lf 113809185431691) (lf 10939760684) (lf 113809185431691) (lf 113809185431691)) (node (lf 93696104730989123407855638) (lf 83567179153432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 614427) (lf 1116992771199549494) (lf 614427) (lf 614427)) (node (lf 70926889590849) (lf 8560081973902582349860) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 3825410069) (lf 954875276826345507) (lf 3825410069) (lf 3825410069)) (node (lf 139650796011694) (lf 1116979577059901470) (lf 139650796011694) (lf 139650796011694)) (node (lf 7047258149) (lf 1117002666804314176) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 8707718983484380266544) (lf 3506487) (lf 3506487))) (node (node (lf 127004935774343) (lf 1116985076229275688) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758980235) (lf 954855485616783400) (lf 13758980235) (lf 13758980235)) (node (lf 13503516619794991923246) (lf 116009886015530) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3211625))) (node (node (node (lf 11208302727) (lf 89620399226904) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 7822131139562495524888) (lf 96218744414351) (lf 96218744414351)) (node (lf 729111) (lf 1008919572671741996) (lf 729111) (lf 729111)) (node (lf 141303956283609) (lf 765702099425329164) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 97316511015049) (lf 107214598045750) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772715033) (lf 1143997876692058136) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 7600977392753112088630) (lf 1810525) (lf 1810525)) (node (lf 3358983) (lf 7010528451209908797478) (lf 3358983) (lf 3358983))) (node (node (lf 1269907) (lf 1008922875703066708) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 8264961087021922041886) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 116556554731584) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 9445669818923978719294) (lf 3293509) (lf 3293509))) (node (node (lf 31339370061861) (lf 95667175817262) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970472298815690) (lf 1008898681950650408) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040927441) (lf 1062972118612672548) (lf 16040927441) (lf 16040927441)) (lf 3506553))) (node (node (node (lf 92919001325703) (lf 954852741804097566) (lf 92919001325703) (lf 92919001325703)) (node (lf 1369129474381414440) (lf 783709901133545496) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2023623) (lf 95661807058990) (lf 2023623) (lf 2023623)) (node (lf 17114816755) (lf 855785088431357964) (lf 17114816755) (lf 17114816755))) (node (node (lf 1243006692703223812) (lf 13087244346) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136901614182553) (lf 927825094444171288) (lf 136901614182553) (lf 136901614182553)) (node (lf 778271) (lf 112155286831162) (lf 778271) (lf 778271)) (node (lf 3359007) (lf 7231979452087373643814) (lf 3359007) (lf 3359007))) (node (node (lf 6509813785) (lf 711652313672171544) (lf 6509813785) (lf 6509813785)) (node (lf 98531217785703672605851654) (lf 1008893184392560670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 9371954905720602493000) (lf 136904835915977) (lf 136904835915977)) (lf 3490127)) (node (node (lf 128104984289445) (lf 9664200762) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092016033906830) (lf 9371864816135868874792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153052362061512880) (lf 1153037514493132842) (lf 1153052362061512880) (lf 1153052362061512880)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 136352529252472) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 954875280852942924) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432081) (lf 95665833492524) (lf 14027432081) (lf 14027432081)) (node (lf 16443547861) (lf 9445471630853560107016) (lf 16443547861) (lf 16443547861))) (node (node (lf 13624270987) (lf 1116985077504344104) (lf 13624270987) (lf 13624270987)) (node (lf 1515669) (lf 783709906368053272) (lf 1515669) (lf 1515669)) (node (lf 16711950553) (lf 918829989817319470) (lf 16711950553) (lf 16711950553)) (node (lf 9445881521099733975230) (lf 7674728321559367811092) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10268893331) (lf 13087244352) (lf 10268893331) (lf 10268893331)) (node (lf 34638576082975) (lf 8264898036627138740254) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876163) (lf 1117009263874179130) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 9445615764733333897258) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 900806796556959774) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 9150593953745941037086) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 59930564993069) (lf 9371954909019137376334) (lf 59930564993069) (lf 59930564993069)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 89620398735384) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 136349106536568) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 139646432968748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 7674674271766769500168) (lf 2039929) (lf 2039929))) (node (node (lf 96217938927759) (lf 107214061174830) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015642841255) (lf 954846689523875864) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810643) (lf 918834384642506806) (lf 1810643) (lf 1810643)) (node (lf 141304358969569) (lf 7010591500505180471332) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 84122774184073) (lf 1008918477656555596) (lf 84122774184073) (lf 84122774184073)) (node (lf 8657575999) (lf 783713200473751582) (lf 8657575999) (lf 8657575999)) (node (lf 7852564517) (lf 954875276826345536) (lf 7852564517) (lf 7852564517)) (node (lf 3473723) (lf 9445795912016963928112) (lf 3473723) (lf 3473723))) (node (node (lf 8486285992611741450374) (lf 9664151596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710789) (lf 1144006672784916520) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 122606955347980) (lf 16040911055) (lf 16040911055)) (lf 3178861))) (node (node (node (lf 13356032135) (lf 756694358199435294) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 9371657641756916432920) (lf 131404458746023) (lf 131404458746023)) (node (lf 974871) (lf 116556554731564) (lf 974871) (lf 974871)) (node (lf 136904835801273) (lf 1062939679260966924) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 96766755192968) (lf 1008906383028650038) (lf 96766755192968) (lf 96766755192968)) (node (lf 66524816023593) (lf 8265042148516679974936) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820749) (lf 918834387863830582) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 9445498668943998795814) (lf 3195149) (lf 3195149))) (node (node (lf 1269909) (lf 1117015865977405536) (lf 1269909) (lf 1269909)) (node (lf 117111478853765) (lf 86865714036766) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1144037459110920256) (lf 16040911015) (lf 16040911015)) (node (lf 3424585) (lf 9002947964452679057476) (lf 3424585) (lf 3424585))) (node (node (lf 57728185999397) (lf 1116988374764159022) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806735) (lf 927833887450071080) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040730801) (lf 1004399485335765034) (lf 16040730801) (lf 16040730801)) (lf 3375485))) (node (node (node (lf 110510650499205) (lf 1116982328389730334) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879653521) (lf 900803493190008856) (lf 11879653521) (lf 11879653521)) (node (lf 1777753) (lf 95665833590830) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 1071961172301299724) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1220755) (lf 109964249595968) (lf 1220755) (lf 1220755)) (node (lf 11585104751532957909018) (lf 954846692208443416) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826975) (lf 136347495432250) (lf 1826975) (lf 1826975)) (node (lf 3178785) (lf 6789194546121779052586) (lf 3178785) (lf 3178785))) (node (node (lf 158336117375006) (lf 83572547862552) (lf 158336117375006) (lf 158336117375006)) (node (lf 1646665) (lf 7600959365160463040542) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 7822347340931912024140) (lf 136904835899561) (lf 136904835899561)) (lf 3424597)) (node (node (lf 8560081976655523119240) (lf 136349106503738) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750412361) (lf 8265096200508301541416) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 1004407182319927344) (lf 2007157) (lf 2007157)) (lf 107212988088350)))) (node (node (node (node (lf 1597575) (lf 734173610880778264) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 1144026465202847820) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206673) (lf 1116992771199516716) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 6494019600652427411464) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206988890263601156) (lf 4496818220) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 2007189) (lf 7379517368183718068248) (lf 2007189) (lf 2007189)) (node (lf 16711884953) (lf 1008901982364893230) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 9445480653445977653284) (lf 2105473) (lf 2105473))) (node (node (lf 10671546515) (lf 927851487487967304) (lf 10671546515) (lf 10671546515)) (node (lf 69823216672815) (lf 783713199668428830) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892547) (lf 1144037459110920250) (lf 1892547) (lf 1892547)) (node (lf 3522863) (lf 7010591507102250238000) (lf 3522863) (lf 3522863))) (node (node (lf 88858040197222780681601030) (lf 1116979578671136798) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560262142083443753096) (lf 9372062969021915398174) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676941) (lf 9371954912317672259668) (lf 15906676941) (lf 15906676941)) (lf 3514795))) (node (node (node (lf 882795696851320965) (lf 927825091357073432) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 91277957943850287122137102) (lf 711652306961285144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002018649834406084) (lf 1008916274136809516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077753) (lf 7674701293364533772296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 113810124955787) (lf 1008901984982138926) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651925142) (lf 1143997876692008984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1116992771199598646) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 9445561718239270469668) (lf 3162371) (lf 3162371))) (node (node (lf 7969822186296669536392) (lf 112163273277516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11806492703664705568816) (lf 8264925058224903012382) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15638241445) (lf 1144026463994478656) (lf 15638241445) (lf 15638241445)) (node (lf 3375425) (lf 8781505964177399201848) (lf 3375425) (lf 3375425))) (node (node (lf 26940786663461) (lf 113259361976364) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458639373) (lf 783718702461075496) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 140752454680588) (lf 16040714415) (lf 16040714415)) (lf 3178869))) (node (node (node (lf 9740061028098481635332) (lf 878297595452440606) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8781442908838841073806) (lf 756688304577249304) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777863) (lf 1144037459110920236) (lf 1777863) (lf 1777863)) (node (lf 9187586568371679461560) (lf 855777391849848844) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 114361021636744) (lf 13086752826) (lf 114361021636744) (lf 114361021636744)) (node (lf 12416639129) (lf 7600977376260437671960) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 927841587118587958) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 8560081975002093977638) (lf 3227925) (lf 3227925))) (node (node (lf 86441664369572064459407374) (lf 123158389555296) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7822338331541218279556) (lf 1008893184392511518) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 7822338331533634011208) (lf 1908841) (lf 1908841)) (lf 3375437)) (node (node (lf 89462576903014139050622984) (lf 100065222328374) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 100949364644900102929465358) (lf 92367298756648) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248919729) (lf 950363986388828202) (lf 17248919729) (lf 17248919729)) (lf 3473789))) (node (node (node (lf 110512261177481) (lf 1144003926154002462) (lf 110512261177481) (lf 110512261177481)) (node (lf 63225878470707) (lf 1008889885857513496) (lf 63225878470707) (lf 63225878470707)) (node (lf 5973385241) (lf 927837185984954414) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050675347548) (lf 6494019603950962294798) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14295441557) (lf 113262784528448) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244527) (lf 9371954879332323426328) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345441489) (lf 954873077803057210) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195173) (lf 8781442906086034505770) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 927825095786348568) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 900806795214782494) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835670185) (lf 9150539935839179931724) (lf 136904835670185) (lf 136904835670185)) (lf 3359063)) (node (node (lf 1400875) (lf 112159850332224) (lf 1400875) (lf 1400875)) (node (lf 114912858316945) (lf 9371954888128416448552) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727597867109) (lf 855785089840693304) (lf 68727597867109) (lf 68727597867109)) (lf 13087408186)))) (node (node (node (node (lf 872488965) (lf 89620398571544) (lf 872488965) (lf 872488965)) (node (lf 34637904994343) (lf 113259362353230) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728707) (lf 8321974316) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 8781415865796572561416) (lf 17114800375) (lf 17114800375))) (node (node (lf 43433863667727) (lf 123151745310764) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638441930791) (lf 8264961083723387158552) (lf 34638441930791) (lf 34638441930791)) (node (lf 761931) (lf 100059853570102) (lf 761931) (lf 761931)) (node (lf 70927023808609) (lf 8707628904894762926116) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12282159239) (lf 1117002671837872200) (lf 12282159239) (lf 12282159239)) (node (lf 140200551833775) (lf 900806791724892190) (lf 140200551833775) (lf 140200551833775)) (node (lf 1990851) (lf 918844280247222336) (lf 1990851) (lf 1990851)) (node (lf 3326259) (lf 8707691961886615994416) (lf 3326259) (lf 3326259))) (node (node (lf 100617059377319) (lf 819747500822282280) (lf 100617059377319) (lf 100617059377319)) (node (lf 5167996939) (lf 92363272060968) (lf 5167996939) (lf 5167996939)) (node (lf 61030076637231) (lf 1117015861212676192) (lf 61030076637231) (lf 61030076637231)) (lf 3228003))) (node (node (node (lf 4765048839) (lf 1008895936929988632) (lf 4765048839) (lf 4765048839)) (node (lf 97318524477583) (lf 711652308303462424) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002017000365523092) (lf 927853678659469356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950812216) (lf 9445615746041636225032) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6420178585566483398790) (lf 107214061666350) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1515577) (lf 954846689523925016) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 7600959378354602573878) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 9445588739837034741796) (lf 3293443) (lf 3293443))) (node (node (lf 3959676955) (lf 1008919579315667022) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 819741997895434270) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 113258019799104) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 7674728344649111994430) (lf 3506497) (lf 3506497))) (node (node (lf 31339370061863) (lf 9664692268) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323589) (lf 819747499480105000) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248936173) (lf 1004396186398179364) (lf 17248936173) (lf 17248936173)) (lf 3408249))) (node (node (node (lf 9740205152083657170948) (lf 107212987432990) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941189365801) (lf 8264898033328603856920) (lf 26941189365801) (lf 26941189365801)) (node (lf 2023635) (lf 819750793585803310) (lf 2023635) (lf 2023635)) (node (lf 8523849851) (lf 855780690384781324) (lf 8523849851) (lf 8523849851))) (node (node (lf 7748434236364146507923) (lf 116561319460922) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 918817895189413912) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810637) (lf 1008906380411404342) (lf 1810637) (lf 1810637)) (node (lf 3424537) (lf 7231952430489609371686) (lf 3424537) (lf 3424537))) (node (node (lf 999903581552459918) (lf 136352529088632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 900806791725056030) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 8265069196502723313736) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359055)) (node (node (lf 97318121824393) (lf 1008906381753581622) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297862) (lf 7822338313941447966760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248690353) (lf 1062965521945559082) (lf 17248690353) (lf 17248690353)) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 92363272028195) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16308953267) (lf 6715398552731947221016) (lf 16308953267) (lf 16308953267)) (node (lf 8120901705) (lf 95665833639982) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634616894) (lf 8781505941087655018510) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1220741) (lf 123156241842240) (lf 1220741) (lf 1220741)) (node (lf 35738356211743) (lf 756691601769955358) (lf 35738356211743) (lf 35738356211743)) (node (lf 1153045214564942032) (lf 1144024264971190330) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326245) (lf 8560118005998136262698) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 83572548403224) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 9150503881753393463326) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 109412288176133265261412394) (lf 1008918475039309900) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3490135)) (node (node (lf 95668988559498) (lf 136349106503744) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101206735) (lf 95661404307500) (lf 15101206735) (lf 15101206735)) (node (lf 13724936103172250681444) (lf 1153044112502423608) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 112163273441356))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158389719136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 1117002668415320136) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724066449) (lf 954858784151683116) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641205973) (lf 6272559592575707807752) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1006739467) (lf 1008898686447255592) (lf 1006739467) (lf 1006739467)) (node (lf 1466517) (lf 7822203197156533583896) (lf 1466517) (lf 1466517)) (node (lf 16711885013) (lf 7822338317239982850094) (lf 16711885013) (lf 16711885013)) (node (lf 141304358887615) (lf 9445498659048394145812) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3691192343) (lf 8322023459) (lf 3691192343) (lf 3691192343)) (node (lf 34638576148527) (lf 7379454321087469649950) (lf 34638576148527) (lf 34638576148527)) (node (lf 106994141370981130044981282) (lf 1008919572671742010) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457321) (lf 8707718980185845383210) (lf 3457321) (lf 3457321))) (node (node (lf 11342749829) (lf 819742003264143390) (lf 11342749829) (lf 11342749829)) (node (lf 114912455598217) (lf 8265096195010743402526) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 8265096221399022469198) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 878301993096364056) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810447) (lf 1117015862554853472) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 123151745286188) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 9002803816279254106120) (lf 17114783975) (lf 17114783975))) (node (node (lf 87420906365063) (lf 13087244332) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407757334) (lf 900803493190123544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007643) (lf 100063880101942) (lf 1007643) (lf 1007643)) (node (lf 70926889394241) (lf 8707655926492527198244) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 31337759285257) (lf 954875282128011340) (lf 31337759285257) (lf 31337759285257)) (node (lf 139650796011678) (lf 86869740453918) (lf 139650796011678) (lf 139650796011678)) (node (lf 7852630117) (lf 109959484866624) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 9445588746434104508464) (lf 3359035) (lf 3359035))) (node (node (lf 127005875298439) (lf 92368641425448) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893197963) (lf 1008898681950535720) (lf 13893197963) (lf 13893197963)) (node (lf 17114718443) (lf 950352988990685192) (lf 17114718443) (lf 17114718443)) (lf 3309929))) (node (node (node (lf 11208351879) (lf 107212585271320) (lf 11208351879) (lf 11208351879)) (node (lf 105015105904783) (lf 8264852997332330070040) (lf 105015105904783) (lf 105015105904783)) (node (lf 974931) (lf 1117005965339246636) (lf 974931) (lf 974931)) (node (lf 136905641238745) (lf 792723697592205324) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 114908697059465) (lf 900827140072210486) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136297) (lf 7527172385566955733016) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321749) (lf 7822338321638029361206) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 7231889380094826070054) (lf 3178761) (lf 3178761))) (node (node (lf 1269899) (lf 1008922877850550356) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 9150404802561591132190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1144030862041055296) (lf 7986798631) (lf 7986798631)) (node (lf 3293511) (lf 8781713133058793504830) (lf 3293511) (lf 3293511))) (node (node (lf 26940786647049) (lf 918829991159496750) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472097464516) (lf 92367298707496) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040927409) (lf 1153044111160246308) (lf 16040927409) (lf 16040927409)) (lf 3539321))) (node (node (node (lf 110511187370119) (lf 954870333990141982) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524493969) (lf 819738698689380376) (lf 97318524493969) (lf 97318524493969)) (node (lf 1630359) (lf 954858784151781422) (lf 1630359) (lf 1630359)) (node (lf 17114816747) (lf 882806686598234124) (lf 17114816747) (lf 17114816747))) (node (node (lf 1243039678253408260) (lf 139648916504634) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1116994424628641944) (lf 9371873814539030609944) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1843423) (lf 113254932676666) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 9445588740936546369574) (lf 3408159) (lf 3408159))) (node (node (lf 6510092319) (lf 83572547747864) (lf 6510092319) (lf 6510092319)) (node (lf 13893181639) (lf 1116979577060065310) (lf 13893181639) (lf 13893181639)) (node (lf 16712016101) (lf 1117002667073142856) (lf 16712016101) (lf 16712016101)) (lf 3539279)) (node (node (lf 128104447385737) (lf 112159850332218) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 8265069178910537269288) (lf 1712209) (lf 1712209)) (node (lf 1153051262549885104) (lf 1153044111562899498) (lf 1153051262549885104) (lf 1153051262549885104)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 10939924604) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 1008918476381487180) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206729) (lf 1144009971319816236) (lf 15101206729) (lf 15101206729)) (node (lf 1117027414004498644) (lf 6272640657369000624136) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11476885643) (lf 1116999921246863400) (lf 11476885643) (lf 11476885643)) (node (lf 2007225) (lf 9371729699350954491928) (lf 2007225) (lf 2007225)) (node (lf 15101272217) (lf 8265069182209072152622) (lf 15101272217) (lf 15101272217)) (node (lf 9445881521099197104318) (lf 6494001601647080685604) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671562903) (lf 139648916504640) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705583) (lf 9150341752166807830558) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876131) (lf 1144030862041055290) (lf 1876131) (lf 1876131)) (node (lf 3440943) (lf 9445777894319919530026) (lf 3440943) (lf 3440943))) (node (node (lf 30239724216359) (lf 918821195066474526) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560226109437932765320) (lf 1008893186271871006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 1117005965608026190) (lf 68726792233005) (lf 68726792233005)) (lf 3440993))) (node (node (node (lf 13221568645) (lf 107212584779800) (lf 13221568645) (lf 13221568645)) (node (lf 91276186993368266130636814) (lf 1144050654458658936) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974708232082422267924) (lf 918844280247222316) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528440393785) (lf 8560117987306438590472) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 113810124972175) (lf 900827139535339566) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015642742935) (lf 1008889885857628184) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 927841584031465526) (lf 1810635) (lf 1810635)) (node (lf 17249067233) (lf 7231952429390097743908) (lf 17249067233) (lf 17249067233))) (node (node (lf 828746454143238280) (lf 1008918479804039244) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543153) (lf 783713200876404766) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 1008918473160097856) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 9445588747533616136242) (lf 3506491) (lf 3506491))) (node (node (lf 8486322021408760414342) (lf 9664200748) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 783718698434543656) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 122607358050316) (lf 16040911023) (lf 16040911023)) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 878294296917508126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 756688303235072024) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038938879508502) (lf 1144030862041055276) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445854497302812360920) (lf 1153011673150554124) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 114358941237384) (lf 1008913531129298998) (lf 114358941237384) (lf 114358941237384)) (node (lf 66524816023577) (lf 9150485864056349065240) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369941) (lf 9371864823832450269238) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 6789194543922755797030) (lf 3244301) (lf 3244301))) (node (node (lf 1810581) (lf 123153624596515) (lf 1810581) (lf 1810581)) (node (lf 125908377247941) (lf 900806791725006878) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 136347764326464) (lf 16577781927) (lf 16577781927)) (node (lf 3457353) (lf 9445831958406169002064) (lf 3457353) (lf 3457353))) (node (node (lf 31339370061833) (lf 95667176308782) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028197556239) (lf 954855485616947240) (lf 61028197556239) (lf 61028197556239)) (node (lf 17248919785) (lf 950357389318963242) (lf 17248919785) (lf 17248919785)) (lf 3391869))) (node (node (node (lf 92919001325701) (lf 1116999920575774750) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318457376912) (lf 918817891967926296) (lf 97318457376912) (lf 97318457376912)) (node (lf 6510288981) (lf 1144009971319914542) (lf 6510288981) (lf 6510288981)) (node (lf 14020102025499227619436) (lf 1153025966801928204) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14295408787) (lf 112161125400640) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957843482) (lf 9371900836136794882072) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 8322023482) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7010555475006696325162) (lf 3244321) (lf 3244321))) (node (node (lf 303139) (lf 83572547911704) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 7822320294045380313118) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016073) (lf 927853681746493516) (lf 16712016073) (lf 16712016073)) (lf 3473749)) (node (node (lf 8560118005452542083208) (lf 9664692282) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 53331750395977) (lf 9150539916047970631720) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867123) (lf 1044951123838697520) (lf 68727597867123) (lf 68727597867123)) (lf 107214061830190)))) (node (node (node (node (lf 1597579) (lf 878288798956634136) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 954876380364570702) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 100063880069164) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 6789167505832317108232) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 13086752812) (lf 1171471) (lf 1171471)) (node (lf 1098979476094877844) (lf 7527091320773662916632) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9150593986187708924056) (lf 9371954891426951331886) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 70927023841401) (lf 6494019616045590200356) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12282159251) (lf 954873085252239432) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672799) (lf 819741997224263710) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892515) (lf 136347764326458) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 7231952435987167510576) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120685952419553314) (lf 86871083286558) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 1144001175227432990) (lf 1663051) (lf 1663051)) (node (lf 130307833233612) (lf 1117009264142909524) (lf 130307833233612) (lf 130307833233612)) (lf 3539297))) (node (node (node (lf 1006706695) (lf 927848735823216664) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155307) (lf 6420178589958019465240) (lf 105015240155307) (lf 105015240155307)) (node (lf 8117540287063797563540) (lf 1117002666804314156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528305946681) (lf 8560145008904202862600) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 96217938911367) (lf 1008913530592428078) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 900803493190172696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 100063880151094) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 8560145024297365651492) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850667656) (lf 1144026466477916236) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 565315) (lf 9150368773764572102686) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 954876376337989696) (lf 16443613413) (lf 16443613413)) (node (lf 3408193) (lf 9445588750832151019576) (lf 3408193) (lf 3408193))) (node (node (lf 31338833174565) (lf 116557896908844) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 819747495453573160) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773255855) (lf 950352989393338382) (lf 140203773255855) (lf 140203773255855)) (lf 3277173))) (node (node (node (lf 9740205152082650513412) (lf 89620801339422) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959783715651726) (lf 7379454317788934766616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 2023641) (lf 136347764326444) (lf 2023641) (lf 2023641)) (node (lf 9445854497302006923448) (lf 1062942977795899404) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3422724115) (lf 109964249595962) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 7822338305145354944536) (lf 16711622839) (lf 16711622839)) (node (lf 1843421) (lf 8265096208204882935862) (lf 1843421) (lf 1843421)) (node (lf 3277077) (lf 8781442903887011250214) (lf 3277077) (lf 3277077))) (node (node (lf 105014031999119) (lf 1144037461594194016) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412634141899923931268) (lf 1116979577060016158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 918844283468480584) (lf 66527500755017) (lf 66527500755017)) (lf 3391821)) (node (node (lf 97318121824421) (lf 900819990696493110) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644900102929432590) (lf 1144006672785080360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906513073) (lf 950367284923760682) (lf 15906513073) (lf 15906513073)) (lf 3506557))) (node (node (node (lf 110512261243017) (lf 1144021518340046878) (lf 110512261243017) (lf 110512261243017)) (node (lf 11289920815357227327522) (lf 1116976278525018136) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510288969) (lf 954858784151830574) (lf 6510288969) (lf 6510288969)) (node (lf 14020102025498824900700) (lf 7010555459613533536270) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10268876933) (lf 116559171977280) (lf 10268876933) (lf 10268876933)) (node (lf 35738356244511) (lf 1116976278794076184) (lf 35738356244511) (lf 35738356244511)) (node (lf 9445746397716005191888) (lf 1008916274136809530) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227941) (lf 9445525692740786323498) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 954846693550620696) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 9371846796239801221150) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150634525732254580904) (lf 954875279510765644) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408215)) (node (node (lf 32438747504683) (lf 113259361976384) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085573321) (lf 1116985074887098408) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727597867093) (lf 1004407182856798264) (lf 68727597867093) (lf 68727597867093)) (lf 10939924544)))) (node (node (node (node (lf 1409359877) (lf 107212584615960) (lf 1409359877) (lf 1409359877)) (node (lf 26941189316623) (lf 1008922874427998292) (lf 26941189316623) (lf 26941189316623)) (node (lf 1990867) (lf 109955995140140) (lf 1990867) (lf 1990867)) (node (lf 16712130791) (lf 9445498652451324379144) (lf 16712130791) (lf 16712130791))) (node (node (lf 9961593105863866925062) (lf 123158389325868) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 30239992635415) (lf 9150404799263056248856) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007709) (lf 918834384642457654) (lf 1007709) (lf 1007709)) (node (lf 70927023808577) (lf 9445498667844487168036) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1253401) (lf 109964250021960) (lf 1253401) (lf 1253401)) (node (lf 140200551833759) (lf 918821190502809630) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 927851479636181056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 9002839867066505691184) (lf 3359031) (lf 3359031))) (node (node (lf 127005338443943) (lf 92368640933928) (lf 127005338443943) (lf 127005338443943)) (node (lf 7181295691) (lf 900812289283031080) (lf 7181295691) (lf 7181295691)) (node (lf 69826438291503) (lf 9372063005305799114848) (lf 69826438291503) (lf 69826438291503)) (lf 3309923))) (node (node (node (lf 79187223900077411688054791) (lf 1008913529116033048) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 131403519221927) (lf 7379409281792660979736) (lf 131403519221927) (lf 131403519221927)) (node (lf 778329) (lf 1008918473160097836) (lf 778329) (lf 778329)) (node (lf 113643491687329514818043960) (lf 9002947931467330224136) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7600842263877932630150) (lf 1144021519413788718) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558569) (lf 1008889885857677336) (lf 35737953558569) (lf 35737953558569)) (node (lf 1663131) (lf 8265042165009354391606) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 9445795905419894161444) (lf 3350935) (lf 3350935))) (node (node (lf 3959644179) (lf 1117005970372755534) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 7379517371482252951582) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1144027563506122816) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 8560172060188781084734) (lf 3522881) (lf 3522881))) (node (node (lf 57727649128487) (lf 139647641436204) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898132676) (lf 92363272175656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960209) (lf 950356289404665892) (lf 16040960209) (lf 16040960209)) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 900827138461597726) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416622125) (lf 9150341748868272947224) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728663) (lf 819750793988456494) (lf 1728663) (lf 1728663)) (node (lf 8389615675) (lf 1062946276330831884) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 123156241842234) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 9371864807339775852568) (lf 12416524441) (lf 12416524441)) (node (lf 794719) (lf 9371954895824997842998) (lf 794719) (lf 794719)) (node (lf 3473689) (lf 7674674288259443916838) (lf 3473689) (lf 3473689))) (node (node (lf 999903581552427150) (lf 1144050657881211000) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5302198343) (lf 918821190502973470) (lf 5302198343) (lf 5302198343)) (node (lf 108807751456828358694338600) (lf 8265096218100487585864) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408207)) (node (node (lf 128104984289447) (lf 1116992772810670134) (lf 128104984289447) (lf 128104984289447)) (node (lf 8191291231262545068174) (lf 8265060171711282511912) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153052362330144944) (lf 1062972119015325738) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 3408255))) (node (node (node (lf 7379454317793297612932) (lf 92369916002344) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1089971177395601554) (lf 783709901938868248) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973286937) (lf 1144009971319963694) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186097745982) (lf 6272631656766815633428) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14295408773) (lf 123151745310784) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 6420223629252828135454) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564909264) (lf 954875276826345530) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162407) (lf 8707691958588081111082) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 1143997877900525592) (lf 1351717) (lf 1351717)) (node (lf 99135754527523827993837576) (lf 9371864810638310735902) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906726059) (lf 9371954907919625748556) (lf 15906726059) (lf 15906726059)) (lf 3359067)) (node (node (lf 128654538793122) (lf 9664692288) (lf 128654538793122) (lf 128654538793122)) (node (lf 123709085573265) (lf 95661806960684) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724918087124272316500) (lf 1062953972912513086) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 113262785069134))))) (node (node (node (node (node (lf 1106053) (lf 136349106503715) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 109960827469896) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206733) (lf 1008901980485435436) (lf 15101206733) (lf 15101206733)) (node (lf 16712114405) (lf 7674512142180183867400) (lf 16712114405) (lf 16712114405))) (node (node (lf 5033517067) (lf 1008898681950724136) (lf 5033517067) (lf 5033517067)) (node (lf 2007219) (lf 8264925054926368129048) (lf 2007219) (lf 2007219)) (node (lf 14564368537) (lf 8265060175009817395246) (lf 14564368537) (lf 14564368537)) (node (lf 140204578824383) (lf 7010555462912068419604) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3691241495) (lf 10939760704) (lf 3691241495) (lf 3691241495)) (node (lf 34638576148511) (lf 7527028273677414498334) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 1117005965339246650) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 9445588743135569625130) (lf 3457325) (lf 3457325))) (node (node (lf 15369314469) (lf 86871082745886) (lf 15369314469) (lf 15369314469)) (node (lf 128106595131529) (lf 954849990743326750) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 9150593980134220103758) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 89620398686232) (lf 4630814725) (lf 4630814725)) (node (lf 34637770711055) (lf 123154967003232) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726248130400632900) (lf 136347495432236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 9445525674049088651272) (lf 17114783927) (lf 17114783927))) (node (node (lf 96216999387271) (lf 107214061125678) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015777091763) (lf 918817891968040984) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608356753915930) (lf 1144014369366425654) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926620958785) (lf 9445525689442251440164) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 3825410057) (lf 954875276826345539) (lf 3825410057) (lf 3825410057)) (node (lf 139650795946142) (lf 1144001175226777630) (lf 139650795946142) (lf 139650795946142)) (node (lf 7315693605) (lf 1144024264971190336) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 7674728336952530599984) (lf 3391803) (lf 3391803))) (node (node (lf 6715398561535624495238) (lf 95667175669804) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 1116985074618040360) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 122606552645644) (lf 16040943791) (lf 16040943791)) (lf 3342697))) (node (node (node (lf 13355835527) (lf 1144003925751349272) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 9150296712871999160344) (lf 131403384971407) (lf 131403384971407)) (node (lf 974919) (lf 113258019799084) (lf 974919) (lf 974919)) (node (lf 136905641238713) (lf 828752495148040204) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 114910844559503) (lf 918841538581725238) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524279136281) (lf 7600959361861928157208) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321741) (lf 8265060179407863906358) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 7674611237864660615206) (lf 3211529) (lf 3211529))) (node (node (lf 10671579283) (lf 116561319788628) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115943859833552900) (lf 819742001921966110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1117015860944044096) (lf 6912794663) (lf 6912794663)) (node (lf 3375433) (lf 9445795919713545322558) (lf 3375433) (lf 3375433))) (node (node (lf 57727649128485) (lf 954858788178526254) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472298815684) (lf 900812289283194920) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17248936145) (lf 950352991003951142) (lf 17248936145) (lf 17248936145)) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 1008895937332641822) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702697) (lf 83566776385560) (lf 11879702697) (lf 11879702697)) (node (lf 2023575) (lf 1008901980485533742) (lf 2023575) (lf 2023575)) (node (lf 139654823035114) (lf 1062950674377408524) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 10268876947) (lf 139651063988282) (lf 10268876947) (lf 10268876947)) (node (lf 11584834533905444192282) (lf 8265096191712208519192) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827023) (lf 116553870213178) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 8707800042780114944038) (lf 3440927) (lf 3440927))) (node (node (lf 6510092313) (lf 783709907710230552) (lf 6510092313) (lf 6510092313)) (node (lf 15503843527) (lf 86869740617758) (lf 15503843527) (lf 15503843527)) (node (lf 15638241449) (lf 9372062992111659581512) (lf 15638241449) (lf 15638241449)) (lf 3375445)) (node (node (lf 128104984289417) (lf 116557896908858) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535523156041) (lf 9150512894450206359592) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 950360688256548912) (lf 7852679219) (lf 7852679219)) (lf 89620399390744)))) (node (node (node (node (lf 1138823) (lf 13087408252) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 1117004867438575692) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 100059853537324) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 6789149491433807593480) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 4295327779) (lf 13624500363) (lf 13624500363)) (node (lf 1351829) (lf 819738698957897752) (lf 1351829) (lf 1351829)) (node (lf 16711885001) (lf 8265096203806836424750) (lf 16711885001) (lf 16711885001)) (node (lf 9445881518900173848766) (lf 6789149506826970382372) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10268893319) (lf 139651063988288) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705567) (lf 756691607138664478) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925351) (lf 1117015860944044090) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 9445804915917683802154) (lf 3457327) (lf 3457327))) (node (node (lf 30239724199943) (lf 954849992085504030) (lf 30239724199943) (lf 30239724199943)) (node (lf 8560262138234951729288) (lf 9371954882630858309662) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429720636300764741676) (lf 9150593983432754987092) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3473761))) (node (node (node (lf 13221666949) (lf 900827138058944536) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 139647641436284) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704738771141) (lf 927851479636181036) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926621122665) (lf 8781478916191355863048) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 113811198713999) (lf 918841538044854318) (lf 113811198713999) (lf 113811198713999)) (node (lf 7010591510958326464662) (lf 1116976278525132824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 954863182198341686) (lf 2056413) (lf 2056413)) (node (lf 17249018081) (lf 8560118002699601379364) (lf 17249018081) (lf 17249018081))) (node (node (lf 972861642219094152) (lf 1117004870861127756) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8657575993) (lf 7527055295275178770462) (lf 8657575993) (lf 8657575993)) (node (lf 15906709733) (lf 1117004865827602496) (lf 15906709733) (lf 15906709733)) (node (lf 3522875) (lf 7674701319752812838968) (lf 3522875) (lf 3522875))) (node (node (lf 8486322024707295297670) (lf 109960827043884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 8264925063722461151272) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 122607894986764) (lf 17114718415) (lf 17114718415)) (lf 3342703))) (node (node (node (lf 1122313) (lf 89620801224734) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 6420223625954293252120) (lf 131404458745999) (lf 131404458745999)) (node (lf 1777875) (lf 1117015860944044076) (lf 1777875) (lf 1777875)) (node (lf 9445854497302812360888) (lf 792726996127137804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 114361021636750) (lf 107214598537270) (lf 114361021636750) (lf 114361021636750)) (node (lf 66524279021593) (lf 900803496679899160) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369933) (lf 8265069186607118663734) (lf 8389369933) (lf 8389369933)) (node (lf 3326223) (lf 7010555472807673069606) (lf 3326223) (lf 3326223))) (node (node (lf 14765211796) (lf 123156242071648) (lf 14765211796) (lf 14765211796)) (node (lf 117111747289221) (lf 918821190502924318) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 1144050653250650176) (lf 15503777959) (lf 15503777959)) (lf 3490121)) (node (node (lf 57728186064937) (lf 1144009972528431150) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465414) (lf 1008898681950699560) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906709681) (lf 950360687853895722) (lf 15906709681) (lf 15906709681)) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 89620801880094) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466419) (lf 927825091356885016) (lf 1466419) (lf 1466419)) (node (lf 5973385289) (lf 900815587818078254) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619420) (lf 1153051255569743884) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10268876933) (lf 112163272884288) (lf 10268876933) (lf 10268876933)) (node (lf 1564735) (lf 9150593950447406153752) (lf 1564735) (lf 1564735)) (node (lf 8657838161) (lf 139646432968762) (lf 8657838161) (lf 8657838161)) (node (lf 3293473) (lf 7674638261661448142890) (lf 3293473) (lf 3293473))) (node (node (lf 319523) (lf 900803498022076440) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 8265042151815214858270) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016041) (lf 9371873843126332932172) (lf 16712016041) (lf 16712016041)) (lf 3490133)) (node (node (lf 8560118009301034123400) (lf 139647641436218) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 123709085573325) (lf 9150593959243499175976) (lf 123709085573325) (lf 123709085573325)) (node (lf 66528306159701) (lf 1062972119417978928) (lf 66528306159701) (lf 66528306159701)) (lf 100066498052150)))) (node (node (node (node (lf 1597587) (lf 756694357796782104) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292748) (lf 1008919575893114958) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 696403) (lf 4295442476) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 7010528434717234380808) (lf 8523800631) (lf 8523800631))) (node (node (lf 43432789794827) (lf 123151745122339) (lf 43432789794827) (lf 43432789794827)) (node (lf 1499191) (lf 7600878297068635340824) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 1116988373421981742) (lf 778333) (lf 778333)) (node (lf 70927023841377) (lf 6789167521225479897124) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10671546503) (lf 1008916278633300040) (lf 10671546503) (lf 10671546503)) (node (lf 69823216607263) (lf 86865311268894) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925315) (lf 1144050653250650170) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 7674674293757002055728) (lf 3162419) (lf 3162419))) (node (node (lf 88859811084653856798556166) (lf 1144001176435408926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 819747494782402600) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 9372062998708729348180) (lf 1957999) (lf 1957999)) (lf 3162467))) (node (node (node (lf 2617319431) (lf 954852741401444376) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510351) (lf 6715326495137909162008) (lf 97318524510351) (lf 97318524510351)) (node (lf 9003002018649834406036) (lf 109959484866604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445950943320) (lf 9445588724443871952904) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 113810124955783) (lf 1116999921649516590) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653869361651826838) (lf 918817891968090136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 1144014369366474806) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 8707718976887310499876) (lf 3227907) (lf 3227907))) (node (node (lf 972878684850651272) (lf 1144026468625399884) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 581699) (lf 783713204902936606) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1008919572671742016) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 7674728341350577111096) (lf 3440961) (lf 3440961))) (node (node (lf 22542605918217) (lf 123154966773804) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 8264961092519480180776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9372022478413690945710) (lf 950352989795991572) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3252619))) (node (node (node (lf 79791760605869319544422404) (lf 107212987383838) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8781505959783715618958) (lf 7527028270378879615000) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777815) (lf 1144050653250650156) (lf 1777815) (lf 1777815)) (node (lf 9445854496202495295672) (lf 1153014971685486604) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3422740499) (lf 112163272884282) (lf 3422740499) (lf 3422740499)) (node (lf 101717107875993) (lf 8265060162915189489688) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832804045) (lf 9150539923744552026166) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 9445525690541763067942) (lf 3375385) (lf 3375385))) (node (node (lf 999886538786652302) (lf 1144037463741677664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 86869740568606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 9371864833728054919240) (lf 66527500509225) (lf 66527500509225)) (lf 3457357)) (node (node (lf 92919941079177) (lf 918834389206007862) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644899552838074382) (lf 8265042157312772997160) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248886993) (lf 950373881993625642) (lf 17248886993) (lf 17248886993)) (lf 3539325))) (node (node (node (lf 6198790635083801870468) (lf 92369915838504) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11289920813158002606098) (lf 83571205570584) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120967257) (lf 1008901980485582894) (lf 8120967257) (lf 8120967257)) (node (lf 2089087) (lf 7010591488410552565774) (lf 2089087) (lf 2089087))) (node (node (lf 117108257235077) (lf 116561319460928) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956091) (lf 9372062965723380514840) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714764496) (lf 1117002666804314170) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260709) (lf 7010591503803715354666) (lf 3260709) (lf 3260709))) (node (node (lf 1368227) (lf 1008889889079164952) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 7822338308443889827870) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 9371900864724097204300) (lf 7449976939) (lf 7449976939)) (lf 3424599)) (node (node (lf 58827831877675) (lf 116557896908864) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448521) (lf 9372062974519473537064) (lf 14027448521) (lf 14027448521)) (node (lf 66528306045013) (lf 1062972119954849848) (lf 66528306045013) (lf 66528306045013)) (lf 13087408192)))) (node (node (node (node (lf 2483101701) (lf 783715955561054232) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 1117009265485086804) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728659) (lf 112155286831148) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 6789194527430081380360) (lf 16712130743) (lf 16712130743))) (node (node (lf 87420906365067) (lf 136350381572140) (lf 87420906365067) (lf 87420906365067)) (node (lf 93694038668630720082395158) (lf 819738703387082776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680011) (lf 954863182198292534) (lf 680011) (lf 680011)) (node (lf 70927023611969) (lf 6789194542823244169252) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 31337759301653) (lf 1144024269602144328) (lf 31337759301653) (lf 31337759301653)) (node (lf 140200551768223) (lf 954849988058644510) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876069) (lf 954873077803057216) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 9445561724836340236336) (lf 3408183) (lf 3408183))) (node (node (lf 100616656707719) (lf 954855489643642920) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291179273090748661770) (lf 918826688060948520) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029808201775) (lf 1144037459111149664) (lf 61029808201775) (lf 61029808201775)) (lf 3342691))) (node (node (node (lf 9597689991) (lf 1116982327987077144) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155279) (lf 7526983234382605828120) (lf 105015240155279) (lf 105015240155279)) (node (lf 729159) (lf 1117004865827602476) (lf 729159) (lf 729159)) (node (lf 113643749955258445145505848) (lf 9003056017858387312648) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7600842271574581174410) (lf 107214597996598) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 35737953558553) (lf 1116976278525181976) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056347) (lf 9150485880549023481910) (lf 2056347) (lf 2056347)) (node (lf 3514795) (lf 6494019617145101828134) (lf 3514795) (lf 3514795))) (node (node (lf 3959644171) (lf 113262784905294) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 7600878300367170224158) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1008922871206674496) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 8707746012778725933118) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174537) (lf 819750799357165614) (lf 31338833174537) (lf 31338833174537)) (node (lf 990906280989769924) (lf 918826688061063208) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040960177) (lf 1004399484933111844) (lf 16040960177) (lf 16040960177)) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 918841536971112478) (lf 92918464454791) (lf 92918464454791)) (node (lf 35737416622121) (lf 756688308603781144) (lf 35737416622121) (lf 35737416622121)) (node (lf 2023647) (lf 8264961095818015064110) (lf 2023647) (lf 2023647)) (node (lf 8523833403) (lf 1153018270220419084) (lf 8523833403) (lf 8523833403))) (node (node (lf 46730922074131) (lf 123158389325882) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711622825) (lf 8265069170114444247064) (lf 16711622825) (lf 16711622825)) (node (lf 778319) (lf 1116992771468492854) (lf 778319) (lf 778319)) (node (lf 3490073) (lf 8560118003799113007142) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140077751713934) (lf 139648916504700) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6912811079) (lf 927828389891932190) (lf 6912811079) (lf 6912811079)) (node (lf 16712016103) (lf 9150593976835685220424) (lf 16712016103) (lf 16712016103)) (lf 3440975)) (node (node (lf 128104447402121) (lf 100065222819894) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297806) (lf 9150503887250951602216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1071986469257216176) (lf 1071972721200316458) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 3441023))) (node (node (node (lf 7379454317793767399558) (lf 92363473551400) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1515699) (lf 783709902341521432) (lf 1515699) (lf 1515699)) (node (lf 8120901657) (lf 8265042160611307880494) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711701987074490430) (lf 6494019607249497178132) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1745045) (lf 123158389325888) (lf 1745045) (lf 1745045)) (node (lf 35738356146207) (lf 6715371534432717832222) (lf 35738356146207) (lf 35738356146207)) (node (lf 843877) (lf 1008918473160097850) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 9445561721537805353002) (lf 3211559) (lf 3211559))) (node (node (lf 10773096719422698307588) (lf 756691608480841758) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99135754527527676485877768) (lf 8265069173412979130398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943787) (lf 1117004866096398412) (lf 16040943787) (lf 16040943787)) (lf 3391835)) (node (node (lf 1053937981793255562) (lf 139647641436224) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448465) (lf 900815587817930796) (lf 14027448465) (lf 14027448465)) (node (lf 13724936101522781798484) (lf 1153025966802100286) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 116559172468820))))))
set_option maxRecDepth 524288 in
private def p29484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b563268fef1f4d110e221844105490d2620c83488a9f10642a74ecf88ae119c3284e719d7e39c41128ed49c43388476781b71d411c4e39f8712a01706341524f5987ee3d62800c7e10e1f1ec43874f9f85a63e7a7ebc63b05630ac43e64fc19f6e1cd27b1c9990c752eae07580fb00312ea6232846305652e9e20c84d901fe4032158c7cf0f750abe157846705612e9607981111747121c0984ba1882e17d42154b9b891a2bee08882d32001293625884a91fad1e460388f628987130c57d8791149a05845cd47918f22402a5cccf65029d26667af87ba8f23130c3c88afa90f3019c02e801890ef19743b5479182ca2e6a261c7911f822e9c2758141023205645cd82ef063a2e645d584e10c221a7432f867b0fb21f6c3dc84c3174a21dc526847f059a266431d84131f322ea45d1487789862e9426a84eb0f22046443b8879091a13dc4cc8b9f89d605040ab8f75013e03147de812e898713ac3c8811902820564177831d175613847e08ba70c222e6c34e8b990cbe19ec3ec87db0f12055c43b887902ce29344cc8f75013e02b47de8ba1029e3f045d384770986136c27883e9173d408e3088f9c9eff10647bf502185460bac38fc71f203f1f3c393501d882e0d0c2134fc58cb63f1280dc7db0e3940667ea812ca02f01747b250158c7619ec809cfc90f711dce3ed87730899404631086250a391e6e20c879aa01b121c21b44f589ca103424484f48e7b1cfc39e479197361e4457d816102ca2934805c999174a2e5e24684e509aa104c27b4791a0161e445d28b9713312e763f087618f621d825cbc4d509d63f045d38b970c263ddc5ce847b08263e6427b8ba308ae123420b8f69149a02b40828ba109be0d7422687730fb61ee45d48f548f230504275900b172e3f045d38b9b0582184c43b887909ba11dc0b38a4d133204347ba8f69013e02b45d0900d090e12445d18b9d098a0fac27887910f261f0c31d8ba98bea2ea2807c40b078540367de8131025e019c00c841f04fe036a805cfc1174e2e6c34986a7174a139426a84fb08262662804c41309f5401e03880f102593f8e20c8fe2a00b02c400c500389261944233900181e204c27ddc4e509163eea7ffc3ff07c13e2e20c8f8a9ffb134c20484f68e431efc39040ed81da00627b7c49309ca13547b74fa19f421f627fdc73306653fe6275810d1ed23d447fbc0ab06453fd61d08ff38b5e0f6a7f8c6650cc614727f7c41d0cc617a27f6c0ad07b93fae20c84d7086d10ce20c843686930d242194fe989b60fcc7f3c3a1077d3f963c987909fc703cc21b408189d20c7c2d8868e80ff01fc00380809f4f15947d34fe18c02181c28e4fdf8c02181c7ed4fdd8cba19ba7edc5a50b5214727ecc49302613f5e08c81589fab01740338f649fa7124c7d24f75822e3dd27e8c149013e055a7e7c48f0ada19527e6cfab0ed13f2e3c48fc98fb61f627e3c4e10c2e0bf433d4fc589c2185c18a867a9f87185c17e8f9c9f8321dc43c8b9b1ee22e940b38165149a2bec4cc8fbf892604342758f751ed2027c7de82e102613ef607780e700313dc627284d51ee13eee26a84f89f730d941c84fb78f9e1f323b5c76b0cde1efc3e84fb587023ece3b48fb18f9e1d227d7c7bf0ed53e76270865b0d323e7433d8fad8f9a3eae3e787dc9f5304340984f5b9eb61f327d3c61b09d2157c28e86650b4a1a227d2c11102611ba63c986e89f471e443c987c29f431f6c3994f9f8222189c1594f9d8d323e6e32d866e9f3313941114f978c3618247cac4850ca13e4e0a481589f23120c26c84348a9f135c1a484348a9b153c2a684689f1f189c345465782ee153c32b4f8d8a32143c02181aa8dbf1e4c36f418182da060238ac7150de508a614d8543045114d629a85948c63136c1df45fb8c6217ea0eec23b0a9207743cf4f8b89a210da7c4c61f091e15cc329422982da06d411481949f0f02247c347438f0e1d0a7c3c23703fd060e0b681829f0b02140494717890611a232bc04b0359193e32784550cad1b2e3e486ca8d671acc002427582de0a6413a4529866a14a421283468dc31f1c38b46c18d821b82342c68506450d6619d83588f6b012c23447ab8f5a1ed23cfc04503551c563e487148dfb1f1c37e458f8f56163a35ec5050d7a1e7a7c1c33b006214f41aa46b5867600c429e8356878f1bf435a87a10ab10f061e384ad07813e061d183c29eff120c3cdc4d9086d1bd60ba80310a7a06222c1c7b70de9023e2c1808f04011ae635c879b0a09088e268848109ed05c60b880390446065a371c7db0dc5030625e83be817f02fc00780c094a30b2c16082cd14a13df616282cf15213dee228844f028a023c2604f798f7a1efc39b474d8f621d327bbc4e50912103c27b4f75814a3da27b9c4e51ee3122c7b7c6af09f13db6145814e9ed713941f783a107b93da60a081569eb3139c7ac4393829200621c6c39308a60e327b3c49102653d960a1814500313d8e24881349ec31e2c7afc7cf0ed13d760a480909eb71f3c3c543b9872e0ee23b1c17502ee07b235fc6bf0ec53d661b283e09eaf0b6c2498134826f1ba43c987e2825b04dc22b812c9eab11fc163863a9ea727ec5128f4f82ca264a24bc49716ca351c0b18abe892f3d3c5c5816115dd10f620b843d092e10aa7a8c14102b13d3e0b38165148d38ae70381231c55) (q (ReplayFast.packedGroup 6 0x103427b422388fe0b3c26a84e51eee104c60e82230aae308c61485f5099a19043dd87cf0f990306060908a854f00b41df415b94d2130c61282a706fe058c58c89ad02b613bc36d8c0f05861c7236dd0870db51c76261871d183a01442758f751122303c3ec84571ed202ac5fe81a7031a3b740628e0e8fb330a43498891112a1a5c615861b20d9056e5348c2502c62c6427589ad08f21374261815b0586048c60784370c3e421c08c8c29184630ac7a88f690992196c20b82ef063202b45fe8c210b4219f43ec87db0ece1e2421584f10bd60fac60e8769891e15b4329415b89d63dd40a08a690986056c7f68fcf183a01443b44fed89d63dd4261889108ce187c30e8f69181e06b40558ee1031a2ff20adc4eb184a11e426e86a9185230ac264865b02b6303c30f81191ea23da41778319015a2ff461085a10cfa1f643ed87890f9613c41f58c1d1e9b123c83c415b8d5230ac614865b184a13240a0847909ba04140ad87db0dae1e243e584f11e9a307402883ed211d3d363548c2b0282309423c856d1fda3d3402781291fbf03740a74f4d891e0f946128c2909920e4423190788ed338c403e8029005a41fc845902f1e711d2e0a081190632057e275815e8e3b1a4c247856d0caa186c36dcc2b0d2e30a2324c2ef0c8f13ac7a84437890a136420c80ff086d0dfe1538c2511222254614864906fe1a4c34b8c2b0c361b6c3238fa704fe3fba36dc61b08530a34326437f984a0a9c5348163163226b47ef8c23085230741bf83ed183e112626d909286ff130c53482bb185213240a08fdf1846014423c84dd09e21e243c687db0f7e1d2c36d90910ed21c742a9864707020dfc7a68449084a04a2848c3ff0816308460f835d06860dea847cc1f02523fd606e908a9fbf13648494429984a29a44d68163163219242b6841108521da47f690928ed305043248c29099229a423c84dd098613c43c4878d0fb61efc36d871d05aa050427582bb14d2130c4488895181e041409480dd211e12bc3b48c2b0cb6056a3b4c61b0c9a3f7c344471d98520aec3548c2b0cb6056c16a8c0e82b71f6438e84eb020a185c33d900d05de056c5fe4429882e29a40b18b19028226b461484c908f2137402781211fea0e34610834108521da43e7878b09e20fa460f828b2117136c0a74ff586ca0fe41c8415b8156056a21bc609086d19266148a6909861144229848f183a0144845869718563fd42478c1d090a308c324845708aa114423c84dd02c62c644d6814102ae02540568c212122424e145908ea1230d7425784db0d12307c2cb834307aa40e41bd508f8282053a7fac3e507da0fac60f8ff51841422e534848f183a192422b845105aa130c0288891181e058c58c89ad0282055c7ba80ab015a2ff40d38c21031a0fac77480c51c2140a60b18b189fcf15b43264df989d6056a153cc2514d2130c4488895184e0b3c6fc82e5185240a460e85571fce058c6118b19135a106407f84eb028204647a88f751fa241fc15380db003140a6167902921164056350847909ba058c58c84eb02323d4484382ef182e30ac32e861120294236809863aa11717d461190838832420a814c48318461144814508789d2422a6fcc4c314d2309c1678c251bf2114422b9087183a12540288c290d42058c58c89ad02823d447ba907f00fa42343588e30a11b130c448831d063e303c0d38bfd031a383a843c451098629a461382cf184a120c6119087185137e62618a69184e0b3c6128df918521ac426484e9211e308c20c908302c6423458c508f89d240a61679086949b0c745264df9984e30a426182cf0d4237e4264902902c62c648438c2321064214615908da0ee42348304fed895a136c7f68c1f07d23082843c5f502c62c6435084c908f2421c61587cd0f9e1eec31d908d8c26303c845c119063a3d423e6c7cd211341dc33750878bea4216264865b0c224182841c4d90bd603fc21b5081820a0a9283fc4d901fa053a7f3c4c5082e11e426e86a10bea19043dd87bd0f9e1efc3b4878d084e13c41a0834307ca0fac60f8c2109b63f9a814c4e9205237ea83ec467026141ee273836508d141e6349865b0cde15b42f586529fa313ac7e8440189ca100283bc65d182d41d63ea87598f261d62839c76f0fa941c61bd8fb19f621d52837c61b05c241b632886550c023e9a835c09f014a0062200c4d3080213da834c41100e204bc2328390a0c311dc3509060a0cf0b14309863aa0cb0ac4337506389a60fbc1de50619fae19ba82fc7bb0c6d41761698ba4a0b71bd414a50599ef20cca82bc73d066541567d08332a0a70fcc1de50518f7e1d2a827c10d00e204ba826c3e71879412e308865f05ee412631f87b9208f1f6c27087d90cf53eae32f84e10612185c33d47279f561c9a822c2e10c9d40262729008a08713a42d786890d1a118c3138321015e3ffa7f6c4eb06ca0fe47f65041858a40fe309863e9f1f13ac18e8f8ea07b13ac2d780ad0d12118c7ff503b872e0fa423b84dd0aae0d0c1ae837907a240e63ad8746a06f0e841e15035882e10a227cc4e509f140ce1ae837ea063186c328502f983e0d0c61146bb800a1e1c35d502d80e21044068502b8c1e184c2348111181d40a634d8c2a9fe70d947f9502788ca04ba3b7c7930edd011e02380bc8eb71f6c3ad502580a238c2806c3132015) (ReplayFast.packedGroup 6 0x1d5c3b6400594d230940b18b19000a020c7fe8c268efb0f545ce867c810700145348c2508f209e40ad8c2908163df460f8c2509920ffc6108397010515ce3be8bfc810715bc208826b183a0d0c1ae90350ece1db47af875b0eae1e2c1e783b709e2165c2c386930bb900165348c2502c62c640a08e0f04f2056c4498891111e225406e81232116307c79b8c2301be0384614857300d201cc0628353183a2ff41a181190226303c00c8c170106197400282df184e17d43dec6130f2500160d88e791cca3e143668583000a05fc01c8ead03ae3b6a2b9ca69184a09e40b18b1901ba3cdc6118c290282422c60f84c708f215cc61387bd0d423d7c3c584f08ae7309453481631632050406e908b1c1e09e44488895082215cc242907f202915ce13c8411183a056c1358c1f14d204840918c2306860b7c2b98e28a01b1ddc3f14fb186f23a2e7d883b69c7b13545cc4e078226006243bc6110e2b196c33d442188ae2ff213cc15b14d21c5413c8f99184611cc80681271f4e108461347ad8e8a1f7c34044219f32308c26a8f7709f63074349842101f60a4c703805f1852305c2fa84cd10ee1eb2703ce3d0bea30a2210c891112a381c02f80691eca108213cca69184a3a2c61181631ffe2c6206dc27901b5405626c8f65086a10cc8458fef8a720d52745ca69184a11e48068fef201a309453484790e2a0aec0ad8c27202a058c58c84c518521f240398c1d1d1612bc26d8c1f068640d43b68f5f0e9a1e2c1bd84f106ba1a4c34b8c21207a30aa745c1410f9201a40398421183a30a470784c50f5a3d7c7d7878b0fa213c4349856f04d641dc32785e50bd6161c33947ad9122225481a83410686307c07587ad077d108660e84212116307c1a983431d15405653481270e29403638a812314d11c5653487151f4e309c80a871514d23e6461184731f4e309c06e84d51eee30748218c291f32308c2fa84cd201a413e4cc8426a0870d041a180c1183d405680a8c28a05f0e841ed50159f32308c23985f5099a10ac7af87bb09aa403627d86930c7618443568c2a9f4f122c3e7c4d509ed1c565348c250f9e309c38a8fa716323ff67fe8c231fff03fc79b4ffd88f23fba38ac7cf184e29a4612847901ba058c58c8f371846131461486a10bea13c480a878d181e1e043db42638e2a098a7f9c35d072e0f427f7cc29098a1a842fa84f11ec210aa7d3c16314d11f3e3e78f7d886e308a79bc1411c5713640a747db8226036a3e7cc251852132453481631632383c0a087cf08f2056c44888950fb61f240348073183a09ac06780ad013e308400c835d1c56307c1a190351f660dea715c14101d6422a3edc42102b629a406e908b183e0b7c715806900e630741a983431e6d1f3e027815b0f9309ac069477d812a0f4235dc6bb0ef91f1e32f867a8f7f066c12b47bd984a13146138c290bea109c1a1841118391ede35085f51ea91ec61cb83ce8ae7056c16f818703e215cc3d7c53106a1061e0c3818506b11eb61d180188f5300a401684348f4f045400c479d876e0f3c3ad87528f331aa48364797892641ba3c9c4c920c11e1e81e90428f0b124483447838c2e403239fc6a91f4d139e1fb8ff2868b139c7ff427785963df20c9c16f032505ce0b98276832f05bc0cb419582de065219ac33506890d1e19a8346885b105c21643d189be0f42215c4170855109e20b842689e31374278467b89c219ea0a9c4e302a519f6270867c8cf3138433c468189c21a021ebc4df07ad0f5626f83d4879f137c1e743d389be0f4a0bfc16d02fd1cbe39f872e8eef1e4c3bb46c38f261b0a3a7c7930e9d00163db80048da71edc369477b8f921dea3a0c7c90e811bce3e486f28eaf1ec43ab47078f621c1a382c7b10e091d163df87448e071efc38147818f7e1ef22bdc7cf0af51d463e787508eab1f3c3aa47758fb61dd201ec7db00791c963ed87248e131f6c38447318e621eba3bfc7310f4d0d8e3c383628ddf1e1c37746c98f0e1b2236ac7ad0da914163e385048d671f1c359457b8f5215ea282c7970a091df63ce85048ef71e6428244a78f0a129a3bcc781094d1dde3c184a68eeb1df425347518efe129a226c77908991d163bb844c8d871dec22646b78eea11321cfc751073d0d8e3a28362807b1b0c01e40058d6e00127f6c541033305bc0cc43498906135c1a44fd382823e4e08681588cff138433f4f558c263d527c8c4e51ff93e26248904e9f0f13ac7c94f7585b63f4a7b4c4191f2114a601285289eaf05e47c34f5185b23e223cfc1770f3d383e2758f7497fb13ac7b4435186760d421abc33b06ad17a620e85e881b7107c06d418982ea06220d6c177035906be0bb81ae83f705e40fd44fb89ca13ea27bc4e509ed06ae0bb81aa835305dc0d441a782ee069a21dc419087510d620c84348873106421c435386760d4a1aac33b06a90f7627383dc89fb139427e41fd82f207f2100c179040107fe0bc81fe87bf139c1ef43db89ce0f6a1f0c4e707c10f8e27383e28d2313a4348468989d21a22346c4e90d1909f60bd827c8d1f04447ab415d89d605720abc4eb02ad056627581588d1713a4345440189d21a3a111c489080107760bb81dc811f05e4047415b82b6088c3ecc693135a1f3626a90088e3b135427a46db8d263eea111ca6909863dc4613822313590dfe26a84e50912))) (q (q (ReplayFast.packedGroup 6 0x91c33286908b07160c36647ad8b1a19c21c6c57108220e323b8c771062e0c3459c477196520c3c62d46c18d820c2418a8b2a8d830c44182831316b10dce23b90e486db105c1b687670ee23d7c3b986c10f7604a41b9863c887b02540a9442d815e03421b7c35d0f590db620b843d085a0dbc09486d70d821dcc3e2836c86df0dbc1ba87730f7218f27e5cfcb09e14396238847f15cd438e236847308de2b2a870cae908f2363a823d04709e1437e308861313c143761a19034a1b741cc7cd4f3f8b1a0d0c79f50d9899a133c6b9508d8cb6423433d50d79fca13c286ac63b1f473e8c27850d38c22184c66e50d187f613ea83cc4710bea133483c4f69880e13ea1fbc36507ee0e421a5c34b01fa3da21acc3590711433e2d88400a08f411c3c450cd8bea18ea864c48f0ada0e22447c00900f11ae6237888e873f1ae41cf50bf81720f8a85bc65f061a19ea844c18b03dd3f162d98c2b87e20f7a1acc02d06b130a619f84c086db0db431e4c27884e0d041df4c238b5e0f6a2b5c56b0c9d3086233815e983f3fc434447d9833607a21c0c1c51e3d00161c087d9000922462468b18877315bc3274005800a0ee40798890912b05240598156912330841dc8381000a224444a84d1091a10d42198539183e0d543d490b70259307e268848d086610d41a58c1e98432254448800507020ee4268848d086610d41a78c1f891a38f4087828d02610ee60028381091a0ee458cc4d509f10ee600283b916320e0426a8c17828203c40a74c0f8f9619aa1dccc0f1851020e26583b90106109a607cc232192307c0028381091a135427b8c0f07f630824ccc427133218da35bcfb70d6d303e1cb84e30996105c0028381173642fc6078fc518561aac61385f52112305c3e590cb8cba1dd27e2c4e30cb640347e250c9800a0e04863c48d218b134c20384f68f871b0c3e150c3820e3f14860c6170e8a1f7a85fc13b182d42ee29c8350a16b0bac80ac72f0fad0e0600283811122225480a848701e6136485a82dd025a01b45cc509d85ba04b280ac0050702121c448889501e6136484e90bb025a04c43d49015217b043c03d50bb8702001485cc48701e642da80ac0f3090e017480a50b789b20a34219509d8702001424380f309b210d41a58891112a42741c0800509b2121c0798891112a04bc0878b98a16b018c859c10f025d42c6027812ca13301c40965097872e1dd2815d08b0816405e25e83c2984b14e41ab438187021a4c61280051122225461486a10d2e309c3cb8c2a9fab0d743d84c1d892615bc1718654870342641c040b586ae14dc1e140b1816202d400c49ad8aae41021c0d02b183a309461184c508da30a41c08c1f07da0d0c27887890f163f247af90b3084d0e06614902b183a309461184c508da0e041f589ad18423f5461385f518523fa41a0842720e642227eac0051122225484b8fe9211600b480b4381985240ac60e8c2518461314236800509e21e243c68fc90f0241448598fd5184e42c409689ad205630746128c2308da001403784c30aae0e027eacfd5135942ce0028891112a17d461384931eea0b840988c0f0f3204346158fc51631163e282858ea163001415d86410c76155c30984c305ae303a857c6a90c3619523ccc61b0f310e060028891112a013c033805d07023d941a1908b183d42b6037812c9f7b04347e88e0f1f7942ae30d86889fab001444888952132422c7ea9096a153114c2328132a14f185c38a50a58a7a0d62851c10d17f940ae0028c25205601c44d6478f8ec21e3a850c10d026940ae0028c23185203c48158411135940ae0028491025e1194262846d072215b461386a10bea0014248812d025e0aec22e846108ca40ac1c5863b0682413a84fc0f1212d42760328b98a137154c31b4b9f821a2e7a84cc0f10009425e170812ca12b010c0f4509188c60f8a847c31d02b141fe03c8029029d3ed61a184cb1f6a40d283ccf630855001600289aca0ef03fc0a7506f824618ea836c0ff086941a6839866aa0c33d7c7ef9034a087138408286170d861f8c33c460b89b203fc1688433086a182c1aa8f830f5207c281fc78d20a20e0281ec46702b140a608c8627063a0aca7fec627063a1a427d9c09502bd3e1601f80788c471f7c08287448bd3118c32a427b8c4609ec2f44f77894219e2756c6110cb61d1436187df0fa21f0c7564f618cb6184433c41159f66109a06dc11501b529a632f86110d3619ea3bdc2c7207d16661ae83d084f316640adc5590ef61e8a076c02d06a500167b08c1f01da00141f28f991846132c0ad8a69185209ac7cc8c231f4e309c2fa847309aa1f347bb86930d5a307413c8c2a9efb13547bb47a782361e9a7b0c0ed000a0f940ad84d31f32088c7c884fb18463074235848b0d26309c13586ad185230ac26685f504f309e4308865b0ece3d7c7d78fc90f761f44756c6790c6e19ac2cb85530b0e177a13cc5f5099a10ac21380dd208503b600283e502b629a4612826b01da307c1f683e9183a3084039827901a103b60ad8c25000a0f9444888951d5a30741f58c2104d6034c02f806901d93b6e32d866a9d5b056c135800507ca39e603980d29ccb3d8421340ed8742136c7f48f650786033c0a78593014603b41ab4e2989b62e6213cc0ad2051001613c84130009224e5ce83ce911f0d0c81a83b70107) (ReplayFast.packedGroup 6 0x3e728c0c48907ea13da8bfc4cf06863d8a8bac4d522e945f626785f506863f748bdd073084d45e622984f6a2ef02bc2da83e0a2eb120407f8432a2e7046418c864681a31044068517187fa13dc229845707ba12f40ab50dd899643725a4c2f105ee2d22895c96302ca25da02fc265014e017c065463d858a18f2885c6112215091e04482469f6b11bc7da47978d521e5a870c2fd22551dc61b990e08d831dc433b86c08ef711fc3bd500f89b6403a8b7c69d22dd459627491649b8313146e044318a7210c2174c65b05d104ae024812aa1d711fc875508f8232423a273c4e909cd129624084a4a2df197c17b86258c2219ea310c6250c423fc47ed868c8e2f106438b4f638bea3d8c213516d87d60d741e74fd78c223f5c7cd479d872e1e728b5c33b20db13648365169872e092a8b3d1670d4a1a84481516792161a9c4ad516588360cf4249861b08d143b60a090eca2c711e42398944a2c3144c28590690ae9457e19d833f09b6457620583bea1af435c3ea515b88da13342fa86a10ed610aa33ac4cf0ce945660788f74a2af1f747db866a9bf713646fd51558fba3edc7cd506386760cfc8315153861e21da8a7c33b22671204268906ca25b0cec6fd51278cce1302891c5f51b75444657d88cca19307840c4436d8c260b1c1b65069882237da6f2c33b067a12441c749218c4e3792489c92107d20fb4489492192420fac4884dfb890e44426fbc33b067a01c4248838a9beb0ffc6f8495d9bea1a9c34f895c9beb240c34d890e9be30cfc19e8c229bdf0034009807d082201da6f5c33b067a43226f4c49308360cf430f8de5822211a26eec16310b5374608c82b69b8b23bc1a188f6874b028c1d283dc9b871aa48554dc188da13c26ddc4cd20d210aa252c4d1086910c6218835685d31a647e342e785d21294173466d8cda127433a49b39366026c4d345ad8b5a169c28e4db3864e066c15a4db197a22f342fa8bd2917322e445d851c9b5f31142d08c569b5b35245b38163158136ae62c85a1188d369e1ab83be8b0b161428e458382c2296a254c1790402145c00c445182ce28ca195c161164108d625984a91eda08d41958dad096612a48a7814e86570cac6fa832f1c050cae194832b1bf508d66d68de908a2160c6d382352265369e6d38dab041636c26d3c209042a37722c1c4511b5a37a427484eb224e0c9c14182351b4e36ec1068dc288a336b46f49133046a174c6d78451096612a46e2845f851e053a228c45f08a20cbc89185831b8136be6d9832f1b5e08246e84db39bca08246d94dad9b5a37a625984e509d612a40a780f11b7e28cc0b38b209b7f05840b28a729b5b12cc2548f6d1b7e36bc1968dac9b7f36fc6f48df70662083c6fd91531b8136fe27484eb065a0ca46f58df11bde0c9c6df83249be30cb41978df1096612a48968293029d454e148912c9bef37a41098df6a25b117c27484e508a21ac42e686529b97314434f8c589b7f117c2308213042a08346df8dcb050644b20f2c53303ca00ac0c4514983be4522893c45f09d211842759126a1fb008c2ac90fd0301454637c86c900a5453e149845f09d2139422886b10bb2194a2c1c2910ca1060e2c18182a28715240d6512389d2139489191430d4a1a646ce514d96c20d0c5ad5129a2522da28a5c30f193545262a49147808606b28a2c2830565450e27484e52286448c6d0869f1b35450e27484e51aa2352434d8d4c8a97152c0d45141808a069a89fc6a50d32325289ecc770d2e31f289dc043034d44e602191378a9206aa89ac03500a544ce27484eb064d44c623a8d1ea25f0c0c17e82f71671160e2c18092a25b090415a512b862a0c245a55129860e33ba893c327064a08e415a5125806e0662891c4e909ca1a74890c6a70d46367a88fc04300313d5e09380529d6b0b4c09a47d985a21f6271acbcf17960fa45e4479f8a961e7a0bfc02102fd3826249865485430a840e581c91c690a8675a81d11c110a7e150844b053d16ae2be8f56877b12347c842ad8b4219f2125c35d07d60f42095c4670d121a2c2a5824b055a06ba020c0410256443a1b3c5ab06ce0f6a1a6c4d707420fc42c9834d077921de34a8876870f0e1c298802d06ad447623a83eb09e1446e23a84c909e118f630985570c7910fe3f087e30ec23f941e7843f09e103de243806701ee04ba88cc0f31c55445e2f38274a22b00b4298838706a9444e0c683131db144460798434a21f00a403e500583ea3b0a75ecea71c9a084c75e4fa39f4618fa2bfc57f03f93cde268848109f11f1e30887c68f4b131c278453f8cba1e4a1b1c0b300310cde19b853f06c61e942ad40fda1f23cdc32381411bf203f408b9004a21b10442b88390a2171a5432d863b202619e22a7c4830a9d224e2d0835d072e224c340506ba1f241aa884ce13024239fa835d06b072743e40ae8df9022e0e4a883d0110801441605080a70031440e0a28143220301a402f8018a1ff101406940d180e6034287ec77f0df543ee1088e98871b01cc1c650f9828e044c0ac50f78822034a3edc1470fb543d631d82b10ce943ce36487a4a1e30e5c1e950ef89761a32703c1171c0d43b60558df8a1cb134c87250eb88e211ec56447c38f8618fa7b4c4d31ed1103e244840f09f943a63a6844ca1cf161c33850e5881213ea366c30503ea3c1a123c1fb0402)) (q (ReplayFast.packedGroup 6 0x1b2c36340df82c2037a636c62706361a42484c6270636433a482c30305fe31b2305c0af2371037e3058ced121224144fe8f7d1a4a48ac6a180df243e354206fc3430996105c09d810308fe138c30880dea1a31ab486851818bea40728a9c6270d11182e23f84d50c16454c8c08123243e0014913858d22463514673830f243a3eb431251538c1611fc26a9153243e46064f189f70bea001420b84cf0b1a487460787d5072e1dbc4fa842723020d0c4f851538c16489c8a989e313fe48b44fb51538c1611fc7be919922a600128cccce719de47f46705153a43a1f2c3ea8fc90ede46642fa91531a8946662678fd71a8a4074693460b874e48bc16782c71f323cdc24084d5233248ac4ce89d30bb6175c305522fa2ea17ac79b84cf08fe1ab49158fd713fd48b61d5830f0fba1892915c4131f31489e32d865d19dd487e35687cca3b3184c160863a8ed7037407f8ae723d217d43b54171a43e05c45569217157a29cc578813b0cba473490e8a870f961f5c371901b0e4a1cf417682eb03e609bc8ec8a9b0c260b0408382a50666054c0c58259012a16c412951d98636476415d82cb244e0aba8ecc31b0666096413085b123b2296a90fc17114e605c45568abd15e645bc3ee8fb715e2487626791d2a3f30c0c17d8cdc9bfb0bd490e417182c205c2380c5f50cdd07de5d7825d098505c60b88d49245a33a432e82c71962048c002922b0b1a1f748918d3f01fe07dc2f9c31b23f107de90f88771a9505c66a48dfd196233a430984cf11fa23e4081847f0276197418380050b1a474c87a87cb0fa217ac2fa85f30bda1b8c80d87250f0234fc0a982a505da1dec07f854103ee3dfc35e8d210e02155c0b84dfd9a9237f49164dff8b621a426fec0051a9233a44fc922b0fba1b9432e813b099e040c271858d23a61f2c3ea87252462054c31282ed012a352c0f9831b245e1ddc6ff8dfd0b76174c12a52319a9233a432e813b099e138c1779221245e1ddc20b921b01fe47e2917c395072e34dc05791e2a45b33a409d921318ee00148e6c65d099e4732915c65d099e3edc3d68004a453163412e91bca01b197c806916ea44f066c52d522587fe02bc06752238ec21db2910d21f19d20c0c689521f85ea0c3c6a5521d85f632828f1c5af23c547e62d891f8a43734fc17a8d08a43305845565217957a0bd45565213a4260bfc17a8c66a427484c67452159b7e0012909c30b18ed160e2c18bcea41f144c28d86292369449e28d8517067e449a8edc4cf17e6476c26143ab89c604ec32e83aaa1ef01c487b50a589c627b49078a1a806300c48524f8386a60d447c1802d0a6207c2908c3431555483e09d865f072e4034312520d93ce483450047798e8a1de2906c5572415037e32f830f0c4a1f743ef8f5f01bd482e308865f061e4122216c3f90859482607f8f7e86d30da42345207834e06a4024854c894b12047c58fef094948161c287a906a9480e2be8200a40311c45d051ff88aa115c159419f88ae115415a9161033d455e32d9156a3fb18448bf51fb8c4e1002607c65d2196303a8abd15710ed47e631391a90d21432e27190caa3ef11c423d8d5ca3eb133c71e863b0b1a1eec1d58c48a3e70e5c1f485a1087e19fa8f8c57d03f947be7f291eaa3db2b8c8f5c3e90f4947a61b98ba115cd38f671e863aa3cf136454251e5a3ca0c3c18b8c66a3cb344c1858c94a3c70ffc1ef439b9efe0e6a8eac1f523a9130626c84c0a3c316cc05783dea3bf33d42ab8bc2a3bb155c2658343209d476e32d88770b1a455a0cfc19f0031404e80988768877136421d5095a12a07c28ecc19b04a1475e1d4876f084d47368e981f52399475639282eca3a719743d65095a12a01e28e8c14301b5473e1f689d4a39b4054176506f8bea41bc5d051cb861e1f1a76dc5f50b1a3b6a8e4cfbd1f11471e0568bfca38b124457d51c386ca0e921d5cfb71ebe133c23885f5084e0eac8cb4e6587da0d0c73284f08bdf163433643ab875619aa1cdcf8308750e662f58ba686c307d417640dfa06a038406f91970e8a109c1cc839b06c20d7c2fb85ef0d75470607991ad0f5204ba653c2fb05ea329a897d12f16922d628dfc5eb0bea45d454c51bd86663f043364fb989120fd47dc51bb88fe0b3431f4e3d856219aa2b3c1791c7915862b085671fe146e61fd85b309ee114c1f051b78c26184465b518d81e246328dac33d083611a20c3c18703e10ec67368f4307623d1a827c471209d46ce44c8165109d46c64258165110946be5c381651b2108f611e82390d2146b66fd84871fde462a8d5c44f08ba04c283ec45520f946a625784bf029d45860bd81770569171e13480cf0b8e0952743ce87084a3c82813c453204d379603891611bc92d2617a8b48a34f03c46fd84d9090e462c29c83550f524696146812ca3472edc1308c10a343289c8cfc165132946764c7919b82ca28728ccc40d09ed465e20b84cb0ea1045623d84cf068617d402dc11506f1016602c800100b53ad60888eb48c7318e42208640a32b3f248b7504fa09e1902865c13b219503de6fd918b01ee3fba8c9c11100de0b5c09a512388e2448a8c8c2dd2159463e4378871003101960878065025d463603a909ca31703cc3cd518985ee460a8c3c61106063e728c2c303230519d6267847709e21e2c7db85f50ce9460e30884cb0bea) (ReplayFast.packedGroup 6 0x446424380f31bf605140a1834f003221e485950ad86ba105c3e150a5a0b218e2803c4cd1fb94006079812e9f9b134c1f79179205d3f062648fb988ee4352636c5b118d93e2e3568f689be7133c33884a1076d179620885e48edb104c35684fc82e305c41be876d091a03cc1d38dfb09aa13dc7c58539240a46923b6c76d15d605c41be84d5091a13dc20989f695d705c41be83a715d60dfc8d34aeb82e20df426a848d09ee104c0b8837d1122123426a84f70eda2e6c7dc8aeb05822762575c1510d5a0fec19289d905f6288c5108a01142a279c267847b072e2bac9068df305ba267a7b1cdfb235a03cc016812c8edb05c41be848d09aa13dc3b68f63173646dc20983fb1f820c544f184e30276197c33d87dd0756465c1cb8d3a9f83104c4ff4315862a452a320d2230c813d8e0b8837d091a135427b84131ec60df40b884d5091a13dc18184cb082e0fec8c290a49ec71db41be817117362e5c7b182c113c13d8e3b6837d02e22e6c7dc847113c2184c7b18a2e9f730dfc1be4f67868619027b1d17f14111db60b8837d0e2f1ab4448464188e2132c21343b1868633521c1c2cb05822eda1bec37d13f2289c2678383143a17d43b689a10e2e05c48e2864087070df451384cf02e2190424889f9076237ec079918b0bd61db44d083830e2f276c17d810713d2184c1658fdd0f961f443eb901b0f021cf41528639037a0cca1c1c4e90222189c169871707063d9a3b6c171231a190229bc53706a119061be8a0313f205c4513876d13420b2c2ab8641143a17d48ee4641940611ec243918b0bd63d8c320476d86fa289c501847b0eda28748be89e88edb0df4501847b13f205c41d384d9090e03cc8c591ad0bd61ea43b689db0c260b0431d8f638f763edc80089e88edb044416b813280cb1244079834b00ca37ec19d8f4687eb0984199437d82e20fd41be876d0576401a3b6c17101e205c47e68071092204bc0888fc108e246443b68bf119b63444628826123721cdc3c090410aa61e123b6c5f5099611c40b8849100e204bc08890271bfa1db43098f63068210441c5476da34630442c691bc86fb0fd40b88fb906fa0aec165876d01e242b23b6d1f717d62f5c5f8917d17850df60b880f123ee05c43b691830bea46446b08bf106863144130837d0e6e34448dcc2f506650df62ab878120a2410431f8cdb088e0b4c1be518382e23f066c8919118922fac1308d092436487479ecfc106651db68fb81710eda3cf2858c61321e91db60b89191216235843b68d10a16342c467a8c3317ae0bd42c68261237942c6265834322fa477c8274f3da3ee36446ae919118922fac2c685570cda0ac4320476d899645f41a18f3d17e10fd60b884e31a9203c48c88bcf07ea124484c8afb057632c4309828d231633a469f813b0cba11c42fa91f487eb03c426783a71a42469c8fb85571a7e17d41a1842707ea413c3b6844705761d341bed0b106f946061309054a01b09844d04f8385ae42b27a3cf6522310ec631586b102e23e0c7a3900d23020ec45138a29230a28721d8c0f109220544208878515f647e487b82690b9e0c9c1d851819ac2358c8c28d5ca01b05c431586b11f063d1c243918b1f7217ac7e68a271452133c8c34fcd890e462c079828d21313d1e0a88d4913f2352c690849101e22bec3c28cb1000a43dc18a858d04d2173c1938f469f0705c41b58f831f723f34688847b02e2133c6898611060621dc32d87dd0fbe3d7c7db87810f5a40348c08a1ca01b03c48c88c490bea40323d6c4cf0f59403631d82cb23b53f360b880f105ea3f348b787e50e7a4034513919118a22fc4830c26105960cca806d16f0fba3edc267918923a63122800c4cf1fb93f3623d8d9f22fa364a7dcc3a7234d3e0e1b583a71a9227e46a584cf0c2203c48d391911a7e2f3c2fa83430aae0fd279ec557209d2666800823087eb11c44cc417187ea05c2575c4e302764032482c4cb20c10fd606f808307ea25ea3abc5b307bd0fd61fa808301be3df45678fb909aa138c0a883a7243e1f342098af9245613dc1818aeb08a6105c2658343156204ec3ab900d05760b2c3198395072e297c571826b0c160f6c7c183270b823cf23abc4cb082e487c57c830309aa138c09d916f201a1f941cb873d15c6182c5458a770d97097419943f58106037c7be8acf08f63ee490f8af924562bac2658343084e1d9c04ccfc922de2ac2041c37f0105025e181887681270d747d84083899e3ee406f890507ea43ac7e6897512de25cc1a185f5072e0d741f38083084e04543b3876d0aae1d6c3a6875707a20dec1db80970132006c2c680930d96014a7e6d21f245a0bd48fe91572306163453843f587ea46e2482c4cf1f72037c26a90d1237243ac482897512fa25bc1a185f5060621dc7e68426a45f45ec336490589aa182c86880df120948b655591851565455e8759156a3fb43ac267865d0ce21f2c7e4916f22af2b448be8aec920b43ac482858d14d6299c8be8a70920b133c8fe8aab156624142fa9156a3fb133c09d82f50cba19c43e58fc922de29e48e68a8ca373133c7dc80df245625f418188770fba3edc8ba85eb1fba25aa7dcc0df12da3b6e06f8f7d156a11ec56084cf243e2b0c9158abb068617d42138faf0fa23b6c00243f58d5a3cda1acc3f506ca12241ac8fb8a33314dc29783888d97)))) (q (q (q (ReplayFast.packedGroup 6 0x24c60b18d208ed7020c288c4cf06fa058c175cab507da13c43c58fb7000a4874551408382ca058402f808305d625ec24684d502e213dc2038a1085d7020c02f816509c613540b88f7d05d603c424683bd1736464427b8be1126235542c18ccb07fa0b2c2ab847b1aea184c08390ad1ad90bae041816502e2017c0b0884510862b6c558840902760bd453b81c501d603ec1758af90cbe45bc3ee901f05da07d45458269087b033c06980a1007e0062175d21f0105025e137818b0569020e02f816102ca05448d08aeb129e254c5788d7b01e242cc8c8908b1a2246bc6288bf1028a050c17a84710596098443c8333025a409c39b82d30f02336c4d690411ac2154c24884050721017e04b805f02ca13540b88083091a431c5cd89e509ed020e0b28171012e017c041816112e245d48a590d512e905f623890cc812f020c33b805f2456025c3f2873d0fc61ba43ef87810fba3d7c80f865b060618440b0816502a23df45cb90eb02fa037421e840921ca457c8bc8aab14e204ec17582ed064a309c0f981f5020e2a140a980950b8d0bae5cb8161155604ec2048a711f2203ec075851105760b2c52c82eb05da09ac13781f5019e067c0508a848a233df426a840921d62b2406e863f20f2155c5558a7114b204ec17691b905a20814101828f1c8d10f60b8918315aa1334215417d82ca017c5cb8083245605840be81c59efa1354915840921ca422c25e900f077e164c2e98357005a034a0bec1712306435456a405f8106025c3f2873d02c205940a8805f225620144018171141a27a44db806313420b2c13091b880bf18ac04186770d62025c3ee8fb71ebe0c0c0b0816502a2144402f817d0ed64644845915f07060c940a28143087a3cd47cf8289216621e475d91c5038a38da288c0dd01e203fc57384cd23d105f60b281710c56020c33b86b1012e1f9439e830300be0b4c0888f83025a41f4033805d22c205f4845915f1ec905f661e906117b9017e0b28171012e1f9439e87dd203e196c1818161107620f456b8dbf2116144490c813906660bb416581f514b62a1c132805f1cbe3d9410481851d4d020e0418b99091a05f40b284d502e213dc5cb90c513cb275c4f28dfd1416429623884cd0bea47641588fdc9bfb03c46fd8ba7234e0e148d249ad88f626b26aec2ed012a062c0f982529733020c0be816502a203c40b88d5d13b620144018a0d05820bec4db80631342098419987370f022e648ce84710e052e665d3854f0bd6280c23d906680c7136c07882dd025a03d40318b989abb020c078817d02ca05448c8876b2116457c0a2814322fe10f60b28383211604e46fe8151214a0ccc3998d5d0dc612440388405025e0334080843c9abb47dc39a87371f6e1e048e28d5d099a17d47ee9067194135768fb8cd5135a3572852cba72166153c2f591b1122e0b2c2ab90a4a2ff09647cf88790816034a7cfd1b104c246ca3b5c0f1232205c45ee8cc7125630f416582fb04c20ccc39b87810b0635c423885f520cd160e03291a6810705f42c18161010647e42c184d502c21dac2048f911f3211ac90f8aed22fe2aca613c4d5151e46fc6138a988ed7160c0b0921f15b9160e0b0816512ee2a6c0b8861305820bec56b8aad0cba1dac6df851106661cdc3c085831596153c1b98ae70e0717d48ec4583907a20ec23d863f0aae46da288c83d107609848db417da3fa2e6c0b291fd20ba05440be919d145213342fa89e9136e04ec17a865d1fba1f2c3928f9f05da07d44e4417d82ca05c48fe811105a603c483e9161025a160c033805d02fa255c7148d7c82fb0b4c096805d00ce3e0c0b28171022241f48b0804f20ba18ac8d191ad059604ec17a865d06661ccc39b87250e063e7c175826f056a062c0d581d30a0e14440be860d052947f68fe8161010648048fcd1f912f945d62f585f522ea25d2900d20123f92b26552917f1591460e2f585f522ea460a8fec58302c205945798977107620f40b89217155a2b5c09d865d0ed646a46df8c6d150e07d4176901f0e6a0ccc16591b7a206296a3b5c0ff0ed6133457345838b062e6c2c182d302ca47f407a80f11f0604b44018063236d47f62c1816523fa48165f9826118a547f60b280f12346098412f85f3180d160e0b0858323fa160c900c161243e48ac04184d51efa2bb48758add0bea10246138ab2a3fb25f404191f99f1625c22c1c16102ca2bcc8fc858305a236fc12e8a87063617cc0cd8285055d47e61308dbea3eb007c0c051e39442281c1a18a1097770b2c1608bba816b02d41df51df84ba27328edd1e309761e1a07ac06d01ea04b28eac4091f313e7e18d8c6d1f3e196413782eaa38b2f0c5f584cd237b17d47ee51b782e220147148a0ca35b237c7148cfea3470b4c088862722c217cc8d69213234617d42668bc3027619747ee87cb23aa130a8d6c2d3025a22d45d7817100da018c7148c86a34741745f59191143936ce6d982b298b70bfc62d51038816440a8c3c40b019d4616175826f05290fce1d083f30785413e1a08553209d3e961698fa4a3072bac56a510384d6422c88180d2a2ff17d46134045808a02ea320c3430c823f528bed0d10b5e0fec25684af07b6118c3444fd587ce3f528bcc4cd240143fe03890fea297101c7cc50d5899a461a613c4cd082e3f743e587d521961dbc1ca8c26a167) (ReplayFast.packedGroup 6 0x5c469841c581be020c0308ac11a92121c483890b09b242cc8c58065238234c42f58d251ec6044426383ed05760d3465a406184460eac1be84710bea133411180df0106018490f8ac3038a037486d8ba086fb088c1be83ab877a01821bec22301be020c55d91d500c1088e06f808300c2088c5cb8ab686cf0d741f3837a86970e94051875706ce118c0d58327056d088e03084ed02e1050e08383112015037e041816301be35240a190e50d5a037c04181631a92050c7c884811a86105c1118d2508a611fc0818d5119da1844271813b061e197c31287df0fc61d14374835d02a634ec04a8f6a8287020c06f81631a92047476d8d3081bf018406f8f8b0446104c23f81030106138c913837d082e13342fa83ab0c22050c33d8679062e0c3c2cb8c6319c23f34134834a8757133420b8f8b0106489c67781c501ba2e843da912286fb3e442298f8b08263e646a28ce70c2204ec187867b0fc61ba40a980951ed6033c69a8269013631d20a1c4cd08fe0eaa06fc08302c601842098f9906fa133423f811d0286197490f80df0c220c3c33d83ab8fba1f7c7af878120dd0df60b88d2a86db1a2c34485b106410d2e756835d19c9037e06f8d3282873b6c67140618106050c1be80611a5a23ec47f90b31a7e11c42fa84cd01e2422c25e834a86d3136c845812d069e12f4033850d1b4d0d3e80c908a85d70fac6b5414385d601840418151099211dc078908b22be12f40a185f50697136c205900f077e161c1a0922e82870d2c078908b0286051425e800511ea21e409682d3195e339c205900f019a034c2d582690ba631d419086cc869703c48c88ba720ba42cc2f588c111a221f430982c50a7d0bae030808305d6132423b80f123220d3c2fa834b11da23bc6718bc90cba19bc3ea87d11fca1e04278906707ca32ac1698afb23a2426409684531a3621e41f583a51a510d2e2fa80f1000a132423b858d1cca0d2c33a8ce107ca12440389099204e0e2c1c882bb209d0d3e07880052322132423b8ce71a562f348e987d50fa23f943c084f107da347c3c284910aa63e948208cae869b184c7dc42eb974e17ac0798583234e417446890991182197415d87bc854f136c25e82a71ec906967f2911c830f01cc2b8838d04d6061a030c34f034a020c030882b105a2a8c55e8ab70cba0d3407f82eb04ee27921a6cab7157a11dc551865d06d10bae26d84c9105a20ac07f854f211646a455a84bd173219c43ea8fe5223644741f28ab907860d341b385910a3a180c13d4061869e0694041837d08ee133c551813b06962aec0308a9104ee0014175830714a6474c8e680730faa29fc7f2826509e210b41f48ab8869711dc26784170bea0eac3c58dc1000a16348e98c0f23ae1f52030caa3105a20ac23b84cf083203fc8e8800505d6474c7bf834b09061f543e885eb1fca1e0427883e507d22ae41b283a50f4e006483d80610c1e426c1fb434f834a10bc041834f02c633a469f865d099a17d433787d50ede048c8bc434f859e020c07f81631a5a23ec47f8ac8834b0db40d28083080a2a8c55e8ab70cba11dc1a783699576309c55a85f5099211dc8ad866f01ba1f542888fe507ca446a1a7cab709b61324416882b083203fc3cd84350a9e422c2f5834f156a12cc0a28f650cde1e4c3ea860f0c263f94548911d0f4e0da455c440586da0694041837d08ee133c2028abb15d617d47328ab4880b2a8c32e837d08ee133c07f879b0bd60014175858d23a638f43e59085088a2b0c8658395072e139c55c436d834a020c217849502c624c423f810309c610146748d2d196234fc690865d0bea0db406e876a9263125404180ff0f3617ac6748cb1000a04ec32e83071eaa1ee43dd8291051a1c947db82ed0cda082c1068e46892b020c0b1849512612e662c3900e926311fc6748d2d1a7e197420b84cd0bea1dac06e91791b761ed63b3858721960e54807476b8bea13342058510892b058c23f8083083203fc26c916b0f3610d469688fb0a9e422c1a78931096605147b287a7051a0a1c31387b5056910160b18d2d19d232c469f84050cba184c26685f520f2037428841a58ed618ac0d2849508d6020c5cc8c2795462af455b8abb0cba132420285f50a2203748ad451189b614448454b998ed618ac0d2849508d6020c575c37d099e2a8c55d84170bea0eac3dd878b0c76370430883e9000a2b0c55c858d09ce0e54607476b8c56069424a846b010610bc3b580dd02c634b46748d3f09b6101432e8417099a17d48bc8dbb0ece161c865839507851dae0b18d2d19d234fc26d908b080a197426685f50a2312f41df866f068245ea217c16306f90696041848308d606943b585110c5620ac4168aa3156e2a4409d865d0c26041c2174511820611ac24181a50ed6020c31581631a5a23ec47f8ce9196204ec32e8613085f0c1c810826f01fe422c25e84d90816440c1df82e5085e416a175c4cf05d5069607f848308d6020c0d2851112622ad4415882d15462adc561920b0aae27968818a529263020c49880ff010627948af816311f633a46a5920b0aae2b268818bce834b03fc241846b01061dac5648ab72116457c8d4882b03492b2607f808313ca422c8af91a902c623ec0d2c4bd09b21154229840b201e0efc2c98591069e10bc13d851d1eca3f6c0d286890b9a15424f2c1631a59)) (q (ReplayFast.packedGroup 6 0x1d844c7849912ea043482d8bfd07ca101c1fd809506fe282c50a8ff3140112664ec82f107e2287c16090a70fca1cf4199825900be263c3ef87810fba3edc3f184e10c2604c4082847f0ef6154c4da825d243a271c505837f218a101c50084570c8e2ff412780b90bbe28542c3835d111a126436143f19ee204c681f8a1d09921a944ec82f10cba46740b38975021a3f4c078813120922ff4229846b0922287c50082c120de271c191908506661cec7f284f1223a0fb450a83f11415421612e89b4a0df0c7c05c8a23142a0fac71b503f943a0aec4ec816712ea0b8416e899f233a1a941788fd320de0ccc12f89c7207e0c7c511506f821a2ff404a8fd305e21ccc3848fc91f56288c18f89c704be063411681f51369418632e90b50cdd416e24687cea09f0434824c0f11fb30b847ec503f943a46740b38975021a2ff47e989d905fa1a7c264865b0cee287c3588477058238dc1be83e50aa60c8c813c23f049e178a1e9c3d30f11408608c8646a03322440b08974984330843484e3d8b261472252c4d10f52129232bc11902b1144618685108b0b0fa43d28e3d0f11100630d8400883b106c20e84b5096e1612298c53106ad13f624684fc8093195c0d6804908d1402e8b38feb91fe254c351894a9f833f047f58c910d4631da7f5c6a50d4231e27e0cc9719261a9c63d4f778d423f027b1c6a71f3d3006351805e97ef003c004807697cf179c0b94bdf8a56008c0c04bd98a4606025cec2991eed2c360da8180934712fc0af488d8d3230a22c1c9a3111a2fbc2c18a5d17a23df45ec8161161a0ff45f38c0117be0f9c1cb835d09aa1f3420986ad17ea1a4c27b8bf708ae196c5fe8647012a02ac17783d1173a2ec2600c88d17de160c52e8bd102c22c341fe8be71efa2f641ae8e0f028210247c890e52116115c349910f17fa191c069809501560bbc5d88f8b0ba62fd45fb900f0b42196c1ca83d7173b2e74156488d8b0629740b38bd08b0722345f78583161a05945e84583934622345f78bd10b0630045f3488d972e268a445cf5f1ec5051e0a381568b072234445816714ba05042c1810d23923ef45f68bfd17b2422c262846d012a0fac5ef8397068645a43ae875b0eaa3d7c3c483b7084e44743348bf498033fac4d183fd17de059c80543fd87fa3002805d0a314b93fae05689a28b07160c445888d2166268a7f1c131217a04b22c1c88b0b0503de2438065216603da7e2c96502c22602071c0d501c53ed60028167136d3e8e895896c9f3f11dc7d141f783ee097c1308c069eef1bf437091250a0605ca7b5c7d51fca3702044c08903f53d8e7ef8d689e9b04ec083830702a53b6e01f8079001202f20f5c28903d53ad62438fe28f7313ac0a087b887a71d6c7e483d28c7711fc166863a8ca3124c3284eaf9d3e3abc0de8e8e9d5b05046fc45818b0207f271ec4df098e425a71bc6170d3e411a601c69d00c1050e30982c502850f4e1ea83d3088e3dda600c0ad22e212b425883dd17ff11940ab471d8cfe2e741eb4641821a0572310c9a71802104c7cc8c05181617d471b8c0d0d5a1db427d871d08a6115425684af17fe18843448c030b2e190271bcf99180a0014605918917f537f62098fa69b77122c35584f8983b186c3548c1c9b4f0bdc5fd4da18086076c0d54d9989161aac58c45698222187c16d91608ac715a42b18ff0994f329c34f86a51b31329e6a186971a89316e65386970d4a349a613cc270d4a316a06fc0df225d18f623d863c8ae311b42b84d6d88ee47da6b4c46f21b9224e1f388929aab13848614d29a12210022f4c4530bd114e61c3802d06ae14e43294ca79a4a1a7c6b44c5b9a9a1a7c6d04c2b8b62370a614c65b0ce1309e6a786971a99308e1618782981f3d347e74ba1890a3faa1fcc3170559020e1fc808295d70b440c34ac9a286095a4f2c3f9238524c616881f091db0c2c64d47c3862e21da3dec5ef19c51ee620d8c288f6b1a442dd868a8f4716bc3a0476b89923e6a3abc2cd151d15c62628426871315c41c44741874230aa33dc3a11f8919e63a087a28ceb03ac8e84247848e09421f8c3a107e2308a310c3ff18450d961b2834e8c071e3c88e423d863608f415b44b389661f7207ac2dd01e904de09b81528b57131c8f9453f812a165c1a28d368a23197c1be450d8ebe41441b344e38c421a2a259d01f05d912561f68c6e886b17ac8ec443185820b3454d442f86862b9a216c3e5019d1016017843087ef0bec62d437d8c2241221a6c5d7019d0d2e9088aa6838b032c069809507ca0f4206fc303194d034613580d081070d948bb4061810601841a58cb5038a350c238841701be2b041a68d2506fa2f4c1d5c0f123210df6309810709c626b416285570f721f0c80d835b06ba050c69d8c7b069f02bc2d98344869b037c041806115820d2c65a8613038a350c23880f1231a42643c28bd30576154c82090f70f7209a480d814318f50d2e0308083038a037c5608151069a12348c98bd31a860ef46988111120e242c209876d09ee12b41a78d250aae0b4c75a8fa5009e019c02e80dd01d200647da834b07ce34ea1a7c0711d690d3606f808300c22b040e28d431a920d3469284c508e2241c48580f105a646441a7812d17a634c4027855707da0d0c81f84f0869b01c42488eb4838b037c04180611582071427683bd0447) (ReplayFast.packedGroup 6 0x74e25f8158807b011c24e8493000a00f4094ca770d4a29ca01ecff3098612747e28693008e372c002825f090a123c325846b08ae114c15d8c2d0d4a30446198c4905f2041402884cd02c23ed4590814117fa02b460c80952282310c01e87110dbe1d3c09480dd2116301c61e403d86ba137c0288105031a225c44d889d1132186c119822d0b2e167c2cd81f9215615447f8851f007a04a406e91a8807b105c0c686d70db21b7480d803d0ee63d7c382829f0c2a074c13886bb004e008c81a4fc58c423ff46054edb82ca2c9224ec0471b961a4c24e80050d4a011c1708e7582ce29da24ec899113a39d4146849c9ceb227444c85a50b523f8413f87649c4300bc1a94dcb8d262f8c7dd804697c72f8c0024d6f82ca2c9a4d9c16700090bfe25f903c808f011c6e54281835245040d38513000e0e4a023c0471fe61a4c44882e4808f00146b786932032011c18e8f8b11223f12023cff309861a4c80c890909da188412f862723f61a2c2d784af008e404c17f9009017e09b44d98e74808f189c34584af09ea12fc8fd85af09862424276862104be0464804815f04da011c76d879f05720a0471082f31355406680c86990d3a315280ccc570d463162809cb230d462c927f9cff30db6404a7f9d0130d263fcc00286a30f9a26ea7f9cff320270b7c8098c4f18a21a8c002501385be3ff466680049ffb1a940024ff393723e2e34987cc9f0f135427d4f5b8b4629d26e5c0051adf33346abc6a50d46313a666cc510d4e3152616c16718a12f8e6e586a50d32314a5cecb9d07d641325cecc3307d230b2509c16714f11cc60b28b228d9f0cac53945a382c22c8a04ec543079602742d187310d9d24d606a8b9c832f15040cb455d8056432202bc55d21e6015a171c06f05c503ce6c186a301e635dc6008b7d1eb624d45f18d7c926b3d6c0798d7718022df40868bfd099a17d43518937126a284c8e480ad1aae35bc88e878b1f6e33327adcc0116fa050456e81671afa13547ef80f31aee17d435191791f5e1f44666d0071a0503ce0798d7d1f32104c50940f398022df40b38add090e03cc85c8fa897c712340788fa917c635f40b3816515ba2df45098fd3214602ac169832297c7360c68182bb1eb6360423885f5200e3edc3dd91d90c7233341688be30aae0dfc6ab4f5b85c22b740b08b7d09aa424a022c23b008938067008d689e4f423c25f8ffc8e9702ac3a542e389260b8a0e2c35d072e07123bec5a10ef90f4e1e98dc09dab128424c42e385c604d23b2c61b1da9127630d86a907e21932125c69b08ee0fac3b2824b0eb61d843c487e109e21274312476588ee1844250849b208d074e0c681d28e271c4c3b24eab97fa13ac0098015241e45cc05e4e958bea18448464e018ece1d6c7ea4d29a1de34a25d0c6091741288e51187329b4f124c1708132981b197420b85f50eee1f548034c0986ba02543ae83d0980f0d0c1b34b2b8d3e0c042d54b2986863c9a511cfc905591e6e07f879a9443136483b4a1f891e41ea059c4c707d202ca50ec4db02823ef40a74a15861a168432f86809417123c1c843c79d563b640d98f1282f705ec0bb82ae832f0f1c0cb4a01863e02e434884bb097e0f8c232815e93ef13342fa90228217042c0748fd893cf459448743b985be0ee217dc2fb05ea328a4eccf5f22f1271e4ef8c01130926d618f8fd2934f26240b889f2933f03c484e43f787ee267c59c82f31651267e17882f9165524862748920931f050442d88591ec925d61a18d2287ef0bd41fb4183810a085429381829003083474a47ff8a5647d23bdcc63165a0c1c62e4727822204341904621980e1884269872714c643147b48f8b1ee612043498005181a30246028c0b059a18440be8da7202518863108f7118111c9e24684d509ee104c4d346798b0215fc34445c38b8a0fc21bac5c307e10cd600e852106ea109419a86790ab91a3e08882b280bf017c4fb43d9a0ea19ca1b1c30d01ce1c9c85b413188ea0fb490e8f5b0f4903be70092071dc9039e32e8360816716841cb843f0559017e510805f13ce04c450e83d9144613243528165131e04643bd89c7060220043ff816712ea2ff40598a1f22de1f8c3f28fe50e7a19d407882d315f604b48428491007e0ccc50082cb223a267c50a80f506c502ce510805f13ce04c450e83d9144613243528165131e04645fe816712ea1dec4e383010cb620043ff861f05b63dd434780ef01ce00fc00c80b3142a0ab43ee87e31f6e3f94607911d14011dee02f919d07b2017c50e8a210d4a45cc3bd45739f1e12fc84743d987b2263c510805f0282423c09889e68933111c1eb43d9a336017e02f869307b240644c7405f9442017c24c8a2280bf279c1ec898f0cee017c2b98a1f0916058457d89748ae70f64600898e893328841ec898f1b32300450f43d99ee2287c1ec8a210d4612642b9877b80be279a2b9c37f140213543568f8b21a22c6427d8a0b142a115c1f2835d072e15ca24ccf71143e288435183d913b21d743b08fb70fc20ba45118f8b1416279c90e89b487b33dc450f8119028245cc323908f138e0bbc51189e722de1a743f2873d173625d416690850665011e246811909ca189c18e908f149a19047c384b909ee11a41ec80468097012c0d543f18e7e198c6e1405f93b20fc450f813105e2288c85387e100be))) (q (q (ReplayFast.packedGroup 6 0x1df427586db12c221146f488cf1f561f8c7f288c9067637046fd89468efb1a9436d877d108a20d608691648efb1a7c27586db109237a40868fd317fa0c8c05588108db7059c3be86db106a10dc4a248358efa1b6c41a8952927f046400a801322e624f605e8bfc906b1df428b85130c6220d436d81410d260cec00a80130d32255c30d808103fe421c45a81af100a457c49688f312762462479c39706ba0f9c1a1850d0b2e370c257888b0eba0f44112822b1d8914361a184731c023f54090850c871f0cec19e848f0ada37ac7e7838f05be37ba464c63107d60f946f5891c906b1df434987fd0d4a05847dd88688ffb0584438477d8efa05840b387eb1bfa21a23bec51b106a145c33387b909aa232431888350a36145c3fe86670f72136426a916309b6197417b8167128a24b420b893d119a0464535848f12320d741f388f317fa02543be493d89be23641ae8919100a24ee2088dea8ffb20d428b851b02c221c433387b909aa1ff249cc3d102323eca479c167116a45cc46648d9820a43047d548c982ce255a41ac161106a059c6cc8868906b20d46cc81671191218630d88609193421c46648359b320afc178883502ce201444e861b22be24b490e87d70e7a0ccc12e88b510c31aa404048359b321ff60b389528c631ff44a0893b0c62366449e46318ffa250449d8b250c6220d4479833b059a24e443088d9127e421c4648613226629da3fec7fd127d24e6318883502c223ca3fec93b164a18c441a88f3137624e45f187cb0fa23f243c082e91746232449e861f09161ff25f1c9bb127213345928f9b0bea24f47b8893a93770cec899893a8ffb26ec3fe493b8c6220d449d88f297470b34308817c9653121430f91b4964b18c441a88f3164a24ee0b3893a964b23cc26a8b2512821a747b9893c964b23cc6cc893d0d4624fa3fec16110c118c6318893b20b6104c3fe4a7792721eee0be85f50f763edc8034631927e18c449e833b1bf624e447985f5180221847e982ef14ee27dc4a04a7791e63004430908711b2232432e861305821e4a318c8f30c6225048b2810d14ed18c649f849311e618c4464861f137629da318c65b067637ec49c84c508da23cc19f82fd1c6e0f943fe8631136529de0b288608e0b1824243870494d7187c4ddc4eb023246d24d9c3e51bee244a4d7c06b01a52296452820f04123bb2452ce5b0406394a2bbce471ca2082c733439f992a0bcc689437786ee309c6ce4377a24235443508d4a813b15dc04e405986ee01621afc35d06be0e7a451ce591c8e080c728489b9c42053a44bc35d06860e5c1b3903907a11d1e1ae90e906cd1af607c8ba2889b137c0e2c35d082e0d0c3b9844d0e8e1d840e244a7872e129a0b7c16f0a861af22d5c1c31dad0b8e08682e286270c4c2d5474f8fc21d847ea471d857e0b0453a467b817219ea36ec1b51e311b661a18f2885b3187c2b782d90ca9144636e8a770a2226cc62845118db2315436b847b06d61d3c60a8897164a306c08c86dd14ee00f40a09173210e13543238bfd000a302c62c82ef012a0b34308916f137614443f091c70aae1d846238dab09860d747ea871d082609ac62083951f32422c05a802901a5225e36e889714ed1d3e36e8a770e9e2c9444bc1610009224e356917c8e9f1b7453b81050e9e314436c8c550c2626ec36c8c550dae11ec1fe8c4709be0d747ff8c4b082e1b0c3f180050db2315490f8c5922de306a3a7c6dd136629da36ec6dd13751c1607c84388dbb1b74002423d8c4e08f46d04641863e02ac32046df81f22e8236ec8a5114601946258b9718a20594592810d2392428c8e38a1d07563efc61b8095188e3104261903b18a9019603290b3234d1b666fe89ba8daf0dfc36b905b082626ba36bc37f0dae487c4d746d786fe29ac002803d1872058458d89af09aa37f42098c351f3213dc61b82cd08fe30c422b86491d291aee18f90ec8c9711c42fa90b08c8b3ffc53841c586ce013c0e243758c2e0c4c449403d807a1a4c3e683748c3b0c748fd4375800a0dd44dc86a31375147e71080ed02590f060bb817503d10dd636d803c80b711bc1a183e706ba016a11bc2370111077e0ef913885ff18742af865482530414611403d807a2f8a023c3431e2900f60948047000a333417f86930c3600f47e78c3711462294327865106ea0fc42b785c314ee16bc2d884c30592311c605825f07810bfe0238005199a00f445188a505fe19143cc43c187d63c5a17fc0470252001466686930c3600f47048e74853f059c53a412998a2011e0238ffd007a1a4c17f864f0ade130c01e869305fe40c4247864f0c363e5414f81290c42227444c83f10b5e0dd42e285b918860f0412f8004878329cc61984c300a2312428f8387078230f45ce8b288a3f38943348e22893b186c24785630ca90bfe17f86930b5242ac14991a8838f3b7c0e38ecc85ff227444c86930c0e3fc485585a51fc10a7e0238ffd04e3227444c879684670fac76e41299ffa04a401e8693113222742d880470c360fc470441299ffa04a40fcd215164104a634985b1063e020417f868c808f355c002403d8d26011c6e5861b007a04a4002808103f21a9459082e11b7d07e630d80811db63142094c6db008d00f60238dcb1b32011c01e82db000a04a46168047007a0b6c00281290d26372c35285730655) (ReplayFast.packedGroup 6 0x199c3dc8c0110be21d48c48864881f135428d85170cce1ee48a7840720b6103c422884118022052207c80b02c221c443a840f10c90f467b484d509ca06bc31884df083618341e884fb10161a8c8a7912702c2219409c885f09960e5c606460d91221fa227dc7fd07a313540d78631127e2c6427d845707ca2ff404a880b08fa0d7426f860d07a2127c1cb8937118e1a7446c460d8ec21f848b7881089fb487c20984e5083613f426a87cd20b6449c3498f9902821834420816110d91836030886510e2462443a44fd89ca106c26a87cd22be449c349892f00c2050442f447ba2be20c2207c2f713ed0de60d7891b022a0e9c3fc8413243e457c7cc891f122224748c48914822b0e9c0d78631081e045448d891908ee0de442e847b123e45bc3f18fe523d624448af87f888f706bc48d833b123a13240b39087105e1fe44628dfb22be184c1608915136617d47dc437980c21fe208ac11506f218c4207847523d61e243ad9169012a0e9c0d7847b0c1a13f485186db82ce2102306c47523d61e243ad9169012a1e2c7db84c70c1a2ff4851845722d61b6c32e866f0bea059c41c46db82ce2112306c47523d61e243ad9169012a131c0b38165102a183473285f510e1183619d8dfb21460184432447b822a0de4318840f035e11d48f5878b1f6e131c407865d0cde202c2f5880f067617d41b0805e86f318c408a840f035e0de43fd8631035e103c08a837908f6005400980bd074e059c21d8ead0fd20504393815688f718c40d783a7081e04541bc847b02ce10ec4da87e888f7145c26d851b0cce1ee421dc1650fd50de61f5837922be24ca1bcc65d0992446c3c58fb70cde457c2f5833b125e17d4494836181fe10ea08ac115119d07161798360822b06bc318840f074e20144a5847b038a2224165855700c221a41bc8fd50b2e04548258956822b252c444855707ce11ec1ae81151e4e251446689ad0f821d34819804f00a220f4243810d20010de64a5855707ce11ec1ae875f0ec21e0482887e1208240cc1bc916f119a01441a18957149a20f489689448aeb3de44d641158aae04544a941c584d6252c0308869038a3edc4a9865d0f5a22720e2c14107ce0e5c4a5847b06ba137c3ae87dd1faa0f448b78597012a255c7938157119a115c080916b0c2607144a2422587ce0e5c1ae8fd5044a0f4227ec16510d9103e0d783a7081e1a9c7f5440fa2ce252a1d3c3a70fed0e2e03b838a874f0e9c0d7860d11fe1b6c356888112060cec00685130a16004c27e840f21ca3cdc41688eb0aea01f46e2855700a238e236dc1af1206183447f86db0a2e146c46446db90b63e2c030460d835e240c31887b712ba1b6c47988ef0c191b6e1f486da91df131c477814113751836481890f0c22197c4ae8477208e0c24186860c8f6f06bc1d3863112061edc42d916700c11ede48988eb1bca20b4475890322ce1edc47b8483890645aa3dbd15f210e23bc46183e90f6d244e440890307d6242c8b3911b0f1a1e044d69087118508961158221044a3afa306c8c30e9622aa27ec41309f90e9e3fb81af0c620cec1c688eb122623fc36d841312060cec28d850b074e0f9c4858f9911ee371430685f51e95244e8af88ef06760e34475890b22ce04c400247b79b821e343c087b7121523ce030885a8d5719bc7db905e87130cec19e8489081a0e221c7c31d1f1e04644d1427d8d5224220ffc46d1cc906be489827d0fee243c8af838f04fa23fc355882d1bba09f4318893b11d6186c355882d0a2e00542898013210e05043548081115607fc0d788ef067610dc47988f692271aac1c7827d0c62197c47f882d0fee11e4490885b1272230c30b830910b623fc33b800d0026263c4dd88ef1276244c2638947208d26ee275841b09b6449a4a3c697121525063238ff717f924e6275811914d62ca424788f711d61d2c45585a122be143447749218d5609f4416838f02c623fa452c8a51d423a641028e488d571aac13e87f68d570e3c13e86ab0c611d9e0c690048d57242c35586dba2be23ba355c39711fe0fa419d8dfb11ee1aac34b89e7021a41a442d866911d51aae19d8dfb11ee11b420b865d0b0a04ec827885a871f09f46fe87f684fb09f436d838f1bfa1fa21c7cf6f04fb1aac1c7827d0db618c419d841b067a20f42498939072e25044ab8921119a254c40290690d52307448c888907ce0af44a386691bf62512334c4cf082e0d0c23790cb0ea61d9c1db8669084d251e19d8dfb128a0d0c1708f3892830e5c249813b09be0cec32f8dfb128a465c3ee895305d2444249cc27d119f24b48af88048d5709f436d904f107a122c275841b09aa050458c86ab224d232633384d50f710e3e13e88690db63dbc40a427d8c620e3c464827d02ca21c213ec4c90d4a124c19d851b002e05943f58dfb10ca233c49c8afb04f9233e3ea8fe5223a3704467885c927300342858fdd0bd60b8407883ab03120a52464c38f0db61df60b28814871f1b6c318877d119220d442284c9106a186c19d8517002a10dc41c89390f121d6c3548081071e20840ff882f0fd2457c4188fd522d20d0c1128f0a927344746e0882f119f0f946f548c98efa1b6c31885170a36232432e84c90cce413c42482f702821ee426c84db107220c423683e9072e02cc8f58e37208e20843c48825088e0c643ad89389193)) (q (ReplayFast.packedGroup 6 0x35c00180d90332064c2a18547043203942a28ddf08461b0c39682ed0cba17ec3428de281cb0d1c1d683b30bfe17f432e862d0c6a1de2017c123084a0392016c6f90d9236a401686fb0efe06d420c802f02e636941c383851bb230942a08de10c6615620b9c021036a00dc7ab402f9b5200840da8173005b00b40178da51b6e00dc0db41738df61dfc37c86c9096a106425581731bb215042ad836b016a0d4a0b9c419070e14c46d2836b006e015200fc01f036a0652000c1b500021bfc3798173032b149c2918ddb1bb236a40bf820f0b9e37220b9c0010dfe1bcc00fcb0d004236a2000cdd3053606d420c81730dc21bc40008fed0332376427f8b0d004e007c6ea83871b4900060da8419000200dc5868bd91b4a14b46ec83871ba905ce6e9829b08b60aec22e818b056e06d40b98195224a086c1138da51b9236d4061832913a505ce6e9829b08b60aec22e818b056e06d428182291b9a05cc13a800303260bcc18584b908ba056459d42298a8237646e982291bbe0a6c0da8285050e36dc6f085b917be376c37c87430a52064c10d85c51b9114a620c80371b4a0e1c6ea8da9076a14a20dbc1b7003e04948a88b0c8d371a6c1078213040a3a6a34dc6831c96080c72a4683840e084472140f381e634ca260c2cb05822bfa1bbc419098102ee3158376802b004c00a80ba86ef0ddc31b869b0d2a352233fc46f203919e66b286a51abd19ae26d80b48c6f0ddc34f869d0d32366a079c0f31b0116d651586991459145e6bd86a31a59144e1909153064d027669283431a8500e601c822b010a027227dc8a309f63a7c1028e9689f7083c1048eea86b3005c1ac83ff0fd90d6627d85170a36144c28588b90b6a22f41ac88b511561a7c00b833d067e0f6c2cb865b0c6e22dc6f588ad22361e247e4867d05ee229a31bc4c908ee3f2c30644fb8fda0d6445a8017067e0cf41ee80ad10a60cec0b184fb1fd20fb4457440f8bea3d9a1acc017067a0cfc1fd83db0b2e224c45e850b1f4e3e6445b88bb1162184434a865b0c1a11c42fa84cd0fba1f7c7af8fb70f02109c33586370b0e154c29a8359081d199e1fb877a830700840c1465985c2400a318c01b2269016e265805a894b120425246298c4e19e20ffc4c703fd183634a8f608b6b37c400b457d9bea005a29ad063002d134e20d91268907132c35c443f8d2e1daa1e8c07322190c561818314849b09343cf43bf818600ca1c5cf111d52083c73041c7815602220dcc1c703723abc0dd81c11d45071e1c581c70386072c769438b9d1e3a340e78e90837306cc0dc86dc86f315f429a42018a1200241004149811207ec0a48df884972e145c685f5171502f65b38b610bea2d9205cc31f0b6a02e46948a010d063082040c48d0ed9005e00b869301020de403083be802f005c05e808111be234c44883d0817b005c469816501030de405e80171052020446f8483028213543dc865911a60b34125908f11c6453c45f86a311b6184c26682a98bea41940be424b8906050400b808111be135420d84eb224d02f62418081002e237c38b84d50a260de4315810d09d612348da851b0c5213dc0a0810d09d612348da8015002605640ab8319055202f406290a08103005c469843f002e120c46984d306f211dc318833b021a05046fd8fd317fa236c1778095098a020446a911d04961e344738781211e238c38188be8103120c1bc862b092202041bc862b127e0e2a27ec5a1060219fa269c379002e1a9c4694483802e215a23dc30113ed0f460b0882886f30f4423d88051ee20de223dc3d106f2005c6fe88de87a30de423d83d1002e239c4698835087f059c41443d18c620f441df847b0906005c306843f0b42229c0558167214620a221fc4fd07d2131c1cb843f09a619fc59582fd114e1d2c45f460d802e234a27ec69f11a513ee41090691159134e1f484c70882111c278878f0f61120e00b88d688f7005c42b816511a5103e457834311590f468af83bf802e1fca1d3c3a70d3e1a944b043a792161a5c487438d86760cfc20484d3077d0de600b88e0837b063412d8ebe835f168478741ad82ce1fa2040c071133e379200bc081002e0e9c31881ad035e06f449f843a837b41a423b86a702ce059423d881523d6421c3c49195109106be0d68081002e0e9c0d781bd107a0e348af892d02c221a42758141210e0de44ab438d835e005c0de8804835f0f4400b41ad8102005c1d381af035a0e341e8c37f20d220121c5c015002613ac0868fd317fa0e2c907438d837a23342188613100a457c4968feb12a6133c08a84831289045608a91bc86f3254c20d86772312449c26c8944837b3df41bc41ad8102005c1d381af0c620f440d68167104906b617882c10c2611dc353833b0a26004c0b387e9071a104423d81ad05ca206426383e923d63e7c76e8795037a415a1e8c017074e06bc00a8013092241a421d8141021a3f4c0ab8eab07170c7c05e43898bea1aaa1bcc33b001a0cf40098489071210341c542b1821a1e4208ac2b102f902060d783a70102252c00b86db20d2202a040c1af002e3df44054017874e06bc08a837909fa005c04087170fd205843f540818d5a00540098b1908aa115c040893c802f06bc1e88693229e103c40584d50a36145c33387b909da003400b8015002613ec4998171231d13ee26a851b0a2e) (ReplayFast.packedGroup 6 0xbae1758d5286a302040b28d70810302041a5cf711ae502061a58d7700be05840408ad486971a74030805e868f0d1c0e78c84868f017c3a58b7702ca30046b88dfd1ae5073e0e78b77180205946b98f711ae1073e02f81cf0b2e16840e68d6a839f073c1a38d70839f24a449281cf15aa12345cf905a839f0ff46b58f7d1aa60d741a887e10ec21a6432d847d06960f940e743518d32196c174867d198a0bbc81041cfa0b61f3c0e78ad509160b346b943478d32196c49489250992059c56a810d068e47248e3867d1aa635ac0d287e2839f1f3c22b8649039d0d2e1e783d5093e02548218bfd023233120e7c6990cb619f43f2873d066609643f087610fba3edc7be8d5307fa35ac1ae84d51246249c27b80cf091602540558d7307ae3214885837d0bda126c1ce825d0aaa073c446434785ee33f20ccc48d03310cd66538d3e84eb2f5434b8bce841316bc0e6417382e63bf42bb82091d61073605683ff07be0d1425e8bfe83870cfc13a41bb895a12c404841b38376070c8a481cd1e3e06cc77041cd836a16aa0ddceb31d4e07340dd8e0b22923a4a0e4c1c31d663a9c0e68e0a8387072471881c31c4d07260e4838086530cf419f83db002d0c46265867e85f70d2c55242a9973a310c61d83ed185d09d619e8275002d0a6e2d980170b59098e13191e516660c345c7427587fe0f72131d1e516a502c60588392842307d41868eec83c7078c10842519cfe048c7754245848a04840918e14848b38140938e80832b1a6c0ca423d8e1e08b2046c1fb011202340ab42398cbe07d418684b3216d08a630f8ecf056d080e101820f1cad089e7538ef50412397a0cac1950437086c10a8800843739141058e4e84233a84791820b1dd908167268ea7040a3a72100c1f5061a3a0a0f1c1dd1d6e080c78241dd840e43ea0ecc2591d7a08441078e6e83af3c9c126815c83ab05047078fd103a32eac0a741cf8a4a163a09bc3db07ba165c04a81370d0107061748fad0f5906fe1d09052836f0bf471b4199821a04ba0cac69b1d4a3bc41048e5c8327133432d8699059a062630882a883030bec5a282f116a905fe1fb866702fe0c141888b4a82ff23b459d416d82da05fc74c820d1c9105fe10a820b1ca505b67348eb704123c1205dc0bb14a205b200dc01b0e3a304a0b9c577041a085474b416d85920af454e415f891e186c3548fe6824b097c19940e5821a3f6206bcfa301ae059c06cc1611321035e4fc8163131102ee05d8a5314a2297205dc0bb176a0b1c5e840bb857e29445dc40859f9e123c21440598ee20dcc236847315dd015e0bb817904a1015633186651fb6441a029c5691195005619e80170afa00542d783e2806f11dc2368d94806b21e4097402f8e4a1cca016c1190156057a013c3ef206d00861a9820106a1007e1228088803b0e14076401b859a1c745324001800236e400d81e5000236e414480011b72006c1488de1003e37546ec801d1b92106422d844f1b9e194c0e78633051e36dc212805f17da01bc0918ae8803f10640008db90d6a006c29e8dd90056116c22e844f03120a44144828303ae01cc6f086531b9e373415a8dc70c660a644ee401b800236e400f801b1bb236940008db905760a3c6db8125089e1174099801d1b92106422c845b05223784329863315d210946ea8a7500621ad41c88da90776084c6ed401b9b4a00046dc82bb051e36dc092844f08ba04cc00e8dc9039a10646d4801b03b229641488de1084a1bd46ea401b9b8e00dc00d801d1b92073409280530d8a00746e481cd000236e414189351b9900760008db9052200046dc8de1051e00046dc801d003f0a246e7401d803e36946db801d000236e420c845d089e0aec0928133004206c40ea81e31b8e376401b85410a4218cc19a8dd50d6a0dac02b4021803e369409280011b7205d420c86f51baa109452c81bf03a2371c6ec85330a92009a00fc0011b720a3c6db801f1b9e00046dc802b03c2106422d844f0aba079437a853b1bb237546f08653084a18cc5f681c11b8e46ac010401f80020a246dc40018002373c145801e804f173c2e2841c8043106c20f81770086006425c84b500ee030c0484003817618dc6138d468003000c6d48021004e36940e480011bb22f6437c86c9003e37646d282bb08b6117422782931bc2194c319802f1b6a04d4093805912f2031c6eb4001804e36940e48da90042000c0008dc703ba36d401a8085005a00be0938630805b05b436286c70de606043ff85011bc21acc14382931b9a03546db4027800600046e38177057612e425b84b50836106420f845b08ba010c0ed8027039637642a481dd070e45240d580911baa08f411c80191ba6057c1598029050e36dc6f084250b9e37546d484b5083212ac6ed83c5076a33f46bb830f16ed009e00180011b8e076c0218177097212d420d841f003e0a4c0148019004e077404840279bc20aec22d844f1bb2194c3198582803f12e4255814e800737240e1832d1b52083c131817e800306d420c801f0df21b24000852d0a56148c6ea8de11bb20e1c6d48da5004200dc02a805306d604942028db6800336a40da8001003e1bc437e86e10df200b46ea80270dee1b543d58743000637841438dcd052636dc09180e280070bbc0c582bb1b46105422d845d005e36dc14282b51b9a0a645f385e7222e))))) (q (q (q (ReplayFast.packedGroup 6 0x199633286788d8b143c2ca456192ea19fa297c56f0a5e16442b080028d171a2c1f683e91a391256638849518ed1ae655e82c719611ad634780ca81d3186c074469b801e223a345cd2107ce34da344c9c313921a944e64561a022158434444b18962405a33fcd311a5a1a8469743f389b60fca33cc69b0cfd127e33c86a70d46358213ac68b04ea1a9434c8bf2866b127c19a469d8b021a22346c5810d191a6e62d869b0d32358a345cbf117f21a7c5e9464b8c9644fc649869f193119963458343093d145e28b8d788b6b19942da86a30d3a28ba34dcc5b1ac11a566c68d390d4a361a347c00f001201f2345c67f06860cd2342c61f05aa3f3a341ce0717f919964ff866513f9199e3d382b48caf199c32b46658d2a27ea0d0c649179e19245e986a117a106763328ff1220e06840ce83208aa3114c22a8551183d19fe62d8d208ccf199c6be86991af5199e352869f1b05195e6988d330d2e34b2326c6570c9919263248bef0d4a2fd232bc65714561a9c51346578d461a94512464d93fa27ec35089f88c9744f463d46498d461a9c5f84637996231dc0c68bce8c6b40344db463393ee017a226c46f08990ec61d88cbc8c6334b469f83431a4118b62088e788c0b161c6144603882201cc3e445fd896212bc18f903d0d15106e20d8d1305e233722fdc9891386026c4fa442f95ae10bc56545ed88521f2c90e45ad940601444d043b387662d422d5cab702e22afa2d2c97902e225c2280cd0f0a0232422ccc1610a5236644bc458f899e30a22bbc30f15450c0e187830319d915a65c2816115cd0e6e148828f07350e26308865b0711159667580611695157e6a6806116cd15760308a3a8ab345345ae418996ca062458182c51675062632d8b6103122d922aacce719d617d4676454fa0e6103a2a6c99d00a227c22a4c30d09690c762fa85570d55085610a8f2a8573046418e86270571151e30982c10c7d15168b78fa1024902be04a80af083a2dfa2a1c7811359150600b80ad038514f617882f918cd14ee12e89c88a6717d41a344d784fe1f6a12fc4d71d69063e4e4825f134104260c78108843f087c878452b879a2b7a084c109054914761608756824b0b2c0924347858241648ec40b5874602d215cc2b9068d10564c3833d1329045626681148437086c1098682867b13342954319867a1052016c31900590d7e2d485a50b5e005c28e433986720d7a077ce0301dd045635181148a631334325452d8d521d921eed15f22050e7e1ee839e8a571a8c8de428182ee0a02294c97b1802258a293ceb5051a1af228dc2c1059a28da1a4c54f05260d221d0c3a119320bcc68c450b88163e02281c603083b0e5c20e4035821a3f4401a44158a16146c20a450183ea313a27fc2f716a512e617084930c1203e436f8705025a41f425c44fd890a18142b2864c883b0f9c2cc407180e215b4854841c893f127c65386991b21138e143804a8973445432944b788ea2b3a1d0c301074112d62d0874f055912ce30f82d50ca5127e6538d928937322c665818d17c111a66438cc7031a2f7222dc2bf05922eda22ccd13192a07d4629444f88de0f9c44b40f58156043407a442b8f9610a626f9096884b0c041818b3488470bdc1818b54883f147c36c441d80e21044505441b85fa0bdc650441585360cfc85f8016880b0af488943f7857a04921f7c9bd04ba273a1f1ccdd17e6063464a43dd86020bdc63343d58602168427e8ed505590f3e57c86a515e50eee2b785c115910ed630f868e8097012c15a4135821e017409a43b3969a0d0c5a7414781963d7403491011c0e051a1d6c3ef205d012e234854d00950e8617b8c6a873b0c6432b41d7a1b610aa026c11105a6189c8b0831d068e05740eb80ad002e01321c9c5af1eb10e4604a822c870309741308bb086970d2c65182f918d10dae4e5825d13710d4e59a82f316a90d4639282e686970bcc1788c60857309fc15c43478c4e0c746e841d388aa115c0e942d789d215a46f48796802b0cfc00a427b85aa1aa4327855f0aca1cfc7f8827a83a7074c3454079802205dc00581750ec607a4135807885573fc4855419f8e1e1ce207ac4b102ad03a6247864c816f12c47c940a5912a02dc00c406f8b2e0d12026d19308a63e0c16b806f02223f4407a80e920d6067c00c82ab014a013216dc3ff23c10956057808f04a904de09d865f061e04da02ac05509c5077e2c090aa8267124c16d86530266077c15b42398c2e08e2175d01501cd0b8e0d981b884cb164471e41cf88ce115c16f856f0ca5020669581cf1aee02041a38d74810334ac1a88b77039e35dc0408d710d3e331430b8d750992059c56a805f1fa60bbc08681cf1aee33f432f80811ae224a449283532392471c1759046839f073c5bb83511a55073e0e78ad5021a34ac1328d73010235c47e9831d198a184c1608d75099203c402f91911f12471c5ed8d531ad6155c1f58f6284cb34ac0408d71210e3314494892502ce2b5402f810d2146124c17189b523923ef45cf91c717b645046428d53025e35ac0c6825f07d6030c76841cf810235c40b38d2a81030204356836a810334ac1a58d751aee0d1c66282e90fbe1e041b5869306fe354c4d68bdb01022ddc6ba81cf00be3214209826506e702ac067436b8f9a017a040c0811a550d4e494892508ea11e46a991c915a9) (q (ReplayFast.packedGroup 6 0x1d641db8341068637ec02f4195808a08f40ca41ef959a2b8454484b515b106560f7837f03d600cc3578979032a101c1fd8141141e281450c83f307fb0b3c02f43f386ba11f40a084d5082e222c124875d13ba3f548b985a11395065621086dd09aa050401980450d5e26e400f81948493138430b862305d106560a7828f0516065427d85cd059207c42c141ef80660114357823d0db507ae01986af008a07ac2098a2a83d7034c515419987e62bd2019c033033200cc0a0837f008a1ab4357869303d607bc12480f3059e109416683fd08260fbe1f7805f13de408486f811487fb109416683fd0db910968ab8ab28493101c7cc86dd04920b341fec0d307df017c37a89ef07de04548b990de84933e640a084d515662bb419e87d50ede3f7c8bc41ef83d600cc0a0804503de101c20982cf0492064c02f42cf89aa41da124c05f12d646244b841ef9f321b7417789f701a6017a0f5c0330d5a07ac4af8961145e104c11b41eb808a08f4019814106fe1354022869303d6101c279861112f6281c4f68a1122de1f743ef888b0f02017c841863a83d714447cc84210dba43ac097c2ef12f627b436c82cd0cbe098412e837d134a27342a9824903d607ba019c37f008a1ab4167905b091a03c457d840707f61744097812d064a037c8d38017021e0a2401981e30a22300458f89f7164d00ce01080330acd0b3e022823d059d0fe62a786de87ab196c18e82f722de27dc3ee8b1f01020e267db87ac859f1ab402282cf1802265c3498045062e0b3a18eca3903262d4218bc611180214a44c3819322de017c3ef84810f361e042f5863a859f1b1411ec41301a508ee0b88a1082e7133c040409988e217d426681d6808b1ab435786930b92176c2fd8099008a416c4808329157e05cc4fd823789aa075422b87ce82e7353c5b289fb04d609a45e88c79000a0c5c1bf8d230aca08dc193805107f1011604c85fb0bb617642e986ad0d5e1a4c82d84d5008a050436e8f9905de08fc0f6823d04d6027c0a7800503f60a2c1478173059e08ea11ecf990dba135427b845502aa08fc04a825904da27fc00282ef06460b44212818b047a21dc32d87dd0fc23edc38786df18ea339c0fa822c847b31ec67687c703ea08f43f040bf93fa02fc02f41ed95862b0455d80bf8cb6022e43b8fad0dbd01162ed905b01321ab43578693008a09ac7be87cf0abe3e64030846b16062da45b0831d0711011626a85db0bf617642e4808b017e13dc1368453008a0f6c25e8f6d029e0a3c0f642a196d205c469942798b5628ea045c5db01321ab4357869304ce022a0ccc48d03320a2c85040998bf617242ed83290bb2174c35686af0d2613b482d84d501320a841bf81410dba13dc11f815508aa09e413583fd013e053c0fd828f05160f5423d80bb22c2075223dc1730986188461a8daf00a238ba1eac83f03a909e651682a10dba08fc23d8a2b09aa13dc2358f9904da06c41ea823f1396202440389b900be13344f582370246049c0fa81d71c3638642f885f90b3a09e21eac23f012a28ac177825906661cd47db87331f921d6c32d89cb13720f543d68a191f9a283a23dd05b12f1109615a828303d90a8682d847b0db609ac7be87cf08aa115c1508af702c22e4a150c259084a0a842c1816116462cd45b88051064e08dc5aa83f983ea385a1f9c16117210a862128a8915ea291c52e8a7507e60ccc15d80bb064e451415043f38cb61ccc39a8fc91f6e0fe43d68ae107e62b6223dc2690db5026626a85db20b617ec2e982590d5a1a4c378847b02821b747cc82ef0de609ac04f814f03f60374147828b01321be437d82cd066605cc39a89d918991bee5308a79059605ca37cc5110df22be204cc09913ee21dc3f2873d06660b2c1668a588133144404c86f9859a05ca04cca5f05960262379d05b1f321b7412c86f3145e1bd6177897d00be0b3419987351f6e0cf44f746f3a0b63e6436e82ef04b21b6204cc33301321cca36cc05f13ee25ec16683330e663f248b789ec88f7176c356847b04d61b6223dc6f10bb6416c2ec86ad0d261bcc1368f7d1f3201845c4847b172a292c5ba85f505961b240288e3f051a38b2379d05b04b218441368f7d0f9e300c7cc846b08f60b2c364863f0f8a1cf41998301146a2cdc0c98b308de3176c2fd86ad047e09a436c86dd89aa191c22b84f68db3416c7cc86d88d8b26540b0897a8bf7176c2e486ad0d5e1a4c362826b04ce1b742fd46df899a1c022fdc9fb0842416c27689fd13fe17ec4b6442189aa108427b45fb938626240b881030f860c5c4f987e30e821ba42fd81530276278a36ec4d50bb6416c362826b0d5a1abc36e46c58bb61ab435786c509aa416c06686dd9f3213dc22b8bfd0db21b6e4bc816113251b66294805f02c20f864cb819313290f7e1ef83e08d8b176c34986af0d5a0334045c37f1f32022a18ec5570d8a0b3c55a423b863a08ea23dc06115fa2c3c588847b16111b260308557147a2dd45b9819316d90f7e1ef8453095a13da363cb5f16d2168459645a58b4a258a1c4c4cd07111b1668f8d271a463494306c4cd0bea11c47eb431d97a22eb45ea80610b422c0c1fe8bca84772f4c5e88bd5179a36c430684cd22a9022e4ce89fb13fa27fc02f89f10c22196c23784cd0639011611d80bf008a022c1ed46658cca195a33cc5070d89) (ReplayFast.packedGroup 6 0xa841fc8b64804f004c7be80c1003a135401986931f224754204838d08a6115422b846b0916001c0138029050a02d404c80611a9e348c6a08d39082e0d74075828b1aaa02ec659409989aa03040098f9108a6009c24591d51efa007434984d1244e02645b4411f899a05ca06fc0bd16c20c445ad4013823a0e6c35680c1003a00cc08e80130d5e1a4c06f89fb0942017a04cc4e116ca2d6c5b08b5f08fe184404c860d0dbe105c1ae811f0d6d037e11e8d4e8183007434984ed0d5e1ab46a680c10d36088a060c01d0d5e241c4858693080e030411b855e818300744fe40bba2c2447c3334007a1160fec25e80070cd500e62a7833c803b1ab435780390176123486280f300660c5c82d801d0ba2104c1bf869b173628bc19280c11b2e30045c440c181be030462b8f3f1acd030660089968177052c20987cf08d63e647be80bb0d5a1abc01c84d50d261a6c0f78b8917262d645ba85f5067a1f543b780c11ece03ca0a5c0330296004e26a801283df01840b08af68333315c6008b26829702ec35686af0072265c60086da81771ab401c8af902c22e5426886f8808b185c082844c80731a4c11d86af008a1bec209905b0cee066432d87cf1efa13540198423029617242e980c304d609a41ef868f064e07ec0f782e5017644ec7998e631e5e3b6473b80391e6107be211845708aa163c0a784b103de168c0b68289050647fa0a5c0450df61abc11d84130f9e114c349905b0cee066426a803309ca0f54192831d0c16009c1d281fb084619dc067803f0b7600a40a580eb051e134c00c88a5113d0c7633b86fb07aa0c9402286af0476104c349905b03323e647be84d50066005c211865b009e033c04a84a9063a0ca47e344a9819e00fc1fd84a90052443c075889f0d9302d488044a9819e00fc1fd802901d60a3c05a84a911490f5602286fb0d5e08ec20987cf08ae1154229869320b619dc0cc8f991efa135401983d50c16009c193858f0b77108c32d814f097a16ec1ed43d588ae11541ea45bb8b2e19f4194c7dd1f6e0ca21eac0170846196c33b80cf012a00fc1ea83fb029e436409c85bb0f960ca67ad87ad06522b622ddc65b09c21b8c7e48715089611140a9877517020e5c5bd43fba11612f415383f3801619aa1ead10f050a0a2c6d943ad8cbe0bb21c2c29103ca194a0c1ce7b1cd63ae40c18f44847708ec82d83e5008a1a4c357837f080e0fec1f98a2a863b335c6648cbf089e334211dc6f90475009e01385bb075908ee02286af0db50116022905b082608ea18bd05b091a13540198ba71bf61ea41c284071fdd08ee022848d0df619dc3498b9b06fe037c86291a70c6613b411d8994808b1a4c18b80611efa1bec30886770066104c7cc86fd07aa0c74022916f05ee1f7c3f289f70f021cf458f8863148646ec16686c906662c2412c825d00d20f748c38b310dff03ac88246fd862e19dc20987cf08d6115c22a8f990d2601847be86fb09aa14445ab8a49170e2dcc8b7865f05ee0b3420b87e506fa1cf42a986c906662c3c12c825d166e182c5c1835d0dea2d1c16887d90d8b0a0c6d943178df61a4c18b86c48df719dc34d46f989aa00cc009c37f00230504008801320fd1a6e0a084d500661394269837f09a2305c00844d18282135427284d308261f3c22a8457094b25040ea814f05164582008c14120fe1a6c0038011007e1a0a206c2cb0c190e6e8a58f9909a20e6c24080330f5210342ed85d7094a01fc1459094867317e42f8841708de0ce46aa40c1899a45e421380dd0682030236ecead018a1b72250c60d02460262241c4cf1ad2120c7d784a10fa219c237ac4e111b109de08e8277058632ca2aecaa31f562a422a4c55d157d090e32f8548848309041218eac8de70c3c1868b2c85430a846a746f19a9e01845b446239a5e01845ae45ab934e27ea18ac315225232da181c3031aa107ae4ff81eb13110c0e1818b66862b0c542d545fb95460c3c51d40b1a1f202c22d5d0e11675167630990808b1f0a2c14282b28aef03ec0a74567955e300451c45358c260454510805e89ef04648b080a502ad13ce3aa8fb71be5108608c832285fb0ba417e82bf20a90ff607e805e865305845bd42cfa2e62a2a11ec3fd16d1011620385350b760ca2019c033047a1abc279823d00661abc27b8b6506fe348c6a68693008a0b3c6978421012a0014675921d0f961d6c20e8d39015a27ea27bc6af00661ab411e8d4f1a9a011434982cf1a5e10946a08f9909e7104c4fd4425899e196c26a8417000a33ac187813b243a47343e58c79085234e430589fa859f101c06989fa847b00cc3568693047a35442768425054234cc1bf81411a4e13cc1678d4489e7103c7d787d1244e1b7a212cd51080e0ff45b481411f3235142fa84cd19de3f743ea876f1fea45e21fec06113fd088e1118b66847b011411e83fc87f301842af8b5b16c22d7432d83f887fb1a4c019842509e605041bf800507fa13da294d21d01010ff64f889f30b1a163c3ea876f081e0ff227bc03313f913ce20386dd1f3211f617780be88f707d4709442580661a4c27689a70066262420380330d263e6405f81eb861e278a0cac57703d900ce35686af00660654022823d145906560f580330d5e1a4c1bf819520b6101c20983fb20b60f941f9c65b140a286450789b9072e133c3d6858d0faa))) (q (q (ReplayFast.packedGroup 6 0x422c205918701a6029c15340a181fe1364309847f00262d4c32e858d243a133c87a87cb0bd6406c392875b1efe02842ce8b6f031602bc1294099802631b404c84af097e2c2c130814f01fe0a2c149824b1e39026e02d809b0206050c0548141210e03848af908b01ba03fc11e865d22b623d4048423d9546326c6738613058e41e2070c1030152421c04d847700b608240708ce51546326c67191eb07d2184c163858d0f163ddc27985eb047a1552070c4770992004c12f858d243a1f543e88fe50f0213c48f5868b157232b416385311eaa038469a425f82822adc6558613058e1eec510808083a315fc04684670d3902a60a181030136132402d85650cba02a48af840b00c2216459681d1211646a409c84b10b0e164c2c8867120221f2c39280e705de1ed20e8c0dd01fe456c5b040a988ee018442c885b16ba04c490e8b5b0faa3f948f58b5f09ce27941c984ad097a02a40e841e58aee00620a1c1030136016c35d85650286136c8af806110b209a40b5c40b230e034c05382a7029e03ec37f41438d7611dc0308b5d026248745ad87d5010604fe7f291eb16bd040e04d805b0126278c08184db0282421c4b689d30c260b1c3dd907700bd040e4f1865d210e25b44e989f30c260b1c2c681310a621e4c4f8805f01c317ac90440a183e603fc3cd91a9029e115409c869105de0bb204dc05b002633a4050806101362d8a050c01319d2016c06b809b8282421c65886b90c261eec123409986360262049c01301ad016e00986930d461a8480588fb04be024c1d582370342026c63b80a116c605041048a1d2392446469b8d2d1a4234fc2ab805a8143004c11b80f119d2197409d830b01ce1ca439287210f96050c11d8cb11a5a2bec169905d081612441b4409b802633a432e86bb121209a45b18cb102760c1c083809b02a602548c3902d1a5a469c0f28d3e8137004c11b86e50dce3edc3c0823b0c7a34b487f8d208127004c35086a319d223ec47c88fd157a024c5b1816b0282421c35d82090dd632c435c8c771a6e02446968247099e0c14309865d082e17d411d87cb0faa406c214876f021204fc09e917901c21aca048c14109b6422c0ea80fb1c0e027c28583a323e20242049c6a30d42004c55e8ce90d2604ec081809318ee0c2c073872d0dd2054c04a809b23b634da049c6a30d42004c55e847f19d2197447d8693121216c41348cb10d720284696858d099e079469f82790f9608ec2f580930f360ffc229917684f30c1c09d86e320361c947a68d5d0b39024e69b839701fe17ac31783611efe0d04690868b01250796267813b0cba004c20b85f504761f2c8658429072a0b6c69b40a184d216c434989090816461c2f085e301a6028490181e50a5e0b9427d425f80261932123ca211a7d08f61a08360847716342678672846f17ac2fa8ba71a7d07b62f5825f017907ae0918e7e83a70c2c073419b95061b3454a40998c4e066c12387be807306e4442401d851205b2009c0130f9a135400981eb01323cdc6dd801d0dae144400289b900be00e44d5401d802613540f580991b7600740e989fb0b1a004c7c383e51e6e135427a80991126017c4f889e313ea17d41a1823683a722440f684d509f211ac22b8f8707ca36ec79b84f51126074c02f8993140a28641a1814117fa0e5c4828c0883a7135427c846b1e6e13d4351805f0bea17bc3ea87d10ede1e0420791d9131615cc4ea401d93fa004c04c8891003a16644ca401d8026135427c8457013236ec79b84f5003a05040e9808d1136053c1458a2b1122478c4bd89ed139a0b340fa8ef8846f19741cb812e84472a8c55c80c11575037e1a184cb01bd07be2bf868c83a70c7c2fe81d309f107ae04c801d00263e1c0f58413112227cc0f6c1510b3107ae0098f870826004c04c801d142227cc26a84f908d6115c6dd8f37010226342b98647063e0bbc0cec9b1141e275c4e285f50d46065612e834682e7184c3dd4159a1761ebc327414b872e0d741f387730ea60eda018c32d1e49008629b8031004205b204cc0131f760262097c4cf07b20eda075ce3301da3cea06fc35d0f3903061cb83e70cd1026604c80130f9a004c00e80c111221b6c4fd40c189aa22447c38b1907ca120424480c10f9a050444d8a0f0b6a25e44dc805f002228142c683430906048471d40c18f9a28aa04cc09900263cdc00987cd0026224400e84ed01be16d406085a48133004c79b80eb0026139426a8b190282134c22a8457094a2c6422b864705de224402f80df0b6a27dc04c897c81d703ac009812f0f9a16d2097c01309aa2c64288845708d612243238bfd0f9a28bc17789fd00221b6412c812e81d7004c44840df93f627fc2da80df03d63cdc05f40df9632050422b848108fa0562060c05f02c20f844c94099859a0fba019ca07140a27dc5044027833a154200ecf69002700cc00e80270132004c5cb8dfd0d2613b413c8abf0dba0bbc3568693245607b204cc6ad0d5e026205dc877214e32ca05acd431a4a34ec2278d308133009c00e869309da1a6c2d5402981be2d72013c013003a13543498027077a3e441c6882b08ae122c0ea8548804f007400986930d5e1ab4203869b20b62afc51d8ac307360652009c6ad004e004c7be80c1003a1a4c27686af08263e6404c8623054200a40b884251a81026626880128053) (ReplayFast.packedGroup 6 0x25240538d7904d203c43498d0f1a8e43dc8d4849f234e1e1c6c780c10d29020e0788949129619d448482d30a02018e314812d1dd6017403380c310f23d940dd814e80b7067c116402f868215842f583611a8100a620b84cd0ea1009602d802f010611dc014810d0c8e03dc0788141136a421c177802507563e248e3908b00c6040c0408173193e31945e08cf30aea04920b9c131243a35640a1d1ef0fa9040e23b85f50206050c2f781ff0faa47bc6784143993a2efc1308346820717d423b84c9067a1f543e88fe50f0213c48ec8103026247ac65d410399720fac661406380c617d42aa81431a3d018e264801300c63f743de406388ee1f543e88fe50f0213c471a868b20ce32aa012c029005e043432382ef210e26d407b808308ee016c012805f0bea018c4e881951381018e2fa847709920cf43ea87d10fae3f943c0873d09e247643f889bf0fde04944cd918d00c6473c0ce4025804a040a07ed08b010102f68a0826d037900964f180f1028226d484380bd0faa1dbc8bc8477099217d421380251fca13c43e887810f961c94086864705de0504078908b02a2047400980fd092a07d417380e30da61bb40b440fd81e212447d482bb02fa184c4e940bd8bea13247ee866d0b1a422c6714029810611dc264802f00b603c40148c01017a0eac07e80e102d619740b987ad0ce219bc2c385eb174e020426d902a82e70eac26080f10fa21f5c3c0873d02e62e9c2f5828d23b218e484c8aff0aae2cf20b9cb4116120bc41fa416b90ae21540328b5081c330042608477099217d407084f107ca05ac3e8878123b218e457f85530aae1e1459e416ba00e17bc3368b4f0b0e12c484540fd805e02f41d58029180203c4041805b15f6189c33a811105a641748b08453092204b402e8067013203f45a8886516da38a40a1c131010103f6033805d180211dc26485f501fa1f543b784270afa38a41d9847709921f547f284f107ca1f5c39e806700ba300443c8e29074a050c09891eb16d5050e5978b0705e6049207ed0070bde215c7148b4e817b00a46008083005e016c00980bd130e271c32e82c10c261eec3c980dd8732467205ec0291802020c017805b00262bec313811105a6417404c9161092210ec8ce89871306262c20a82f302621f5c4c6873d024a018c4bf4029810611dc264802f00b603f41d58061160603743ea87d11fca1dbc3c084f107ca00a459d90670bd62e9c05e402990b603c457d82d320ba12440968007005103f6041802f00b603f403ac075020703c402f87f50fee13642438ba701ee0a34087812d0f523d1a03ac9890bea105c0788477099213744f189d30fea1fdc32e8fdd0276184c08387930d561f543bb86c305760b147f2876f025a2674278842700ea018c1b883a91a3503f6041802f00b6417404c898901fa17d402f40fd8992270c4f1830b1fba04ec17540e18f1a1e043c58fb70bea401c8ec8b3881bb2d2c90e8fdd03da2d72041c02f00b6004c041810d0c8e03c44da908705de037407b80e107563e240fb83831ada028465085331a11038600980e113d103de26c852681c3017c32e801308e217d426687010fa21e048ec89da81bb0434078801311f623fc11b8cb101720eac7c48a1d01ee2f3c6908d2d1a7e0b148ee40b9802627e2041c02f00b6004c07880dd010630045a98b3305e602e41d58b0b024a1ccc39a87251f6e039c90e813921162de205cc01301710376009802f00b6020c600886910ce2d4c06e83ab16160b2c130809916860bc43098333022a1cd45c28fb7216648745bc40dd8026016c05cc083013730044c8409981e217ca041c01316c6004c03089f8805f016c04d802f0282020c26484770132421c05c851d02ce29f4547825d05f20d1c19985eb0bea1cec5558fe501fe3dfc278908b154a0fb455340b9805e016c04d80830132421c0a0816701720384510814101ba2a1441c883705e6097419987351f6e024429440dd8cba17d48ad87bb01ba184c8458a7b152a0bcc91440e182ce19740a082c1065a29ec0fa80e114422a62070c477099217d48ad870101ba1f543e9908b1fca1dbc3838a9509e215c42c683af042d02e60b39087028225a416085348133020c01781410136016c35d831f0172005c8438099015f059c4b5409982ce1f9c4b482c10c261eec1fe4083805e050404d805b0026020c8438099155a319c650847f04ba14f41a385f51442342204cc013210e10c40a080991442028600980a105e6097419987351f6e487419e89430102251404840a18026323c0b98c5e8133004c8438431028214d44ed4083805e004c35d89e9005e0c7c04d8013210e10c40a080b9002e1aec40189db01fa184c08a805e805f026c02d80930132020c0508c010cba059c51a82f304ba02a40178a3f026248748e68a3d0fae04e439e8125066628c428d8e2b15d500be179881321160f7409c8a3101ce00bc09240a981ba03fc8ad8a428107026404d809300b60284600857d08ee059c40980a7147e04c490e8a3d0faa020c7f291eb1481029e13484db02d502860b385668133026c02d8013013230045a98a451666197416682f304ba07d419987330e6a1c947db82ed243a0cf409c8b79170a03fc84540998126026c02d8013180221a44338b53148a0b342d8826901322d0c1788613022a2e1407f80a116f2)) (q (ReplayFast.packedGroup 6 0xe5c0fa86610b36162c2bd4073804a004c578802f017a0b3405a8c9304ba34441798161171a421c66d81050c26383c0fa8953129e1a4c10481d1012236246bd810304d6020c0398eeb07ce3644146828b1efe127a081ccdb192606045f84073802609ac775844d00e502d605e802f004a02d435d80d18d4e0184062c167149102d605e802f004a1aec05a40bd805e009406280d123be02f426e84770d4e467c08690a31fa6421c07b809505de27b44e689df00be07d41608613068e105c19985f70e661cdc39d870920361c943c08fe5045a08c408482e70c7e37040c6829d0e8a0dc41e4833681a303144da80bd004a467c01740c5804a25ec05e8167005d02f60128013144d02d60098af100b305845c6402f804a004c6a48907121601640a0802f016a03c408690a3232228748e49119238e02545e98d311a4a350c81d8d3a816b00946768059005e1aec63d81f5210e32d418286130026352423b890b120e13a456082c7020a02f410480911a7634c41f4839723d61e2480d875b0b3a062c0c68bd304d6034406280b5043d03461358141011e071c2c080d106ee34942268d42818b089477784111a4902f60128059005e421c65a8ac1020a33b435d8c7b03ea184c70781411216241c0098693041207440488d3b034234c413586031a4a11345108d42816b0b1c04a821d044203442ce8d250e461afc8b640838d7607441358eeb018a0a2410d405b809e025484580b480b30094676890b120e2d9c017855f0d260164078919117a6016c63d81f50616020c0ca8cb4810703c448589070cea2bec169905d0c521244096804f00ba019c43c8f651c5246a40a787870376025405a405b9216241c04c8269014e32d469890f70c26041c69291a71a8611340b98d3a80b3004c6d6402f93fa00960098025010600bc0a0805901e2043485180f7012a016c6878d0b0d4a27ac7c4908b238e33dc6808d0707da163420e834309e61d7202dc08300b23f4c17790a3012a26d4086808d01e2421c0a0802f004a004c05e8e0f07563e2484591c7034e040c09583810b06067c0fa81b1057a063402d8332836332fc0988cc8833f32240988c80825733642808c9117de357c6bc8d87031a06f42c683e71d96174c2ed8ee682071a947e08649093e145c34a8cd90a0206340de83e7018f031c76340bd810601644da810d011a428c0789087028200bc01280130206051c4ee89cb03ea02f48c68a050262422c5074103936a0dac086808d214603c484386a51f823364280810303620b744cf832f1dd63a040ed81e703c23b0477d8e970322148c87e4059805e009400980591a1e059c55740598106421c0178025002604ac35d819f035213240b38841107e08240488ae115b2163490e83e9072e1f547f287590f4a0edc2358059068241b20d4c34b0026252c4a48cd915de324415f825d06661cd47db921d012235e20cfc02f0106421c01286bb0696383c009869320161a947e081d10412252466c8aef0a02097434a8091057e35e42c6819f04d6031477583e700e70a2c24f80732211067e66c8bef03030b940d3819e825700bc012812a828f004c512412b802628940b38978805f020c01280131a8e24044818ceb030204ac08691c9143a428c8e38d231a5e025469c858d005e04c2095c083004a060435d89031202004c6a38abf08f204ac0a387d51fca08240488d3923d634ba0a3cceb1206240490e80911a5d04ae00980251a8e2afc0419087196633ac0c086bb18f20c140fa8e0f1206240434981d10412024469c867f07d216340d0826b018a04ac316802f802619fc1cb8d4707d233ac32e84c91a4610743ae87551f6e0edc0178672825709ac0a089031202025411080d11a46051c06f84ad20ee3502062c26b1dda3bbc77885bd1de604ac7398155018a07540a69108825702541158bfd028e39c425d812a8343068417281a704ee067e0c68ec0830300944fd40bd817a160a081c0bd0341020e01280130106132408186a51e9e059424b8b550756160c1308181166a0d4c0fa819d168a063415e83330e661cd439d870920363edc7f2822f045a110c90e84f1079602545bd87a317010676078886d10d62bec1698491025a2dc402e8067026238a45bd4181820600940418f4f0026125c1d5858304c205945aa886d10d61a9404c8181168a0af419987351f6e48740538b7a8207020c264802500262d94675813b0cba040c24b8f5301e2067463c830b239a039c69787250816422c3e590e7096106764818901014e09a469790f70262348a081c02519d62d9409d8083099213740098693092e13bc7a980f1075606840818c7903ea0c2c073825b0e4a1cbc3e5819d1a5e102c84591a9028a12c40fd8f031dde16fc289419d99d6197411d85eb174e46a46a08787082e129c69c41039206240405382690cfe43dc69191a70206350469c8669072a0b6a081cd23234e03046a04083804a004c6a38d0f129625245c5865d05ea04ec04184971ea60eac5f782610206336415e83330e661cd43928fb7038a487464880a71af1040e0788949129602641698c91025a473402e80671c5235e2041c013004a351c6878b8b05ea25244a5869306620cbc24b8f53075606840418cd9020614046488195864205f60c681ef00aa3b0c28381a88207004c08141738f0e12ec16d41039296) (ReplayFast.packedGroup 6 0x2d720cac57d0d52102c2f1866b00160fc20bec1631605037e002804d0c3603e4354815d10c2064406f8bd3196a33b46928c7b00a206340fa89fd1c1e08240d38d3b037a38341f580c91d8d037e02680f910c2186c354815d08f2001421b84c901be339c5de88d111a6338402889e304120244672819519c5037e264804d01f2218430d86a902ba11e421b84dd0036037c0be8caf195201444e988c3118213240028209012232b4655819587d606820bec01b01f21374026843708f21aa430d815d10c2064426480df02fa001400981950a9a01fc13686890363096c23d419585860014009857d1c1e08240d381950362346c637858d0d1606340fa81bd03773b242ea8ec68363132423c8051036206340fa81bd1c1a03242778ec6836331d424a8c7318e206861ae83970686067e2c69071076d06560a080910816422c47488a911e20a2c0c6823281bf19745e68bb5178e041406f899c83231aa42bf81de81bf105c5d6887d10f621fc4408005002608240488e3517962f241ae8397068616347d8812f0296037c29085f10c32166c0ad417d809a03e4430861b0d520574002817d17a632d46768c7b13fa07447078181834e06520bec00502fa2ed446088c3193632a462e80510262096c655809100fe09b4713417d800a05f45de8ce118c601440c6825b13c6383c10481a719ca384476b83eb01923ba20bec17d032205f416180051c1e06040d381d1032a31c40988c6e832b06340fa8eca832300142a689c300fe09b412d8e26830305042be8e0f0122422c474828b221e40920bec005110221f45e38131179202444ce415d8ada0212095c6a90c36182424284fd1f2e057c145827f174210e419d8355001614b2092c13b03a5040e0818aa282130b4431386a907723f3c03c90af04fa1804303801502110456009849682130d7c01390aa8207058c5a540f9800a009430d82df005e180430382930ade1aa47e7809980f2018e1af8043a352370a017c6a90771006e27480130c5600bc021801b013200f403180f90206189c16981110c4214440fb84c318320b2c17983330e6a3edc19e8c490832121c2718ba6820703e4031862b005e026401e801b0086004c1c186210a2230440fb84c30a7a184c199818d1832045439987371892406c3c08ba7088610d207cc0630c5600bc00d8013075626da031c62b005e026400d801301f229cc0b0908700c503e604c8013003610c4315802f14e614446088613183204540b08c491ffe018a00dc0430c5600bc002803d0a223004264801b01f22c5c5898981017a0bcc1d58fdd09861f5c39e812481f300f4843810d01ee02d44d489ab214a017a05ac10d01ee3f4c17790a3028203c4264803d08ee004c1d58083211602b426182a909e21e2c3ca8fb70e7a04945fd833d1809006e0b38c010c5628cc53390870036299430981150c89020e7c4828b056100d6086848701f21af426b8034808718ac017808300861442041c62b005e02d418f8013010602ac7e980c79f6a29ca05ac099063e18ac0178167010602ac7e98964813318ac017800481070c7c6fc815d097e119c6ff4043804a010c0268073099211dc04180b5162e02f47ee87d10f02476404c8b14817b17ac2fa8ba7163d02d6012804d02ca01ca041c025009a01cc600845080e73004031c013164101360128004808700f4012c013004a00bc6a68d9b12b2256c68a8043009a1aec7079087192e337c0fa807300c60eac0868a1d17ea069c8e3808d1afe06340de8d8d07d23b2c2ed8ec680c7004c0318d9a80e700bc0128d150086013435d8c9703ea421c66f8e0f12b625640098d9b0d2608240e880911b1a35fc1f480730756428c5fa81a7031a031c0de40739a9a018e0b38af4809b00bc01280131b3635340b28b90808700bc0128a2a805f009401780bd00e6020c03184770d4e03c41d580610086043402690a31fa605047c491c717760254177908b02060ccc05a8737194a2f142a18cf88207098412e8bb2816b2eec353847706661ccc39b873b0e121d6c3c08fe5016a040c0fa822d031a126c8f58be882072ecc4d68c82816b3304669841d1995010e5ab8b0f166e0bcc0fa82cb024a1ccc39b87250f020b9c1378043168e151c4d685530f0a2dca021cb0f0c4e044416982b50f2204b47c68043226e2dcc0fe85571df5018e0418073017a00bc0128013129e254c64983ab04ba34445f882f303ea018c086804d214628748e491c719b602546bd8d611b12063411687130839018e1d58bf10596324c68882f312a6253c5c680610d26018c190817d19b5018e078867505a6018a041c073017a00bc012864101061a9c03083ab16ae02645dd8b0f168e098417883330e6e1e0413489ad21ee2dca041c6410026253c4a98b8d00c202643498cdb04d2029c30981071af643dc6b091a71b2211340b98d8880e700bc01280b500e6020c12e81671515020e012802f00e6020c068c1671561020e012802f017a02d403980d1210e1a9c23b8167108621145458a9f05e60b04199873b1fca024410491ed15b501ce05a80bd005e00940098af1129e254c4a68951192611fc166825d1a220bcc0b08b8d210e336c309810500e60ccc1a387330e6a1cdc80d87810b3a0a8c2a3818d032209cc2908bf1012208241358d7b1b12020c28287a10f66156c22685fe8107)))) (q (q (q (ReplayFast.packedGroup 6 0x2de203cc397004f3a2c1b3401b82c22c2a006c6a90c360b7c60e802f0ade009c7e78291001a15f400a82672129002e01284370d52186c021804d0036004c43080e501da064404c815d00162a1c53981f512ee004c52d8a8715360634539883b107a383c04881a7085e2b5c762858d0a6e3b22005c0ed01ca1aa430d815d002621840fb8079032210dc062845b001609b403f807d03ea16b4709407d80262722005c0ed01ca1aa430d815d10c206440098e0f034e04bc00588cb1166245c442807d031a07d40288e0c825f03b44308e0f034e1aa4104857d0c3605740c884370cba004c048819f03ea04bc0a581591d823be4234818d0761052e009843710c203b4354861b02ba08242be8091033e07d470781a703220a2c13f828d0a5a115c8d48bfd1b8602542cb82310e161c44386901f0d7e1c8407384a3029632f46ad8105031a1264152414b80a2052c66a8ccf0a1a331a0a5c18d037a030c706412f823e004c441888717d62f945db8bd717ba105c239850d09be0d741cb810506860f9c2c68fb10b36167c0a5812f0c2a17e40ad419f823e2ebc6478c7f191a321c0c0c47300a2057e1a183e706ba0e5c0cf4109975e323c63f8c8d190e014422740c5802607dc44c889d007a31246088c33098611cc15f8051136e0ccc10480910e6e310c61e9051180d026604c8024812712b40f2407985e20bcc62f405585be181c2b540258086006c0098025189d010e02681650085009e354861b05be15bc0138fcf00f1010e02680930086015443788710f2e031202ac05502ca215c42a879701d3059c51c40278f2e1aa430d82df021200bc2b7802680ab0594354861b00aa03c416b91a906d901560b3815f00aa060413086a50d52186c00988151026035c0f080e9032228d40fa8ef51e0e170c1908f0d05aa09ec77f829103963a72074c813102a057c3548c2b014e03a451f81311479078617782f3219e28d20c0ca31109621343cb40558d52186c16f8c1d021200bc2b788151026009e1b68607215e0154343802682bf213c51988510f2d04ce08882e1076a0a1c09940d192fe4264582404381260134827815f01a20134049815f0a2203b443081910d52413c0c081e115162a7c0fa825d065e13bc4bd8e0f03ce297c0d3818d037a3b1c76085cb0516010a0f3c2df04d63baa0f0c1670099074e0a08fd103c906060b38a8b153e07d412e8ef512f6383c135818114bd057e430904f086e1a940b381d31052299c4138aab12d602442368209154e2aa42c691eb07d21e2c7db84f30bde0bec2f5815e83a7059c35280ed10c20644354904f0c36074c0ea809902ba077c0fa8ef504da383c2be81a71d9607840c68823152602440988a9483c3295440b81310122295a0efc359103e259c540809102622a0a04cc6a9209e186c16f802f0ade3f3c3008607052602620eac6a5209e10dc12e826106b2207c4b38a4f01220b7c0c38a8302622a020e9d04f01da21840b381d30d4a132421b881b14e2298c40e8a6512ca11b4104809114de29b48f5878b0f2a3edc39e8fdd0bd600bc1fb84c281db1aa416a902901da0a1c01741d385e20bcc53d41098ade0422072c2e10c361aa407282930ca1024e026801b004a00f4049851109921cc44dc81d1a1460254086889f1142471c50e8083188a30fc2818c3481270134012801b053d013604981d105ae01320e8c093000a009430d904f0d520db40dfc0f1235106c6005800d0f2d03e624982e10ca60a4407c81b908ba481a0d0c46d226105f6249828f070a04b207cc2e10926194c14982911b4e44ec0dc40938036004c04980f91a8e23ec47f86a904f61804303829302f903e6049862701f21374002802505aa10dc354827d1f9e03b400a812b0bd6180430381a1158220ac5298aa3157628ec53f8ab5099219743cc873f06be105c236813b024a07d412d830b22a61544394872b0e5a1c94257818b1f5e1c3c3bb87cb084e0c44116822f079a19cc1a08ab712da2ae42c381be8343024c002802501f21aa4076827d002a04ac149827d002a04ac30386010d52058c42c817d86be46a48a9412b8d520b54313827b1d9e4582076c2b90c3a09341c7409381f2004c026861b012632c46a480ed16c610dc0028ce9060e27e4354815d06da12ec095832118ee18dc0c881a1080104ae69086a91a7e133420b813b0cba16c40b98269032a34dc69680c10bd903a62b1849d051a03a2076c013012633a40098093157a03e45e7804d0c361aa4095815d10c2348463b805101da01fc002819104da06c2076c013179e348402888610c6e31dc47f88fb1c1e02440028191034e18c40fa8e0d01bf03b47624093809a186c07c8013086e00140498ac101be28ec354815d06da12ec0e8817d01ad07463548a91154628ec1838a53000a0c8453f8191080206ee0c681a183ea152c761417d956a1aa455185b102e609a40ca8ab7044604c206fc04d012603e4560861b0d5205744308ab5032225b40028aa314fe07d4529825b15220634415882d1c1e082404881a715722adc75f83eb0b1a06ea049c04d0c3603e421b80df0d520db433184bf097612bc0ae817d012615f40e88321080216a42d781a10816403c1f9826483a31aa42d8817304d206540d0c1a102c62d6a0d0c47900a206841f6816316c22d7c2ac835d06f624143a441a182c6) (ReplayFast.packedGroup 6 0x1ac400e8c0e812702440ba816c80df052c7d5867d14f6165c156812f12d1000634b8013000201bc0b18093027f11e40b380d710b2216c0538b5d026248745ad87d506ca04fa049c06f0002002c193809281cf0bdc379400989b6023c2c081fb03fa002428483c3078a3dec201879b06ad024e264869702c611e4009816701ae1bcc5968093185248742c38b5d0816403c258808f0147422c147816c812707d442d88590026035c33a86970cba13243e587d50e4a3f247f280e705ce0ab485b867d14d213c409c826f16be183c2cb849707ca0b541598ba902360f6c1d2809280df000403780978d2e132400980d7012e09a40518c29243a02a4053817502f2086a051c09701461a5c3e587d51f923f9438a8441028a059440980a7015204c48f58a3d06ca29020a2c69701463f2438a844508821974264882b1476029c09d90cb015216141ca82db157102a651f8165156d028e17b85fa80df000434b865d0016004c19380d702420c340fa806f0d62152424b8f0702ca27dc05481fb14860514715406f85aa1a5c04b812102a2115c232811b014601bc3e5843f0bd63b3c25985d9069901be186865d0e4a3f2409282ad0cfa01bc52040a383ea0c3416a817b0cea1a5c26480891e0e394c05187cb087e30a42f582130966176410840a3861a19743928fc9024a039c156867d148204e42cb83ff0146024c1ed4151824207d418682d50c3e1a5c32e84c905660adc137828303160b9c395901f0e4a1c3c3ee87cb055a19f4614921d0b2e05440b4816514821d0451f416995721d0455b4151812a02240ee822c824329fc0b28a34812f1df44164001a2e6025c0a8811902821a5c005801317fa191c04682ef02ce270c0fa800102d21ac44fd8a69017e1f7407f8fb71d0a10fc90e81210bd627cc70e8f7f03223e120b4c7f50fee046432382ef17fa02540a086750d2e197421b861f05aa017c0b489f5014a03ec84589f30262287c4f841698d2e13242d082ad07a61f741f58fb7181e27c20a8c479023219d434b800b00261d2c8e3808d0a82059c0af86b1028607d404c85150a3223c42db81ae813311e48e38167028607d40468bfd1fa2383c04881d30032053472b81511d0a0a240908e9d1c3a083c04c4143828622a4048415f8e9604640468bfd1fa2471c70786750c3e0b548b0809103a600640a6815188f2059c0a181f5048a030c01584fb024639fc73e820f1c81050e6388c73027b050c90e4097a2e6057c09e811917fa191c046809505de002c00986b10d2e13244b6897912ce0974308916f03ea1b6477a8f9d0fba1f8407f84d904da17ac80f870f08660b44173822d08aa025a09ec11902a219d414b86970cba13242a08647238e2ff4177809502e607d40ca87dd0fc2407c7db870f01ce0b9c21f8c29027a2f9c2f385250b121c6438d86ef02de09740b4416f846208b42d0883302dd065653482ad15c105ce32382ef1c1e29fc40f8a8913ee479c0e9415f82be0b5408c861f22c219d40b9419181f6422a0b9c64705de2ff404a808d0d2e19744b6896703aa07d4000817312e606062d08999055905ce3f48bfd0282029407d908b12e204c450f896e82bf0b5408c861f22c210dc27586750a82383c32391c70122074c17784ab02ba061c24784e30ed1057634b865d0992077c0ae82ad01661f8c0d28ac482bb2b4c0988ac682b710444d7414b86120c3453d412f839a2a5a095c5b304aa0b6a076c01319d103960098aac81bf041c20b813b08de0d743a287790dce0f347a640b7821a41742938323016d02660618ef480c7059c0b28a4880b32ff42108eac80ab25ec0b389fc809b0f94823404382223f4c1778015005f017c4fb89ea804b18cc4dc40159fa2150443c400b804a002c07680148017004c021800b004a253c4a9879715e2016402640158026010c0058cdb004a253c4a9879715e21aa421b8d911a22144430d88610322324c0fa801517e205740c68d6100a2289c7078091034e35ec706834301bd00560058013008601342888d11192607d412e80250322253c4a9879715e20afc0f38a2680170094021804d0026002c46e88df0f2e2ab400a8013086e342446f88dd0f2e2ab423986a9001a186c430802f1786057467a805113d2133400988df11ba08240488d0502be33fa017c01311be237435482df005e15bc02a87990c020a4c143845706be1f6c6e182ab0aa212bc0d181d313d1006e009801582c22d4a006c0131831002e0128043009a004c35484370016006c0318099002a064400682d702561a14522883b15ce2a1c2f586010c0e2b2c26690e3024a0d7c3948dc31f5e12bc25d8311084e2b5c1a0915d12ed003600686a90c36004c0bf83210802152c07282e10ca2382414885c50b72078a072ca5b15361d9c543409980360034354861b0132039424982e101e206c47e78fe281cb004c89540998d52186c86782ef185612ec13e85b10026006c031800d086e19740df817304d229145738a5b02ba2a6c56f81950276105c266826115960af456b842901823fea031c27114e5006e00684370d52004c00d80150322026409586010c0e0a4c0b0886700c5031608e80130d9d0266009832b02fe0c840b0840116862c2c0dd8b328037004c19580d900261aa430d815d185612ec2d8817304d2065408f801b02c22e145b78b7f0302)) (q (ReplayFast.packedGroup 6 0x174088907d22c2426482e83ab033a01dc04b82f722de0b2c8c0409790b638a41fc406f82220052013c56f0fb10026000904f0016009c0048049932e05944ff4009804e00040788fd9021e002c827849315f60c94170812d20fa10dc00983ab00ce01c429c8093001209a406180c9227605fc0e1836900921a9413a864b0cca32dc0c68ee28093059404b8d268013002c00080f1209e3f64087802705c204b403380710126124c83e84370a720eac230817d15f60c948d580130012196417f8287009201bc1d386a504ea243418a8cb7078e38a41c5866505323b8a037c06f01450026005800101e2413c7ec810f004e0b84096806700e2024c1d58009014705945ea40098d26002c00080f1209e3f64087802705c204b4033807101260eac230907d02fa124c57d832502160024095801700ae06e40b281771a4e38a404bc1311a65002689d817f0011024e5b4887310ea2dd43528e2902622df2013c00105c203c483e817d0016413c2498afb064a009c049898502ca274a049c69701e20b8483e849309920c247d587dd203e3edc21f8c290bd6161c32c8653052a09bc17385d903e6078a013c69700020b84078907d02fa002c827849315f60c940968437075601c429c8027061e04ec0b2809304d2030c06481c306d2025c7a080a91e8639b41d78bc8812f174c2ec816d0ca607cc2f583ad202a10fa049c3ab0d2e03c47ec846105c241f40be91ab09262bec26480930cb20bfc79a85eb00de01248308bb505323b92049c0f105c201c421b81a1025a019c1d586971fb2043c230907d02fa042c2498afb209e024c095801700ae025c32981b90c02181c43e829b220a095a049c093176a08e45d64027800203c4170807107561a5c7ec810f08ca41f40be800b209e124c57d8325025a10dc03b8099004e09a406180e7014602a679a80ef036a3aea051c2690d2e132400585d30bb2172432983450bd610fc0c187d50d8e3f947e184f1167a0fac59f402781e2413c1708fd9021e1a5c1d5807720fa05f42498afb014606cc01340a3a09e10dc07882e100e202647ec810f0d2e0eac03b812d00ce118483e817d0216124c57d80930256005c02b809703710266236847516d9015e2e083bb00ae441204bc0670d2e124c26481772292441432980cf0bd60f9486b843e8127039c89d800880ef04b403380d1109621340988e29160d0026170817d01f200242eb8089019d01be1719147039101361f28fb70c0a1782013ce09208a0a4c83e4021804247c40ec8ebd042a397a010c22704060812004c1e30b9a06e2000c00b000200240138020803b099c168800b0c3e15bc00e402782ce058c5b44021801200040058ac302ca292a00ec7d9039e1b12004c0010016004c00484c9003a11e40b3890d121e27fc0558269014e033c69983e508220ffc2c680cb1a4e34f40278131072e000c21b8665004d00764238ac3079e21244be80ab04d2029c0678add082204c456840098002002c00980090646007400186a50c9610dc65b81f5060a13bc0a48f0313fe104420580210cca3c0200ec00b00120c8c0008ead003a11e40b3890d121e27fc04880ad1a6604f469e401d80160024191814900022a844238ac310922a3417c825d03ea1b344be8eed0122174c56e858d1e09002633a8141023200040058013011a055c04a800902ce31f4486890f13fe07d47078091015a074c6998d3d029a13646a2801d0d26000c16a8685048a349c027844e803b19d408c800b0026057c3588098801304640a081570cea00040058013108e2b0c1e7884912fa383c04880ad03a62b7457284d9243a0fa47b58aec8003002c000801d064a002434b8013012e058c09f40098d821a5c264804d02c6059c5968b3b1f5608e43ee81391f6e10fc614921d0bd6161c5ae80090145013600980d70d821a5c2648121009a1f2c21f8c29243a17ac2c380a909b60024807816d097a117a026c7251f9204947d58a36803b01bc23c801d0282000434b865d0992059c049843f185248742f58587009a1fd43fb89d313e6185c1848fab0cf6064482387e313ea02c41f28fe5223a27c41a480bf00be27ec20b856d0dea04bc1ad8bfd1416045c0e78076809b02ac8768269230e0bbc6558617009a033a049c7cb0faa3f247f28fab09e2274c1f280ab04d2033a037c01d0282000434b865d0992002c037843f185248742f58587012625b417b81ad12d21f9c4b882e90cf606443f1897301623f9488e896f08060d2402f89f712f215b40978bfd0d0611940e78bf7141504be11f824f0bbd024e4a080ab21da09a422b918705de1e6c54a80810c2e033c236804c80df1a5c26487cb0faa3f247f28fab0aba0bdc38a8969088202ac134842d09e10076000801d00160c8c34b801302ce191c0a4806f1386274c7d586cd0fba1f7c3588fb70e4210fc09485eb039e2672037c00b06463ab40a4864702ce11e434b865d0992004c2a080ad02860c340fa8f070d6201bc3ee87df0fc63edc3908fe5087e30a490e84f10bd6161c0e780931c6a04a4655406f861a3eac1568cac803b000400583230d2e19740098647029201bc3ee8fb7087e17ac00e896d0646259c4b486cd04ba1ac410881cf04d9007626486970cba000403787dd1f6e30a42c3921d00160c8c32384671d5a05240a580130a8202b4049819b02ba) (ReplayFast.packedGroup 6 0x196c009883d107629cc55e8aad148a2b9c34c813b082e1334053922515ae2b7c21587ac801f00bc21b80010016004c1318033001e008e00d8ce8801f000421b802f0016004c131803305aa0c9c0bd861f0ed219d4007856f04d60ee40e786931b6609bc141893100d20104011915f09b6102c3644023804600d2020c01303f1008e00981f505ce1c943e5921d1a5a05845bc400f806a010c0fa82d50c3e1da40098023009201040fe81fb0a1e003c34781ab019a176c114404183ea3bdc09181270402385c020858e809302240618ef7024e385a011c023007d010e0628004807f07d4776825d04b62f3a01ed15f0816461c069803f221e001a01ac01318ee058459940338cb613840098a73157a2ab45228ae7150e049434c813b082e133439687250eee47343e5839515ae2e64446402f8cea10dc16a861f0002002c00984eb02320504707864717fa45847e891c7073a0bbc00b809103a60064255814d005600bc1438291056a012c89b81ab049a123c321867921760efc2ee402f812a196c3b48033021200d46748cf51a0a00bc67f4035812a04240e3865b00861a4c01e86570cca09d4327815903ea163401a85cf1e1100ae2b7826b220200aa021c1c7012a042402181f50092013601a80c3048901265eb8bdd04862f92021cc43187a12d4619403583ea096c12840338cb62af456f8a8715ae2b2c017c69909690096187865b099a0022011c0890d6a07ea004c1070c2e105c27080df06dd000600580010012008c5ac8165001600046778023804a008c004800102ca03c432d86970992261c8c8816b160200bc2068b54805f261c0b5846d10ae215407882e122b2412484f80711672043c0338b4d036e38a41f68b4e804b008c32d869700120004264800b11a2234c4f180f10aca3f647ba82e10972427c087831519364264033861719c206847148033208d008e00080090046059407440238012000408140098012000400589ef0012002c00088e511ce008c55980831f7e00d467d8d171a1a1a842fa81ff143a340a011c1670012002c0008cee801300240008023004a04348278fd301ee0bbc01740258046002400080ae80470024000800b004a0434011904f028203c47fc80db05a641f4096916100850096004865b0d2e00042648fff02ce2aac236802522e602ac1348a8f019e0f940db40259052209c0058059012229f40568aa7060202cc55440098002278c012800119d611dc32d869709920022012c437004900ce1f68ce2804b196c34b80010992339c23689e30013002c00489411936185c01282ef0646055482382690859009630b88d311a205048358df921da06440568c6319c60c4c672400991a6234408c874b238e191c631809119ca0bbc0598ce28003002c0008025009200cc0048198804704340114009804a000400589bd0066002c00980490006002400084c92146074405580b480930094000800b009235bc0194025809a0094264803302ca0024000805d16462c5405e8fc280bb059417b82d3174a2c8c4fb8b1e809b009401981650002260400482e1004a132401981650002197402680f1086e427c428884f163e2c54038806700ba11b458d8e29036e0fb458e404da2b20022012c03305ee0024000810d00920134012407587ca154c813402581ee0092026c00900163fe4004804900661a5c00084c90e9602d40e84049a09e0022019c0010009008e05b80f50a4d00260008005001205942284009800200140058a13000200cc000800502ce008c000800505ee1974264800b0012299453a89411f8627dc22b85eb0f3629c2011c001004600ce0098fb512c9008e000800502ce008a015c1851261008e21b8001000a0bdc01e865d0992002c538846d0012250453281011f563f0c0db87df0fca17ac1f287210e7a073c26182bd0f060ccc531825906e5002640e881b007a04648b991c714c6024453780b314d90006005801300121ac40018001004600ac019804900660c9407883ab0de22d240b28b9300ee03841468ba7171100ce086894101ee27fc516805f13c20b0486f87ba805703c41698afb025a1244015804901e20174033809300c205946a7402b85a60444078907d22c22bec248812d0cea0504037908b01e604c450440238026002400084c9004600ac019804d05ee05944c289931f8627dc06e404d8016004c00180751ea500ce01580230016004c00486b10006000432e84c921463f4c08682ef064603dc11f824f0066017c23689f713ba3eac0db804d0fb900ce26480bb0fba1f8c7db8fe51852161c2f083e509e2370423b8d408057008c00580130012000c000905d006600ac17b816500be27dc4c9402b93120c3c0154033800203c457d849120ba008c00580130012000c7e9814105de422c015805f13ee00cc0988a0e805702fc4fd4021807e09b403d802b0041008e005801300121ac40018001012e3fe41928023061e04ec0b28061017632cc48189010fba08e47db8c79243a029c6974023875603c408e84c901460bdc744807705760a2413f828d1d763cb47a4802301aa038c36886d50dc21bdc5f38bdf23023eaa03bc12d1e6a01742608077057a2d12051c3ab10b621640328188812f03c416981110cea41f4096909922c20174033806f012e05940308d23120604c47148d2e812f03c4169812d00ce))) (q (q (ReplayFast.packedGroup 6 0x4c6a380ed048e184432d80130dbe18343e586b91f9200b485b8c76801311bc00440078cb60004009800f05c2001c006801b01e210dc0768ca111be1a6417487dd1f6e1eb467f89e9002f42642058368800f002c00f801b064a10dc00780f100260004024800705c2412483e8465002e1a4c34c83351f9e32c45b18d2108de009469b834f13f1005e07882e120fa124c84f8385086e00a400b865b00264674266802f0276276c7d58fc30fba17ac80f9184805f004c4c8401781e20b8483e8493213e0e14824810f021610dc13483ab213204ac0338539002e00bc0188f34805f4264134907d0926004c02b80390ca638a488285eb023e171c7e183791822335465e8f3f198d00a632d84e10026001447c8cb116c634fc7d5813b099a1f7480f8fb700520eb490e86711f36303c2bc80870672348200dd159001d001e00780010016004c003801f00920c9c00d84370172017c266802f1f8617ac21b80f109260b84824909f20fa073c329826d031e0e1c743402f8026276a00fd04f001d001e007849305c200040058013209e0c9c00d8007075600143108c11026a130c0d38404800f003c00580130002413c193801b0092124c17080f1086e0eac84c8fd920fa46ac84f813502021184232920700ce14e400f8617005e00cc205800680670c9c02480330d32199431b8ee280673eac3ee901f1f6e4874643812516f100be19f801710d20ffc09b401f9962014c4668c5f16861a64714813b239a331a00dc1110c3e163c099400f805e006c00780010016004c01f841b00663ed410c84370d3218ac009805f006a276c20b84cd08e6050430b82e9057e041417e8fc304921f743ef900d04c217ac2fc8fb70e4215bc16f81cf111a0a943238157040e00ec00f81971df500be000800f003600fc00980331f6a1a6400989c9005e276a01fc00f007b000405c40358026036200dc00f0036004c8b980d68037003c000801313d20004007800b002602e41cf80230036035a011c013018d006e009853b0c3e0b5421b801b006601f402f8023002620140fa814102321a6433a865b011a2ff404a8181142e13dc07d8191048a28340ed87ad056a1f2c137835080471a640fa8119011a008c775814d03d5006e08c826d0066004c0c7823505aa2684164801b140601fc0288e1e8067004c4bb4023823211cc26681f5011a3bac091812703ae384c2f58f510021006e16a861f0ada123c3b482870522012c6f68dbd0396379a007c0010026003c00d800d01da039434c802319420bf40b0826116a6009c5e1402381da1a640068013194200bc633401b801e00040058013003609a4011856f05be0f0421b8027064a04ac00b80350066004c00b8269014e061c0b08b43170a2dfc5bc804516dd00d600b843704d20b7c2b783c100262af469f8b63196234dc23980251a42029c0c3402784d20b7c2b783c1001625040a080ab0632044c0e782930522032c0a781e9220212b41208f5c8047006c134800f0002002c009843700460c940958017004e1a64019816116862c2c17e8261065500ce41d80a70039009e00d826900160004007843700460c94095865b0026001455e8d3f16c632c469b8473004a3484247856d0822000400988fb04d2002c192812b002e10dc053803f0d2602142f285e308c646642d38594804709a4009894121da02ac080846502260bbc0e19187069e00740118027113230446248c3d1886185c22680411865009e009845b0d32196c01382e905fa1f741308fb7243a2f72013c013176e01dc663402384d223ec69f8cb11a5a34dc30b844d0082348200ec65b14e62af454d8ad70d32070200dc00f0002002c009801b003a15bc16f8437004600cc03d802702c21a640098b43166600be12e82fc804f196c0098c7716c632c409d81250c2e08e4396901f0d261ba43ee85e91e9a1a0450a853e804709ac16f856f0782002c19185411282073c835829100d207c200ec01300160004007801b064610dc00e8023008600d4013869903ee0bf40b08b42804f2f3c5b18cb102521c7c09240238026006c191805902920a04056802700460012013c65b00261a640fb845b05fa0ccc62f8a23199d008e63b8637200900760098a7315362a1c0198a5b03ea06340a482811d85006e184839f1961003e0008013005e003c674801b1559003e0078291003a09a40138001086e00bc00785eb0026002c024801d004601ec0008437005e003c2f580130016012400e82910cea0b540118269002600f449d856d00720106208826902b610f201cc177007100fe47d80a700b9008e32d84e100262af45228ae70d32401c09d8417099a1f2c3ba8f9d0dc63f241ca844b02a619f416d852a803b004c0058001005e01240078291050e0a4c2f5843705aa187c193803302f647fc15982af1752007416c83d10d260f740fc8013023e00d47cd87cb0faa1c943b7812516de2e141888b78803b046c16a861f0026010c01a91370356195428781fd007e174c0b6400f805e10dc0008013001e01040118001086e00bc007801d0082002c009804900e201ee195800480e310dc16a861f0ed2010401ec2690cb6004c01e922500e21a640b08b0b16f20b2403bc2611e7a1eb2038cd3f1a5a34845b18d370182017608f8d3f1a5a2d8c69b8417243a04ec2154049a4420bdc5b1404184d2) (ReplayFast.packedGroup 6 0xe840b28b57161e2cdc2a28b90801b0eac07882e1086e4564824909f21320c94232800d069e05945ab8b87168e2dcc04c8b830cbe13141f581b6801b44ec0b28b0f168e101459b40098006000428880050016004c827810d21463f4c35880f7000e00248b9803705de1a7c4f6805f1456277c32f84c5058206dc03a837c8013001c7e982ef21460254086869f01e20c8c8ef82d30cea3e94096849113da203c40689cd0042197c0fa818100da029450d4007821a03c47fc82d30cea04b483e916100dd000e000800b0026001c5b380091a9a000c03089fc80130004003800b000a27f421b8d43098a0b841818b6719da197c48580f12132005c8ac909f1a4a34c41928cb5009e00241f6809d1a760ffc0754007800233b432f80050016004c827810d1fa6353400182ef01ee184423b8d43098a411c4fe810d0002241c48580130106471c50e868b1a610016002816700020014031800500022ac417b865f0a221a7c0058007153e3f1c3ee87e10fca407c387873d001a2114421805504d202ac05380cf15b60f9420884c7096e06da006cab1151609740fa833305ce0a641c88058800f00140008ab10a22046416782f70cbe1a7c12e81f500aa2ff48e3809503022b8a002c001002636b40008ac1000a32d40828617000e3ffc6a18417158211e4483890b09ba015413480ab014e033c698841107fe02740658d251a76013c3a34007800233b45608c7b061a14440fa816316ce197c0028cb5120e242c005832300aa05247568091015a34c469d837507d234942088f02800b00040098dad22e60004005801319da242c4838ac118f6197c186847902c62d9c08c80051a9a000c31280550fc602448e38fe51a6247ac69d4005886e0b5433a81190282000463d851119da07d456089071216015404681571c1e471c7e881d300320534122806b00b5000600380010026002c002800d001e28a4078895512ae09a41d580a717e648146be90f71ac6469c6c98343002233747fc841b057a2e3c1928c011e260b846ce401185a63dd428f80030d623ca2007c00d000a002c0098001000e28a41cf83ab17e6003c66e8ff906460f8c15e8b8f18023674170909f22763b62007c0f112aa3dd408882d30cea36740968c01002a2e3a006c0050016004c00080071a262bcc00686a3059a05845c7800f0022434c3dd8fff1b2500460098010801f0014009800b0002001c6898af3001a05845c782cd0d461974629895512ae32541cf825d06661cd47db87ad1afa0244514400d800a004c00580011b3a28a40028013001600045798007086e364c23984cd18a60034134801b001e05845c780ab0892033c6be83e508220ffc065858d1ac6362c027834300f1003e003800b002600140008cdd057e003400e800f0002004c0058005000e314c6be858d04d210dc6c980ab004e033c90284111e36358c29b8046803b002c0098005000225544ab80a680370014009800b00022bcc0068007002345cc007c161171d0036002800b002600040038459073e05845c78e0f00b2022400682df05aa0f8c19181a71d850036002800b002600040038161171e0164044839f08b2003466e8323057e3bda006c0050026002c000800718a6344c64a8161171e016404f80891c1e11644aa8957023219d40e98019029a00ac0268bf2800f0014000800b0026352a002c0130002002c0038003001a004400286b1001e00744fb809b00c221a443380651709003e00e8f531296252462783ab17de09840078269014e3c9487b8d79064a357c8d382d3083e363a007cd0f171604ec62783270a02324478391cd011e47c48078d78800b0044006800b0026001c35880030002351c00280ed16c608dc024813b2396003c3ee8ba7203e3edc14883ad0cda08341058e4c8023003400980d70002001c005801300060034008865b022a007443b87dd1f6e01cc3d6801b00c221a443380a716f1006e000800d000e002c009800300220454039801d10ee1f9439e801b01fe1ac41938e89002601845228b3302461b2a00ed22109fd006e009801f009227dc2b44011802623ec47f8d47000a03b45b18611027605c41b18d2d13f2029c63b400d8016004c00380030cb600040a0800d021a03c47e980f705de003c00889f710ee31243ee8fb70f5a03f2008c001000e002c0098003001a043407b8fd305de003c32d8a2500363fe2007c65b0026351c0458d3e801b002c00980070006196c000800d001e051c3088025003a1364218841b10ee008c3ee87df0fca3edc3c087210e7a1eb419982590c6a25dc50689db23760d242ce84490aa60044844401da2e60072012c01f05ee18ca00fc01301ca064c684401d8002001c0058013000600340078147073e008c43b87e50e7a004c4bb8013059a14ec199400f807a00360a0800b0026001c0018001001a007c308800f0862250420d860d08ae21dc3ee87df1f6e1e0401280ff0f36422c2f5863b003900960098d09189225144a180a1243a029c040400f9c1e050432d8013023219d401691c717fa0e7c2a0809513ee21dc3ee8fb7001e03fc26c908b03a6237444c921d1255003e6848c49191e36140fa800e803f196c0098c4f1292252c687801b19b206a47d580a70fba0e246bc401b9a1e0bdc6278141023200b48e38bfd0a0232446c38095001f09740c0400d8282)) (q (ReplayFast.packedGroup 3 0x366c3948fd922b21c840808cdb057a1e0a002c013000600046a48953129e002c6cf8161144e2e3400280a704d245cc0558d7b19b6033c30b810508220ffc6b08d89089a3ffc6c840058002004c00580031b3e352468882f70a22254c4a78c9300b2024412e81f5012a02b46bd8d890b420e5c11887110e1e1afc3f083d7088e0c3432f8681142a165c0e68d88800700040058003000a2e540b2800b000600046a84005800600040058a2f0016000c0008d51000e059c57c40038002000c004919f0012000c000800500160eac006800f02ca09a41d5869f16ae2c3c5c8865f05ee0b2c23b90f706fa155c5b9400f8d3e) (ReplayFast.packedGroup 2 0x80130016000c288800515e200245138d9f1a92344417b8953129e001c1d580a704d22e345f88d7b21ee469c60182611ac236446cd834305c2456428f83251e4100262888c93144e35240788d9f1a22197c00383ab171a2fc409d8c03038a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29484 : (runProg 6 (evenMask 217) (s29484,get4 s29484 0) p29484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h90 h94 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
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
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s29484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4028 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4870 u8 8),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2086,(R Z5423 u86 86),Z2086,Z2086⟩,⟨(R u90 Z2976 90),Z6626,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z193,(R Z4276 u96 96),Z193,Z193⟩,⟨(R u90 Z1335 90),Z4970,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2269 107),Z5556,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3237,Z7217,Z3237,Z3237⟩⟩,⟨⟨Z512,(R Z4578 u96 96),Z512,Z512⟩,⟨Z1581,(R Z5197 u93 93),Z1581,Z1581⟩,⟨(R u49 Z2493 49),(R Z5729 u93 93),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3506,Z7605,Z3506,Z3506⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4769 u8 8) u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1863,Z5295,Z1863,Z1863⟩,⟨(R u113 Z2725 113),Z5836,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4068,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,(R (R Z4892 u8 8) u126 126),Z1158,Z1158⟩,⟨Z2155,(R (R Z5466 u86 86) u96 96),Z2155,Z2155⟩,⟨(R u107 Z3037 107),Z6821,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z329,(R Z4360 u86 86),Z329,Z329⟩,⟨Z1382,Z5001,Z1382,Z1382⟩,⟨(R u45 Z2309 45),(R Z5658 u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3276,Z7426,Z3276,Z3276⟩⟩,⟨⟨(R u16 Z576 16),Z4624,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1619 u93 93) u96 96),(R Z5217 u86 86),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u49 Z2524 49),(R Z5756 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,Z7660,Z3575,Z3575⟩⟩,⟨⟨Z971,(R Z4794 u8 8),Z971,Z971⟩,⟨(R u109 Z1918 109),(R Z5320 u86 86),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2807,(R Z5872 u126 126),Z2807,Z2807⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1185,Z4930,Z1185,Z1185⟩,⟨(R u43 Z2213 43),(R (R Z5486 u86 86) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3078,(R Z6904 u70 70),Z3078,Z3078⟩⟩,⟨⟨Z351,(R Z4474 u96 96),Z351,Z351⟩,⟨Z1420,(R (R Z5019 u96 96) u126 126),Z1420,Z1420⟩,⟨(R u109 Z2328 109),(R Z5678 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,Z7491,Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4672,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1731,Z5252,Z1731,Z1731⟩,⟨(R u49 Z2579 49),(R Z5776 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,Z7802,Z3633,Z3633⟩⟩,⟨⟨Z998,(R (R Z4815 u8 8) u93 93),Z998,Z998⟩,⟨(R Z1992 u70 70),(R Z5367 u93 93),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2871 120),Z6312,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z3862⟩⟩,⟨⟨⟨Z174,Z4228,Z174,Z174⟩,⟨Z1212,Z4951,Z1212,Z1212⟩,⟨(R u107 Z2237 107),Z5529,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3125 45),(R Z6984 u70 70),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z474,(R Z4544 u93 93),Z474,Z474⟩,⟨(R u90 Z1455 90),Z5039,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5708 u93 93) u96 96),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3439,Z7530,Z3439,Z3439⟩⟩,⟨⟨(R u16 Z783 16),(R Z4732 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u43 Z1793 43),(R Z5271 u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2661 120),(R Z5809 u126 126),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3684⟩,⟨⟨Z1027,(R Z4848 u8 8),Z1027,Z1027⟩,⟨Z2047,(R Z5395 u126 126),Z2047,Z2047⟩,⟨(R u120 Z2890 120),Z6442,(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4039 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,(R Z4875 u8 8),Z1101,Z1101⟩,⟨Z2090,(R Z5428 u86 86),Z2090,Z2090⟩,⟨(R u90 Z2988 90),Z6785,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u65 Z232 65),Z4296,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z4976,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u107 Z2273 107),Z5563,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3258,Z7271,Z3258,Z3258⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4583 u96 96) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1585,Z5202,Z1585,Z1585⟩,⟨(R u113 Z2507 113),(R Z5738 u93 93),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3536,Z7614,Z3536,Z3536⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4774 u8 8) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1884,Z5302,Z1884,Z1884⟩,⟨Z2743,(R Z5845 u126 126),Z2743,Z2743⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4080 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1166,(R Z4897 u8 8),Z1166,Z1166⟩,⟨Z2177,(R (R (R Z5471 u86 86) u96 96) u126 126),Z2177,Z2177⟩,⟨Z3047,Z6841,Z3047,Z3047⟩⟩,⟨⟨Z333,(R Z4382 u96 96),Z333,Z333⟩,⟨Z1393,(R Z5005 u93 93),Z1393,Z1393⟩,⟨(R u109 Z2313 109),(R Z5663 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u120 Z3295 120),Z7436,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z589,Z4628,Z589,Z589⟩,⟨(R u16 Z1631 16),Z5223,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2530 49),(R Z5761 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3593,Z7672,Z3593,Z3593⟩⟩,⟨⟨Z984,(R (R Z4801 u8 8) u86 86),Z984,Z984⟩,⟨Z1944,(R (R Z5325 u86 86) u126 126),Z1944,Z1944⟩,⟨(R u120 Z2818 120),(R Z6050 u70 70),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1191,(R Z4935 u126 126),Z1191,Z1191⟩,⟨(R u43 Z2223 43),(R Z5494 u86 86),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3097,(R Z6938 u70 70),Z3097,Z3097⟩⟩,⟨⟨Z398,Z4488,Z398,Z398⟩,⟨Z1430,Z5023,Z1430,Z1430⟩,⟨(R u45 Z2332 45),Z5684,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3357,Z7497,Z3357,Z3357⟩⟩,⟨⟨(R u109 Z659 109),Z4698,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1768,Z5257,Z1768,Z1768⟩,⟨(R u113 Z2605 113),(R (R Z5781 u96 96) u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3653,Z7817,Z3653,Z3653⟩⟩,⟨⟨Z1003,(R Z4821 u8 8),Z1003,Z1003⟩,⟨Z2002,(R Z5374 u96 96),Z2002,Z2002⟩,⟨(R u120 Z2875 120),Z6402,(R u120 Z2875 120),(R u120 Z2875 120)⟩,Z3868⟩⟩,⟨⟨⟨Z179,Z4236,Z179,Z179⟩,⟨(R u120 Z1237 120),(R (R Z4956 u86 86) u96 96),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u107 Z2241 107),(R Z5539 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3169,(R Z7012 u70 70),Z3169,Z3169⟩⟩,⟨⟨(R u90 Z488 90),(R Z4554 u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1488 u30 30),Z5044,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5712 u93 93) u96 96),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3465,Z7556,Z3465,Z3465⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4739 u8 8),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u107 Z1828 107),(R Z5276 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2668,(R Z5816 u126 126),Z2668,Z2668⟩,Z3708⟩,⟨⟨Z1037,(R (R Z4854 u8 8) u93 93),Z1037,Z1037⟩,⟨Z2051,(R Z5401 u126 126),Z2051,Z2051⟩,⟨Z2942,Z6456,Z2942,Z2942⟩,(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4048 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R (R Z4881 u8 8) u126 126),Z1108,Z1108⟩,⟨(R u120 Z2094 120),(R Z5449 u86 86),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u43 Z3005 43),Z6805,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4330 u86 86) u96 96),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z4992 u96 96),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u107 Z2277 107),Z5578,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3263,Z7406,Z3263,Z3263⟩⟩,⟨⟨(R u107 Z548 107),Z4592,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1589,Z5207,Z1589,Z1589⟩,⟨(R u113 Z2512 113),(R (R Z5745 u93 93) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3542,Z7635,Z3542,Z3542⟩⟩,⟨⟨Z954,(R Z4779 u8 8),Z954,Z954⟩,⟨Z1888,(R Z5310 u126 126),Z1888,Z1888⟩,⟨(R u120 Z2763 120),(R Z5855 u126 126),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1172,Z4921,Z1172,Z1172⟩,⟨Z2201,(R Z5475 u86 86),Z2201,Z2201⟩,⟨Z3065,Z6847,Z3065,Z3065⟩⟩,⟨⟨Z340,Z4400,Z340,Z340⟩,⟨Z1408,(R (R Z5010 u93 93) u126 126),Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R Z5667 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3313 u96 96) u126 126),Z7449,(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4642 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u16 Z1645 16),Z5229,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2551 113),(R (R Z5766 u96 96) u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,Z7744,Z3613,Z3613⟩⟩,⟨⟨Z989,(R (R Z4805 u8 8) u86 86),Z989,Z989⟩,⟨Z1959,Z5337,Z1959,Z1959⟩,⟨(R u120 Z2822 120),(R Z6088 u70 70),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3830⟩⟩,⟨⟨⟨Z161,(R Z4196 u86 86),Z161,Z161⟩,⟨Z1196,Z4940,Z1196,Z1196⟩,⟨(R u107 Z2227 107),(R (R Z5501 u86 86) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3101,(R Z6961 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4514 u93 93) u96 96),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1441 90),Z5028,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2356 109),Z5690,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3412,Z7506,Z3412,Z3412⟩⟩,⟨⟨Z724,(R Z4703 u126 126),Z724,Z724⟩,⟨Z1778,(R Z5262 u93 93),Z1778,Z1778⟩,⟨Z2626,(R (R Z5788 u96 96) u126 126),Z2626,Z2626⟩,Z3665⟩,⟨⟨Z1009,(R (R Z4838 u8 8) u93 93),Z1009,Z1009⟩,⟨Z2018,(R Z5379 u96 96),Z2018,Z2018⟩,⟨(R u120 Z2880 120),Z6412,(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z3876⟩⟩,⟨⟨⟨Z185,(R Z4248 u126 126),Z185,Z185⟩,⟨Z1266,(R Z4960 u86 86),Z1266,Z1266⟩,⟨(R u43 Z2245 43),(R Z5543 u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3182 u30 30),Z7083,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4562 u96 96),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1573,(R Z5049 u126 126),Z1573,Z1573⟩,⟨Z2456,(R Z5718 u93 93),Z2456,Z2456⟩,⟨Z3488,Z7574,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4743 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1843,Z5282,Z1843,Z1843⟩,⟨(R u120 Z2673 120),Z5823,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3715⟩,⟨⟨Z1041,(R (R Z4859 u8 8) u96 96),Z1041,Z1041⟩,⟨(R u120 Z2078 120),(R Z5410 u126 126),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2952,Z6492,Z2952,Z2952⟩,(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4060,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,(R Z4886 u8 8),Z1148,Z1148⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5459 u86 86) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3019 43),Z6813,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z318,(R Z4350 u86 86),Z318,Z318⟩,⟨Z1362,Z4996,Z1362,Z1362⟩,⟨(R u45 Z2298 45),(R Z5586 u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3268,Z7415,Z3268,Z3268⟩⟩,⟨⟨(R u107 Z557 107),Z4604,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1615,(R (R Z5212 u86 86) u96 96),Z1615,Z1615⟩,⟨(R u113 Z2517 113),(R (R Z5752 u93 93) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3560,Z7647,Z3560,Z3560⟩⟩,⟨⟨Z960,(R (R Z4784 u8 8) u86 86),Z960,Z960⟩,⟨(R u45 Z1898 45),(R (R Z5316 u86 86) u93 93),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2802,(R Z5862 u126 126),Z2802,Z2802⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1179,(R Z4926 u93 93),Z1179,Z1179⟩,⟨Z2205,(R Z5480 u86 86),Z2205,Z2205⟩,⟨Z3074,Z6864,Z3074,Z3074⟩⟩,⟨⟨Z346,(R Z4414 u126 126),Z346,Z346⟩,⟨Z1412,(R Z5014 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z5672,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3322,Z7465,Z3322,Z3322⟩⟩,⟨⟨Z618,Z4652,Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5247 u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2556 113),(R Z5771 u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3617,Z7753,Z3617,Z3617⟩⟩,⟨⟨Z993,(R (R Z4810 u8 8) u86 86),Z993,Z993⟩,⟨Z1965,Z5360,Z1965,Z1965⟩,⟨(R u120 Z2867 120),Z6298,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3858⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4214 u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,Z4946,Z1201,Z1201⟩,⟨(R u107 Z2232 107),(R (R Z5508 u86 86) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,(R Z6972 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z423 1),(R Z4528 u93 93),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1448,Z5033,Z1448,Z1448⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5699,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3433,Z7523,Z3433,Z3433⟩⟩,⟨⟨(R Z773 u80 80),(R Z4722 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1782,(R Z5267 u93 93),Z1782,Z1782⟩,⟨(R Z2650 u56 56),Z5796,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3677⟩,⟨⟨Z1019,(R Z4843 u8 8),Z1019,Z1019⟩,⟨Z2029,Z5387,Z2029,Z2029⟩,⟨(R u120 Z2884 120),Z6430,(R u120 Z2884 120),(R u120 Z2884 120)⟩,Z3880⟩⟩,⟨⟨⟨Z189,(R Z4256 u86 86),Z189,Z189⟩,⟨(R u90 Z1283 90),(R Z4965 u86 86),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2249 43),(R Z5548 u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3232,Z7130,Z3232,Z3232⟩⟩,⟨⟨(R u90 Z501 90),(R Z4569 u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1577,(R Z5056 u126 126),Z1577,Z1577⟩,⟨(R Z2484 u80 80),(R (R Z5723 u93 93) u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3495,Z7590,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4748 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,Z5287,Z1858,Z1858⟩,⟨(R u49 Z2687 49),Z5829,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3721⟩,⟨⟨Z1056,(R (R Z4863 u8 8) u96 96),Z1056,Z1056⟩,⟨Z2082,(R Z5417 u126 126),Z2082,Z2082⟩,⟨Z2963,Z6566,Z2963,Z2963⟩,(R Z4016 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4030 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1096,(R Z4871 u8 8),Z1096,Z1096⟩,⟨(R u120 Z2087 120),(R Z5424 u86 86),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u90 Z2982 90),Z6628,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z194,Z4293,Z194,Z194⟩,⟨(R u94 (R u90 Z1338 90) 94),Z4971,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u107 Z2270 107),(R Z5557 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3238,Z7219,Z3238,Z3238⟩⟩,⟨⟨(R u43 Z519 43),(R Z4580 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,(R Z5198 u96 96),Z1582,Z1582⟩,⟨(R u49 Z2496 49),(R Z5731 u93 93),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3510,Z7606,Z3510,Z3510⟩⟩,⟨⟨(R Z908 u26 26),(R Z4770 u8 8),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1867,(R Z5296 u126 126),Z1867,Z1867⟩,⟨(R u113 Z2726 113),(R Z5837 u126 126),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4074,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,(R Z4893 u8 8),Z1160,Z1160⟩,⟨Z2169,(R (R Z5467 u86 86) u96 96),Z2169,Z2169⟩,⟨(R u107 Z3041 107),Z6825,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z330,(R (R Z4362 u86 86) u126 126),Z330,Z330⟩,⟨Z1383,(R (R Z5002 u93 93) u96 96),Z1383,Z1383⟩,⟨(R u45 Z2310 45),(R Z5660 u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3277,Z7429,Z3277,Z3277⟩⟩,⟨⟨(R u16 Z577 16),Z4625,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1620 u93 93) u96 96),(R Z5219 u86 86),(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨(R u49 Z2526 49),(R Z5758 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3578,Z7663,Z3578,Z3578⟩⟩,⟨⟨Z972,(R Z4796 u8 8),Z972,Z972⟩,⟨(R u109 Z1925 109),(R Z5321 u86 86),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2810 u56 56),Z5903,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4114 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1186,Z4931,Z1186,Z1186⟩,⟨(R u43 Z2214 43),(R Z5489 u86 86),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3090,(R Z6933 u70 70),Z3090,Z3090⟩⟩,⟨⟨Z385,(R Z4476 u96 96),Z385,Z385⟩,⟨Z1421,(R Z5020 u96 96),Z1421,Z1421⟩,⟨Z2329,Z5680,Z2329,Z2329⟩,⟨Z3340,Z7493,Z3340,Z3340⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4674,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1742,Z5253,Z1742,Z1742⟩,⟨(R u49 Z2588 49),(R (R Z5777 u96 96) u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,Z7807,Z3639,Z3639⟩⟩,⟨⟨Z1000,(R (R Z4816 u8 8) u96 96),Z1000,Z1000⟩,⟨(R Z1993 u70 70),(R Z5368 u93 93),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2872 120),Z6336,(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3863⟩⟩,⟨⟨⟨Z175,Z4230,Z175,Z175⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4952 u86 86),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u107 Z2238 107),(R (R Z5532 u93 93) u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3143 109),(R Z6993 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4548 u93 93) u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1459,(R Z5040 u126 126),Z1459,Z1459⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5709 u93 93) u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3460,Z7539,Z3460,Z3460⟩⟩,⟨⟨(R u16 Z784 16),(R Z4734 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1807,(R Z5272 u96 96),Z1807,Z1807⟩,⟨Z2662,Z5810,Z2662,Z2662⟩,Z3686⟩,⟨⟨Z1028,(R (R (R Z4849 u8 8) u93 93) u96 96),Z1028,Z1028⟩,⟨Z2048,Z5396,Z2048,Z2048⟩,⟨(R u120 Z2891 120),Z6446,(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4040 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R Z4877 u8 8),Z1102,Z1102⟩,⟨(R u120 Z2091 120),(R (R Z5429 u86 86) u126 126),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u90 Z2992 90),Z6792,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u65 Z233 65),Z4302,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z4977 u126 126),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u107 Z2274 107),(R Z5564 u126 126),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3260,Z7272,Z3260,Z3260⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4584 u96 96) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1586,Z5203,Z1586,Z1586⟩,⟨(R u113 Z2509 113),(R Z5740 u93 93),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3538,Z7617,Z3538,Z3538⟩⟩,⟨⟨Z936,(R Z4775 u8 8),Z936,Z936⟩,⟨Z1885,Z5304,Z1885,Z1885⟩,⟨Z2744,Z5846,Z2744,Z2744⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4082 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R (R Z4901 u8 8) u126 126),Z1167,Z1167⟩,⟨Z2178,(R (R Z5472 u86 86) u96 96),Z2178,Z2178⟩,⟨Z3052,Z6842,Z3052,Z3052⟩⟩,⟨⟨Z334,(R Z4384 u96 96),Z334,Z334⟩,⟨Z1397,(R Z5006 u93 93),Z1397,Z1397⟩,⟨(R u109 Z2314 109),(R Z5664 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3296,Z7445,Z3296,Z3296⟩⟩,⟨⟨Z593,Z4630,Z593,Z593⟩,⟨(R u16 Z1635 16),(R Z5224 u93 93),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2531 49),(R Z5762 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3594,Z7684,Z3594,Z3594⟩⟩,⟨⟨Z985,(R (R (R Z4802 u8 8) u86 86) u93 93),Z985,Z985⟩,⟨Z1949,(R Z5326 u86 86),Z1949,Z1949⟩,⟨(R u120 Z2819 120),(R Z6052 u70 70),(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4190,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,Z4936,Z1192,Z1192⟩,⟨(R u43 Z2224 43),(R (R Z5497 u86 86) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3098,(R Z6942 u70 70),Z3098,Z3098⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4494,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1431,Z5024,Z1431,Z1431⟩,⟨(R u45 Z2334 45),(R Z5685 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,Z7500,Z3373,Z3373⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4700,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1772,(R (R Z5258 u93 93) u96 96),Z1772,Z1772⟩,⟨(R u113 Z2614 113),(R Z5782 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3654,Z7821,Z3654,Z3654⟩⟩,⟨⟨Z1004,(R Z4823 u8 8),Z1004,Z1004⟩,⟨Z2006,(R Z5375 u96 96),Z2006,Z2006⟩,⟨(R u120 Z2876 120),Z6404,(R u120 Z2876 120),(R u120 Z2876 120)⟩,Z3873⟩⟩,⟨⟨⟨Z180,Z4242,Z180,Z180⟩,⟨(R u120 Z1246 120),(R Z4957 u86 86),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2242,(R (R Z5540 u93 93) u126 126),Z2242,Z2242⟩,⟨Z3179,(R Z7013 u70 70),Z3179,Z3179⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4556 u96 96),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1489 u30 30),(R Z5045 u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5714 u93 93) u96 96),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3469,Z7568,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R Z4740 u8 8) u93 93),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1837,Z5278,Z1837,Z1837⟩,⟨Z2669,Z5817,Z2669,Z2669⟩,Z3710⟩,⟨⟨Z1038,(R (R Z4856 u8 8) u93 93),Z1038,Z1038⟩,⟨Z2054,Z5403,Z2054,Z2054⟩,⟨Z2946,Z6464,Z2946,Z2946⟩,(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4054,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,(R Z4882 u8 8),Z1111,Z1111⟩,⟨(R u120 Z2095 120),(R Z5451 u86 86),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u43 Z3009 43),Z6806,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4331 u86 86) u96 96),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u94 (R u90 Z1352 90) 94),Z4993,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u107 Z2278 107),(R Z5579 u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3264,Z7410,Z3264,Z3264⟩⟩,⟨⟨(R u107 Z551 107),Z4596,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1590,(R Z5208 u86 86),Z1590,Z1590⟩,⟨(R u113 Z2513 113),(R Z5746 u93 93),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3543,Z7644,Z3543,Z3543⟩⟩,⟨⟨Z957,(R Z4781 u8 8),Z957,Z957⟩,⟨Z1889,Z5311,Z1889,Z1889⟩,⟨(R u120 Z2772 120),Z5856,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3763⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4095,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1173,(R Z4922 u86 86),Z1173,Z1173⟩,⟨Z2202,(R Z5476 u86 86),Z2202,Z2202⟩,⟨Z3067,Z6857,Z3067,Z3067⟩⟩,⟨⟨Z341,Z4402,Z341,Z341⟩,⟨Z1409,(R Z5011 u93 93),Z1409,Z1409⟩,⟨(R u109 Z2321 109),(R Z5669 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,Z7452,Z3317,Z3317⟩⟩,⟨⟨Z615,(R Z4644 u126 126),Z615,Z615⟩,⟨(R Z1647 u30 30),Z5230,(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u113 Z2552 113),(R Z5767 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3614,Z7745,Z3614,Z3614⟩⟩,⟨⟨Z990,(R (R Z4806 u8 8) u86 86),Z990,Z990⟩,⟨Z1961,(R Z5338 u126 126),Z1961,Z1961⟩,⟨(R u120 Z2823 120),(R Z6100 u70 70),(R u120 Z2823 120),(R u120 Z2823 120)⟩,Z3842⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4200,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1197,(R Z4942 u96 96),Z1197,Z1197⟩,⟨(R u107 Z2228 107),(R Z5502 u86 86),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3102,(R Z6963 u70 70),Z3102,Z3102⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z4516 u93 93) u96 96),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u90 Z1442 90),Z5029,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2357 109),(R Z5691 u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3415,Z7507,Z3415,Z3415⟩⟩,⟨⟨Z750,(R Z4704 u126 126),Z750,Z750⟩,⟨Z1779,(R Z5263 u93 93),Z1779,Z1779⟩,⟨Z2628,Z5790,Z2628,Z2628⟩,Z3671⟩,⟨⟨Z1010,(R (R Z4839 u8 8) u96 96),Z1010,Z1010⟩,⟨Z2020,(R (R Z5380 u96 96) u126 126),Z2020,Z2020⟩,⟨(R u120 Z2881 120),Z6418,(R u120 Z2881 120),(R u120 Z2881 120)⟩,Z3877⟩⟩,⟨⟨⟨Z186,Z4250,Z186,Z186⟩,⟨Z1267,(R Z4961 u86 86),Z1267,Z1267⟩,⟨(R u43 Z2246 43),(R Z5544 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3183 u30 30),Z7095,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4564 u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1574,Z5050,Z1574,Z1574⟩,⟨Z2478,(R Z5719 u93 93),Z2478,Z2478⟩,⟨Z3489,Z7575,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4744 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,(R Z5283 u126 126),Z1847,Z1847⟩,⟨Z2674,Z5825,Z2674,Z2674⟩,Z3716⟩,⟨⟨Z1042,(R (R Z4860 u8 8) u96 96),Z1042,Z1042⟩,⟨Z2079,Z5411,Z2079,Z2079⟩,⟨Z2957,Z6537,Z2957,Z2957⟩,(R (R Z4008 u8 8) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4062 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1153,(R (R Z4887 u8 8) u126 126),Z1153,Z1153⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5462 u86 86) u93 93) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3031 107),Z6815,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z320,(R Z4351 u86 86),Z320,Z320⟩,⟨Z1365,Z4997,Z1365,Z1365⟩,⟨(R u45 Z2299 45),(R (R Z5653 u93 93) u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3270,Z7419,Z3270,Z3270⟩⟩,⟨⟨(R u107 Z558 107),Z4612,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1616,(R Z5213 u86 86),Z1616,Z1616⟩,⟨(R u113 Z2518 113),(R Z5753 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3561,Z7648,Z3561,Z3561⟩⟩,⟨⟨Z967,(R Z4787 u8 8),Z967,Z967⟩,⟨(R u45 Z1899 45),(R (R Z5317 u86 86) u96 96),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2803,(R Z5866 u126 126),Z2803,Z2803⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1180,(R Z4927 u96 96),Z1180,Z1180⟩,⟨Z2206,(R Z5481 u86 86),Z2206,Z2206⟩,⟨Z3075,Z6868,Z3075,Z3075⟩⟩,⟨⟨Z347,(R Z4416 u126 126),Z347,Z347⟩,⟨Z1413,(R Z5015 u96 96),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z5673,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,Z7467,Z3325,Z3325⟩⟩,⟨⟨(R u45 Z634 45),Z4656,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5248 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z5772 u96 96) u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,Z7797,Z3618,Z3618⟩⟩,⟨⟨Z994,(R (R (R Z4811 u8 8) u86 86) u126 126),Z994,Z994⟩,⟨Z1981,(R Z5361 u126 126),Z1981,Z1981⟩,⟨(R u120 Z2868 120),Z6300,(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3859⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4216 u96 96),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1202,Z4947,Z1202,Z1202⟩,⟨(R u107 Z2233 107),(R Z5521 u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3108 45),(R Z6974 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z455,(R Z4532 u93 93),Z455,Z455⟩,⟨Z1449,(R Z5034 u126 126),Z1449,Z1449⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5700 u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3434,Z7524,Z3434,Z3434⟩⟩,⟨⟨(R Z774 u80 80),(R Z4724 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1784,(R Z5268 u96 96),Z1784,Z1784⟩,⟨(R Z2651 u56 56),Z5797,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3680⟩,⟨⟨Z1021,(R Z4844 u8 8),Z1021,Z1021⟩,⟨Z2043,Z5391,Z2043,Z2043⟩,⟨(R u120 Z2886 120),Z6434,(R u120 Z2886 120),(R u120 Z2886 120)⟩,Z3881⟩⟩,⟨⟨⟨Z190,(R Z4273 u96 96),Z190,Z190⟩,⟨(R u90 Z1284 90),Z4967,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2250 43),(R (R Z5549 u96 96) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3234,Z7149,Z3234,Z3234⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4570 u96 96),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1578,(R Z5193 u86 86),Z1578,Z1578⟩,⟨(R Z2485 u80 80),(R Z5724 u93 93),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3496,Z7592,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4749 u8 8) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,Z5289,Z1859,Z1859⟩,⟨Z2705,(R Z5830 u126 126),Z2705,Z2705⟩,Z3722⟩,⟨⟨(R (R Z1089 u86 86) u93 93),(R (R Z4865 u8 8) u96 96),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨(R u120 Z2083 120),(R (R Z5420 u86 86) u93 93),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z2968 u26 26),Z6568,(R Z2968 u26 26),(R Z2968 u26 26)⟩,(R Z4020 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4032 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R Z4873 u8 8),Z1098,Z1098⟩,⟨Z2088,(R Z5425 u86 86),Z2088,Z2088⟩,⟨Z2986,Z6751,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z195 1),Z4294,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 (R u90 Z1339 90) 94),Z4973,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u107 Z2271 107),Z5560,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3246,Z7226,Z3246,Z3246⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4581 u96 96) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1583,Z5199,Z1583,Z1583⟩,⟨(R u49 Z2505 49),(R Z5733 u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3512,Z7608,Z3512,Z3512⟩⟩,⟨⟨(R u90 Z923 90),(R Z4772 u8 8),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1876,Z5298,Z1876,Z1876⟩,⟨Z2731,Z5838,Z2731,Z2731⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4076,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1164,(R Z4895 u8 8),Z1164,Z1164⟩,⟨Z2175,(R (R Z5468 u86 86) u96 96),Z2175,Z2175⟩,⟨(R u107 Z3042 107),Z6827,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z331,(R (R Z4364 u86 86) u126 126),Z331,Z331⟩,⟨Z1385,(R Z5003 u93 93),Z1385,Z1385⟩,⟨(R u45 Z2311 45),(R (R Z5661 u93 93) u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3280,Z7430,Z3280,Z3280⟩⟩,⟨⟨Z579,Z4626,Z579,Z579⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z5220 u86 86) u126 126),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u49 Z2527 49),(R (R Z5759 u96 96) u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3589,Z7666,Z3589,Z3589⟩⟩,⟨⟨Z982,(R (R Z4797 u8 8) u126 126),Z982,Z982⟩,⟨(R u109 Z1931 109),(R Z5322 u86 86),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2815 120),Z5978,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4116 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1188,Z4932,Z1188,Z1188⟩,⟨(R u43 Z2217 43),(R Z5491 u86 86),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3092,(R Z6934 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z386,Z4480,Z386,Z386⟩,⟨Z1422,Z5021,Z1422,Z1422⟩,⟨(R u45 Z2330 45),Z5681,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,Z7494,Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4676,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1755,Z5255,Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R Z5778 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3649,Z7812,Z3649,Z3649⟩⟩,⟨⟨Z1001,(R Z4818 u8 8),Z1001,Z1001⟩,⟨(R Z1994 u70 70),(R (R Z5371 u93 93) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2873 120),Z6348,(R u120 Z2873 120),(R u120 Z2873 120)⟩,Z3864⟩⟩,⟨⟨⟨Z176,Z4232,Z176,Z176⟩,⟨Z1233,(R Z4954 u86 86),Z1233,Z1233⟩,⟨(R u107 Z2239 107),(R Z5536 u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3145 109),(R Z6994 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4550 u93 93),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1464 u96 96),Z5041,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5710 u93 93) u96 96),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3462,Z7545,Z3462,Z3462⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4736 u8 8) u86 86),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u107 Z1815 107),(R Z5274 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2665 120),(R Z5814 u126 126),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3688⟩,⟨⟨Z1031,(R (R Z4851 u8 8) u93 93),Z1031,Z1031⟩,⟨Z2049,Z5398,Z2049,Z2049⟩,⟨(R u120 Z2892 120),Z6448,(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4042 u8 8) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z4878 u8 8),Z1105,Z1105⟩,⟨(R u120 Z2092 120),(R Z5430 u86 86),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2993 u126 126),Z6793,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4304,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z4978,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u107 Z2275 107),Z5567,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3261,Z7399,Z3261,Z3261⟩⟩,⟨⟨(R u107 Z545 107),(R Z4586 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1587,Z5205,Z1587,Z1587⟩,⟨(R u113 Z2510 113),(R Z5742 u93 93),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3539,Z7626,Z3539,Z3539⟩⟩,⟨⟨Z941,(R Z4776 u8 8),Z941,Z941⟩,⟨Z1886,(R Z5305 u126 126),Z1886,Z1886⟩,⟨Z2754,(R Z5850 u126 126),Z2754,Z2754⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4084 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1169,(R Z4902 u8 8),Z1169,Z1169⟩,⟨Z2179,(R Z5473 u86 86),Z2179,Z2179⟩,⟨Z3056,Z6843,Z3056,Z3056⟩⟩,⟨⟨Z335,Z4388,Z335,Z335⟩,⟨Z1403,(R Z5007 u93 93),Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R Z5665 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u120 Z3298 120),Z7446,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4632,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u16 Z1642 16),(R Z5225 u96 96),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2532 49),(R Z5763 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3595,Z7711,Z3595,Z3595⟩⟩,⟨⟨Z986,(R (R (R Z4803 u8 8) u86 86) u96 96),Z986,Z986⟩,⟨Z1950,(R Z5330 u96 96),Z1950,Z1950⟩,⟨(R u120 Z2820 120),(R Z6056 u70 70),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3823⟩⟩,⟨⟨⟨Z139,Z4192,Z139,Z139⟩,⟨Z1193,(R Z4937 u86 86),Z1193,Z1193⟩,⟨(R u43 Z2225 43),(R Z5498 u86 86),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3099,(R Z6945 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4496,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1432,Z5026,Z1432,Z1432⟩,⟨(R u45 Z2335 45),Z5686,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,Z7502,Z3375,Z3375⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R Z4701 u126 126),(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z1774,(R Z5259 u93 93),Z1774,Z1774⟩,⟨(R u113 Z2616 113),(R (R Z5786 u96 96) u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3656,Z7842,Z3656,Z3656⟩⟩,⟨⟨Z1006,(R (R Z4824 u8 8) u126 126),Z1006,Z1006⟩,⟨Z2012,(R Z5376 u96 96),Z2012,Z2012⟩,⟨(R u120 Z2877 120),Z6406,(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z3874⟩⟩,⟨⟨⟨Z181,Z4244,Z181,Z181⟩,⟨(R (R Z1248 u86 86) u96 96),(R Z4958 u86 86),(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨(R u43 Z2243 43),(R Z5541 u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3180 u30 30),(R Z7015 u70 70),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4558 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1490 u30 30),Z5046,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2435,(R (R (R Z5715 u93 93) u96 96) u126 126),Z2435,Z2435⟩,⟨Z3471,Z7570,Z3471,Z3471⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4741 u8 8) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1840,Z5279,Z1840,Z1840⟩,⟨(R u120 Z2671 120),(R Z5821 u126 126),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3712⟩,⟨⟨Z1039,(R (R (R Z4857 u8 8) u93 93) u126 126),Z1039,Z1039⟩,⟨Z2060,Z5405,Z2060,Z2060⟩,⟨Z2947,Z6474,Z2947,Z2947⟩,(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4056,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z4883 u8 8),Z1114,Z1114⟩,⟨Z2102,(R (R Z5452 u86 86) u126 126),Z2102,Z2102⟩,⟨(R u43 Z3015 43),Z6808,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z300,(R (R Z4332 u86 86) u96 96),Z300,Z300⟩,⟨(R u90 Z1357 90),Z4994,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2294,Z5580,Z2294,Z2294⟩,⟨Z3265,Z7411,Z3265,Z3265⟩⟩,⟨⟨(R u107 Z554 107),Z4600,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1591,(R Z5210 u86 86),Z1591,Z1591⟩,⟨(R u113 Z2514 113),(R (R Z5750 u93 93) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3546,Z7645,Z3546,Z3546⟩⟩,⟨⟨Z958,(R (R Z4782 u8 8) u126 126),Z958,Z958⟩,⟨Z1890,(R Z5312 u126 126),Z1890,Z1890⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z5860 u126 126),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4096,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1176,Z4923,Z1176,Z1176⟩,⟨Z2203,(R Z5478 u86 86),Z2203,Z2203⟩,⟨Z3068,Z6858,Z3068,Z3068⟩⟩,⟨⟨Z343,Z4404,Z343,Z343⟩,⟨Z1410,(R Z5012 u96 96),Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R (R Z5670 u96 96) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z7463,Z3318,Z3318⟩⟩,⟨⟨(R Z616 u80 80),Z4646,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5232,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R Z5768 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3615,Z7747,Z3615,Z3615⟩⟩,⟨⟨Z991,(R (R Z4807 u8 8) u86 86),Z991,Z991⟩,⟨Z1962,(R Z5353 u96 96),Z1962,Z1962⟩,⟨Z2833,Z6118,Z2833,Z2833⟩,Z3847⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4210 u93 93),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1198,Z4943,Z1198,Z1198⟩,⟨(R u107 Z2229 107),(R (R Z5506 u86 86) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3103,(R Z6967 u70 70),Z3103,Z3103⟩⟩,⟨⟨(R u1 Z414 1),(R Z4520 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1443 90),Z5030,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5693,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3417,Z7509,Z3417,Z3417⟩⟩,⟨⟨Z767,Z4706,Z767,Z767⟩,⟨Z1780,(R Z5265 u93 93),Z1780,Z1780⟩,⟨Z2636,(R Z5794 u126 126),Z2636,Z2636⟩,Z3672⟩,⟨⟨Z1016,(R Z4840 u8 8),Z1016,Z1016⟩,⟨Z2021,(R Z5381 u96 96),Z2021,Z2021⟩,⟨(R u120 Z2882 120),Z6422,(R u120 Z2882 120),(R u120 Z2882 120)⟩,Z3878⟩⟩,⟨⟨⟨Z187,Z4252,Z187,Z187⟩,⟨(R Z1276 u26 26),(R Z4963 u86 86),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2247 43),(R Z5545 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3184 u30 30),Z7110,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4566 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1575,(R Z5054 u126 126),Z1575,Z1575⟩,⟨Z2482,(R Z5720 u93 93),Z2482,Z2482⟩,⟨Z3491,Z7577,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4745 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,Z5284,Z1853,Z1853⟩,⟨Z2678,(R Z5826 u126 126),Z2678,Z2678⟩,Z3718⟩,⟨⟨Z1044,(R (R Z4861 u8 8) u96 96),Z1044,Z1044⟩,⟨Z2080,(R Z5415 u126 126),Z2080,Z2080⟩,⟨Z2958,Z6540,Z2958,Z2958⟩,(R (R Z4010 u8 8) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4064 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1154,(R Z4889 u8 8),Z1154,Z1154⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5464 u86 86) u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3033 107),Z6817,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4352 u86 86),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1374,Z4999,Z1374,Z1374⟩,⟨(R u45 Z2300 45),(R Z5655 u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3271,Z7422,Z3271,Z3271⟩⟩,⟨⟨Z565,(R Z4616 u126 126),Z565,Z565⟩,⟨Z1617,(R Z5214 u86 86),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R Z5754 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,Z7650,Z3572,Z3572⟩⟩,⟨⟨Z969,(R (R Z4789 u8 8) u96 96),Z969,Z969⟩,⟨(R u45 Z1904 45),(R Z5318 u86 86),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2805,Z5867,Z2805,Z2805⟩,Z3773⟩⟩,⟨⟨⟨Z113,Z4104,Z113,Z113⟩,⟨Z1181,Z4928,Z1181,Z1181⟩,⟨(R u43 Z2211 43),(R Z5483 u86 86),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3076,Z6872,Z3076,Z3076⟩⟩,⟨⟨Z349,Z4420,Z349,Z349⟩,⟨Z1418,(R Z5016 u96 96),Z1418,Z1418⟩,⟨(R u109 Z2326 109),Z5675,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,Z7485,Z3328,Z3328⟩⟩,⟨⟨(R u45 Z637 45),Z4664,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5249,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R Z5773 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,Z7798,Z3619,Z3619⟩⟩,⟨⟨Z996,(R (R Z4812 u8 8) u86 86),Z996,Z996⟩,⟨Z1990,(R (R Z5363 u93 93) u96 96),Z1990,Z1990⟩,⟨(R u120 Z2869 120),Z6302,(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3860⟩⟩,⟨⟨⟨Z172,Z4220,Z172,Z172⟩,⟨Z1203,Z4949,Z1203,Z1203⟩,⟨(R u107 Z2234 107),(R Z5522 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3115 45),(R Z6978 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z459,(R Z4534 u93 93),Z459,Z459⟩,⟨(R u90 Z1453 90),Z5035,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5701,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3436,Z7525,Z3436,Z3436⟩⟩,⟨⟨(R Z775 u80 80),Z4728,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u43 Z1789 43),(R Z5269 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2652,Z5802,Z2652,Z2652⟩,Z3682⟩,⟨⟨Z1022,(R Z4846 u8 8),Z1022,Z1022⟩,⟨Z2044,Z5392,Z2044,Z2044⟩,⟨(R u120 Z2888 120),Z6436,(R u120 Z2888 120),(R u120 Z2888 120)⟩,Z3882⟩⟩,⟨⟨⟨Z191,(R Z4274 u96 96),Z191,Z191⟩,⟨(R Z1306 u93 93),(R Z4968 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2251 43),(R Z5550 u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3235,Z7189,Z3235,Z3235⟩⟩,⟨⟨(R u78 Z503 78),(R Z4571 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1579,Z5194,Z1579,Z1579⟩,⟨(R Z2486 u80 80),(R Z5726 u93 93),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3498,Z7593,Z3498,Z3498⟩⟩,⟨⟨Z883,(R Z4750 u8 8),Z883,Z883⟩,⟨Z1861,Z5291,Z1861,Z1861⟩,⟨(R u113 Z2714 113),Z5831,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3733⟩,⟨⟨(R (R Z1090 u86 86) u93 93),(R (R (R Z4866 u8 8) u96 96) u126 126),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z2084,(R (R Z5421 u86 86) u96 96),Z2084,Z2084⟩,⟨(R Z2970 u26 26),Z6613,(R Z2970 u26 26),(R Z2970 u26 26)⟩,(R Z4024 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4037 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R (R Z4874 u8 8) u126 126),Z1099,Z1099⟩,⟨(R u120 Z2089 120),(R Z5426 u86 86),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u90 Z2987 90),Z6758,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u1 Z213 1),Z4295,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z4974,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u107 Z2272 107),Z5561,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3252,Z7230,Z3252,Z3252⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4582 u96 96) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1584,Z5200,Z1584,Z1584⟩,⟨(R u113 Z2506 113),(R Z5735 u93 93),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,Z7611,Z3531,Z3531⟩⟩,⟨⟨(R u90 Z924 90),(R (R Z4773 u8 8) u93 93),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1879,(R Z5301 u126 126),Z1879,Z1879⟩,⟨Z2734,Z5844,Z2734,Z2734⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4078 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1165,(R (R Z4896 u8 8) u126 126),Z1165,Z1165⟩,⟨Z2176,(R (R Z5470 u86 86) u96 96),Z2176,Z2176⟩,⟨(R u107 Z3044 107),Z6828,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z332,(R Z4380 u93 93),Z332,Z332⟩,⟨Z1387,(R Z5004 u93 93),Z1387,Z1387⟩,⟨(R u45 Z2312 45),(R Z5662 u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3283,Z7433,Z3283,Z3283⟩⟩,⟨⟨(R u16 Z582 16),Z4627,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1622 u93 93) u96 96),(R Z5221 u86 86),(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,⟨(R u49 Z2529 49),(R Z5760 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3591,Z7667,Z3591,Z3591⟩⟩,⟨⟨Z983,(R (R Z4799 u8 8) u86 86),Z983,Z983⟩,⟨Z1943,(R Z5324 u86 86),Z1943,Z1943⟩,⟨(R u120 Z2817 120),(R Z6044 u70 70),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4118,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1190,Z4934,Z1190,Z1190⟩,⟨(R u43 Z2222 43),(R (R Z5492 u86 86) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3093,(R Z6936 u70 70),Z3093,Z3093⟩⟩,⟨⟨Z389,Z4484,Z389,Z389⟩,⟨Z1423,Z5022,Z1423,Z1423⟩,⟨(R u45 Z2331 45),Z5682,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,Z7495,Z3352,Z3352⟩⟩,⟨⟨(R u109 Z657 109),(R Z4688 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1756,(R Z5256 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R Z5780 u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3652,Z7814,Z3652,Z3652⟩⟩,⟨⟨Z1002,(R Z4820 u8 8),Z1002,Z1002⟩,⟨(R Z1995 u70 70),(R Z5373 u96 96),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2874 120),Z6350,(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z3866⟩⟩,⟨⟨⟨Z178,Z4234,Z178,Z178⟩,⟨(R u120 Z1234 120),(R (R Z4955 u86 86) u93 93),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u107 Z2240 107),(R Z5537 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z6997 u70 70),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4552 u93 93),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1487 u30 30),Z5042,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5711 u93 93) u96 96),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3463,Z7553,Z3463,Z3463⟩⟩,⟨⟨(R u16 Z796 16),(R Z4737 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u107 Z1827 107),(R (R Z5275 u96 96) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2667 120),Z5815,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3707⟩,⟨⟨Z1034,(R (R Z4853 u8 8) u93 93),Z1034,Z1034⟩,⟨Z2050,Z5400,Z2050,Z2050⟩,⟨(R u49 Z2902 49),Z6454,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z3974 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4044 u8 8) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R Z4880 u8 8),Z1107,Z1107⟩,⟨Z2093,(R (R Z5444 u86 86) u96 96),Z2093,Z2093⟩,⟨Z2999,Z6796,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4329 u86 86) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z4991 u93 93),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u107 Z2276 107),Z5572,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3262,Z7401,Z3262,Z3262⟩⟩,⟨⟨(R u107 Z547 107),(R Z4588 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1588,(R Z5206 u126 126),Z1588,Z1588⟩,⟨(R u113 Z2511 113),(R Z5744 u93 93),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,Z7631,Z3540,Z3540⟩⟩,⟨⟨Z953,(R Z4778 u8 8),Z953,Z953⟩,⟨Z1887,Z5306,Z1887,Z1887⟩,⟨(R Z2757 u56 56),Z5854,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4088,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1170,(R (R Z4903 u8 8) u126 126),Z1170,Z1170⟩,⟨Z2195,(R Z5474 u86 86),Z2195,Z2195⟩,⟨Z3063,Z6845,Z3063,Z3063⟩⟩,⟨⟨Z336,Z4392,Z336,Z336⟩,⟨Z1407,(R Z5009 u93 93),Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R Z5666 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u120 Z3307 120),Z7448,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4640,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u16 Z1644 16),Z5227,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2549 113),(R Z5765 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3596,Z7742,Z3596,Z3596⟩⟩,⟨⟨Z988,(R (R Z4804 u8 8) u86 86),Z988,Z988⟩,⟨Z1956,Z5335,Z1956,Z1956⟩,⟨(R u120 Z2821 120),(R Z6064 u70 70),(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z3825⟩⟩,⟨⟨⟨Z141,(R Z4194 u86 86),Z141,Z141⟩,⟨Z1194,Z4938,Z1194,Z1194⟩,⟨(R u107 Z2226 107),(R Z5500 u86 86),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3100,(R Z6959 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4508 u126 126),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1433,(R Z5027 u126 126),Z1433,Z1433⟩,⟨(R u45 Z2337 45),Z5688,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3390,Z7504,Z3390,Z3390⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4702 u126 126),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1775,(R Z5260 u93 93),Z1775,Z1775⟩,⟨(R u113 Z2617 113),(R Z5787 u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3658⟩,⟨⟨Z1007,(R Z4825 u8 8),Z1007,Z1007⟩,⟨Z2017,(R Z5377 u96 96),Z2017,Z2017⟩,⟨(R u120 Z2879 120),Z6410,(R u120 Z2879 120),(R u120 Z2879 120)⟩,Z3875⟩⟩,⟨⟨⟨Z184,(R Z4246 u126 126),Z184,Z184⟩,⟨Z1254,(R Z4959 u86 86),Z1254,Z1254⟩,⟨(R u43 Z2244 43),(R Z5542 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3181 u30 30),(R Z7033 u70 70),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4560 u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1572,Z5048,Z1572,Z1572⟩,⟨(R u16 Z2455 16),(R (R Z5716 u93 93) u96 96),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3473,Z7572,Z3473,Z3473⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4742 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1841,Z5280,Z1841,Z1841⟩,⟨(R u120 Z2672 120),Z5822,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3713⟩,⟨⟨Z1040,(R (R Z4858 u8 8) u93 93),Z1040,Z1040⟩,⟨Z2077,Z5409,Z2077,Z2077⟩,⟨Z2949,Z6480,Z2949,Z2949⟩,(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1119 u30 30),(R Z4884 u8 8),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),Z6810,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z315,(R Z4349 u86 86),Z315,Z315⟩,⟨Z1360,Z4995,Z1360,Z1360⟩,⟨(R u45 Z2297 45),(R Z5584 u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3267,Z7413,Z3267,Z3267⟩⟩,⟨⟨(R u107 Z556 107),Z4602,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1592,(R (R Z5211 u86 86) u93 93),Z1592,Z1592⟩,⟨(R u113 Z2516 113),(R Z5751 u93 93),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3553,Z7646,Z3553,Z3553⟩⟩,⟨⟨Z959,(R Z4783 u8 8),Z959,Z959⟩,⟨(R u45 Z1892 45),(R Z5315 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2787,Z5861,Z2787,Z2787⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1177,Z4925,Z1177,Z1177⟩,⟨Z2204,(R (R Z5479 u86 86) u126 126),Z2204,Z2204⟩,⟨Z3073,Z6862,Z3073,Z3073⟩⟩,⟨⟨Z344,Z4412,Z344,Z344⟩,⟨Z1411,(R Z5013 u96 96),Z1411,Z1411⟩,⟨(R u109 Z2323 109),(R Z5671 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,Z7464,Z3321,Z3321⟩⟩,⟨⟨(R Z617 u80 80),Z4648,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5233 u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2554 113),(R Z5769 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3616,Z7748,Z3616,Z3616⟩⟩,⟨⟨Z992,(R (R Z4808 u8 8) u86 86),Z992,Z992⟩,⟨Z1964,Z5358,Z1964,Z1964⟩,⟨Z2839,Z6182,Z2839,Z2839⟩,Z3854⟩⟩,⟨⟨⟨Z165,(R Z4212 u93 93),Z165,Z165⟩,⟨Z1199,Z4944,Z1199,Z1199⟩,⟨(R u107 Z2230 107),(R Z5507 u86 86),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3104,(R Z6970 u70 70),Z3104,Z3104⟩⟩,⟨⟨(R u1 Z420 1),(R Z4524 u93 93),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1447,Z5031,Z1447,Z1447⟩,⟨(R u109 Z2360 109),Z5695,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3432,Z7511,Z3432,Z3432⟩⟩,⟨⟨(R Z772 u80 80),Z4708,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1781,(R (R Z5266 u93 93) u126 126),Z1781,Z1781⟩,⟨Z2648,Z5795,Z2648,Z2648⟩,Z3675⟩,⟨⟨Z1018,(R Z4841 u8 8),Z1018,Z1018⟩,⟨Z2022,Z5385,Z2022,Z2022⟩,⟨(R u120 Z2883 120),Z6426,(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z3879⟩⟩,⟨⟨⟨Z188,(R Z4254 u86 86),Z188,Z188⟩,⟨(R Z1278 u26 26),(R (R Z4964 u86 86) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2248 43),(R Z5546 u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3211,Z7129,Z3211,Z3211⟩⟩,⟨⟨Z500,(R Z4568 u96 96),Z500,Z500⟩,⟨Z1576,Z5055,Z1576,Z1576⟩,⟨(R Z2483 u80 80),(R Z5722 u93 93),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3493,Z7589,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4746 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,Z5286,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z5827,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩,⟨⟨Z1051,(R (R Z4862 u8 8) u96 96),Z1051,Z1051⟩,⟨(R u120 Z2081 120),Z5416,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2960,Z6556,Z2960,Z2960⟩,(R (R Z4012 u8 8) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4066,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,(R Z4891 u8 8),Z1155,Z1155⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5465 u86 86) u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3035 107),Z6819,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z328,(R Z4358 u86 86),Z328,Z328⟩,⟨Z1381,(R Z5000 u126 126),Z1381,Z1381⟩,⟨(R u45 Z2306 45),(R Z5657 u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3274,Z7424,Z3274,Z3274⟩⟩,⟨⟨Z568,Z4620,Z568,Z568⟩,⟨Z1618,(R Z5216 u86 86),Z1618,Z1618⟩,⟨Z2522,(R Z5755 u96 96),Z2522,Z2522⟩,⟨Z3574,Z7651,Z3574,Z3574⟩⟩,⟨⟨Z970,(R Z4793 u8 8),Z970,Z970⟩,⟨Z1913,(R Z5319 u86 86),Z1913,Z1913⟩,⟨Z2806,(R Z5868 u126 126),Z2806,Z2806⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4110,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1182,Z4929,Z1182,Z1182⟩,⟨(R u43 Z2212 43),(R Z5485 u86 86),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3077,Z6876,Z3077,Z3077⟩⟩,⟨⟨Z350,(R Z4472 u93 93),Z350,Z350⟩,⟨Z1419,(R Z5018 u96 96),Z1419,Z1419⟩,⟨(R u109 Z2327 109),Z5677,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3337,Z7489,Z3337,Z3337⟩⟩,⟨⟨(R u45 Z638 45),(R Z4668 u126 126),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5251,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2578 49),(R Z5774 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3620,Z7799,Z3620,Z3620⟩⟩,⟨⟨Z997,(R Z4814 u8 8),Z997,Z997⟩,⟨(R Z1991 u70 70),(R Z5365 u93 93),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2870 120),Z6304,(R u120 Z2870 120),(R u120 Z2870 120)⟩,Z3861⟩⟩,⟨⟨⟨Z173,Z4224,Z173,Z173⟩,⟨Z1206,(R Z4950 u126 126),Z1206,Z1206⟩,⟨(R u107 Z2236 107),Z5527,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3121 45),(R Z6981 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z463,(R Z4536 u93 93),Z463,Z463⟩,⟨(R u90 Z1454 90),Z5037,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5705 u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3437,Z7526,Z3437,Z3437⟩⟩,⟨⟨Z776,(R Z4730 u126 126),Z776,Z776⟩,⟨(R u43 Z1792 43),(R Z5270 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u120 Z2659 120),Z5808,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3683⟩,⟨⟨Z1025,(R (R Z4847 u8 8) u126 126),Z1025,Z1025⟩,⟨Z2046,Z5394,Z2046,Z2046⟩,⟨(R u120 Z2889 120),Z6438,(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3883⟩⟩,⟨⟨⟨Z192,(R Z4275 u96 96),Z192,Z192⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z4969 u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u43 Z2252 43),Z5554,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3236,Z7215,Z3236,Z3236⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4572 u96 96),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1580,Z5196,Z1580,Z1580⟩,⟨(R u49 Z2490 49),(R Z5727 u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,Z7596,Z3500,Z3500⟩⟩,⟨⟨(R Z904 u26 26),(R Z4768 u8 8),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1862,Z5293,Z1862,Z1862⟩,⟨(R u113 Z2720 113),(R Z5835 u126 126),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3735⟩,⟨⟨(R Z1091 u86 86),(R (R Z4867 u8 8) u96 96),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u120 Z2085 120),(R Z5422 u86 86),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z2971 u26 26),Z6625,(R Z2971 u26 26),(R Z2971 u26 26)⟩,(R Z4026 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29484 ok29484)
