import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s12509 : Store4 := (node (node (node (node (node (lf 1106053) (lf 864796144299262110) (lf 963856091493089308) (lf 7231799291609604079624)) (node (lf 11879587985) (lf 16040714443) (lf 105557948629016) (lf 7674566193072293806102)) (node (lf 14966841503) (lf 17114587295) (lf 102261292744744) (lf 14966841503)) (node (lf 16040452263) (lf 17114710238) (lf 7822338323837052616762) (lf 16040452263))) (node (node (lf 10000343173) (lf 14161600707) (lf 112159514787912) (lf 7231871349203642138632)) (node (lf 117108525670547) (lf 1745107) (lf 1008918473160097816) (lf 8191093047033168429088)) (node (lf 15235063971) (lf 195719848542244) (lf 112156897542184) (lf 15235063971)) (node (lf 3959857203) (lf 3408215) (lf 1008911876358930496) (lf 3959857203))) (node (node (lf 9664798854) (lf 954875284410613892) (lf 102258474024984) (lf 7674755336560062316552)) (node (lf 1677910037) (lf 14967038151) (lf 1008892084880736284) (lf 8781505956480817807402)) (node (lf 98967590576260) (lf 131407411962059) (lf 1008900880974020652) (lf 98967590576260)) (node (lf 319511) (lf 3506545) (lf 1144037459110920264) (lf 319511))) (node (node (lf 1302667) (lf 1679437) (lf 837768490630152216) (lf 5903633724897170210836)) (node (lf 18143888187405) (lf 794709) (lf 94564711235624) (lf 18143888187405)) (node (lf 1417261) (lf 202317723713584) (lf 8265096207105371308084) (lf 1417261)) (node (lf 104466155454634) (lf 105562444922904) (lf 1053965465624068192) (lf 104466155454634)))) (node (node (node (lf 1597573) (lf 1144019321196232862) (lf 98965375057960) (lf 7010483398720960593928)) (node (lf 10403094675) (lf 53331750395977) (lf 1008911876090232856) (lf 7231979443291280621590)) (node (lf 123708011454623) (lf 6510338081) (lf 963875879145439272) (lf 123708011454623)) (node (lf 62125695672361) (lf 3522861) (lf 1008908577824047162) (lf 62125695672361))) (node (node (lf 13221601413) (lf 8338874188302428700867) (lf 123154631229512) (lf 8781397851398063046664)) (node (lf 117110136348821) (lf 14430134467) (lf 1053958868151468056) (lf 8191291207615796346916)) (node (lf 12013887651) (lf 1859783) (lf 1053958868151468072) (lf 12013887651)) (node (lf 12148170899) (lf 3424613) (lf 1008918473160097864) (lf 12148170899))) (node (node (lf 1663115) (lf 963883583311200390) (lf 116553870016536) (lf 5682272791614206427148)) (node (lf 1677893641) (lf 1761493) (lf 7822284264148849655836) (lf 7305793463174249873470)) (node (lf 3288670247) (lf 1679533) (lf 954857686519414828) (lf 3288670247)) (node (lf 434201) (lf 3449251) (lf 954875278705459276) (lf 434201))) (node (node (lf 1433735) (lf 44535388872717) (lf 954862082686615576) (lf 6125012668180596998164)) (node (lf 87971467575436) (lf 696349) (lf 98960878764072) (lf 87971467575436)) (node (lf 97318390243469) (lf 1666396739890462770) (lf 8265105214304626065460) (lf 97318390243469)) (node (lf 1564735) (lf 116557292929048) (lf 7453115184498247565320) (lf 1564735)))) (node (node (node (lf 1204363) (lf 12953567392) (lf 117656804573224) (lf 6125057697579801018376)) (node (lf 12013723795) (lf 123709085573325) (lf 1144019866924613656) (lf 7674728322658879438870)) (node (lf 123708011454609) (lf 123709957996704) (lf 105560632983592) (lf 123708011454609)) (node (lf 106114751766673) (lf 3391803) (lf 954868679756546112) (lf 106114751766673))) (node (node (lf 1122439) (lf 55531042054213) (lf 1008923973604081750) (lf 7453277314084833198088)) (node (lf 954862087519248530) (lf 14295916741) (lf 123152013983768) (lf 7453277330577507614758)) (node (lf 55528357437477) (lf 130857051930790) (lf 1053965465221333032) (lf 55528357437477)) (node (lf 1387137825643986964) (lf 3359083) (lf 116554944118856) (lf 1387137825643986964))) (node (node (lf 7526974222789667537028) (lf 44535120437257) (lf 7516520472) (lf 6125012663782550487052)) (node (lf 10671595675) (lf 14967005387) (lf 1008892084880998428) (lf 10671595675)) (node (lf 3288670217) (lf 17114718443) (lf 7822257255745224917044) (lf 3288670217)) (node (lf 4362510361) (lf 3408255) (lf 1008922872280514644) (lf 4362510361))) (node (node (lf 1695919) (lf 13758931085) (lf 1053941275965161496) (lf 7010483405318030360596)) (node (lf 10805829783) (lf 15101321423) (lf 1008905279020367912) (lf 10805829783)) (node (lf 11879702699) (lf 15168323762) (lf 9371954894725486215220) (lf 11879702699)) (node (lf 8523341883) (lf 123154631229464) (lf 7010429355525432049672) (lf 8523341883)))) (node (node (node (lf 1597587) (lf 13624713411) (lf 963869285632622644) (lf 7674584199774221926408)) (node (lf 7748434236364146507923) (lf 123159329751184) (lf 6711476248) (lf 6125039693076896153626)) (node (lf 1008911880453062800) (lf 1859747) (lf 123151745351720) (lf 1008911880453062800)) (node (lf 105564995960976) (lf 3547567) (lf 8265096213702441074752) (lf 105564995960976))) (node (node (lf 40134926082057) (lf 116561924366530) (lf 85766739034136) (lf 7305766411889671651336)) (node (lf 86871553228934) (lf 1761367) (lf 810733698323644444) (lf 7305793449980110340134)) (node (lf 99517413499013) (lf 1630363545428901930) (lf 7822230229749414133804) (lf 99517413499013)) (node (lf 99517749035156) (lf 3375473) (lf 1008923970718318664) (lf 99517749035156))) (node (node (lf 1187975) (lf 1663051) (lf 954857684640038936) (lf 7010483400919983849484)) (node (lf 6862900449933387776138) (lf 14899888330) (lf 810742494416699432) (lf 6862900449933387776138)) (node (lf 6862972516324592599178) (lf 17114718383) (lf 918833285130944564) (lf 6862972516324592599178)) (node (lf 1414164371814629418) (lf 9060024344) (lf 1144030862041284692) (lf 1414164371814629418))) (node (node (lf 11879456909) (lf 14966989007) (lf 102259413696536) (lf 5903651740395191353366)) (node (lf 12819095707) (lf 14967038159) (lf 1144013269854748712) (lf 12819095707)) (node (lf 11745452199) (lf 2089087) (lf 918836583665827898) (lf 11745452199)) (node (lf 140200686117039) (lf 837755301926486044) (lf 5903633718300100444168) (lf 140200686117039))))) (node (node (node (node (lf 1138821) (lf 1144019871287689390) (lf 1008892087766876188) (lf 7305586267904576503816)) (node (lf 14027071633) (lf 14966972615) (lf 918839882200645656) (lf 6494001593950499291158)) (node (lf 1318945) (lf 9371954918370892693662) (lf 1144016568389681192) (lf 1318945)) (node (lf 16040583343) (lf 17114710206) (lf 8265060181606887161914) (lf 16040583343))) (node (node (lf 11074084997) (lf 15235342531) (lf 116557292929096) (lf 7305658325498614562824)) (node (lf 117110136283283) (lf 14295916739) (lf 112157702848536) (lf 6494001601647080685604)) (node (lf 11476983971) (lf 1603336999258325028) (lf 112157702848552) (lf 11476983971)) (node (lf 483379) (lf 3514795) (lf 8634085138372831739968) (lf 483379))) (node (node (lf 1155211) (lf 116561924366468) (lf 105557411561496) (lf 8191291192222633558024)) (node (lf 2214797335) (lf 14967038103) (lf 7822230220953321111580) (lf 7674701315354766327856)) (node (lf 11745419427) (lf 1071985919098699946) (lf 1053936877918814252) (lf 11745419427)) (node (lf 4228177943) (lf 3359091) (lf 7517012040) (lf 4228177943))) (node (node (lf 1433739) (lf 44535388921925) (lf 864790088797028376) (lf 7010438369321756573716)) (node (lf 88521223397525) (lf 794701) (lf 1053936877918584872) (lf 88521223397525)) (node (lf 1351106279510458404) (lf 202317723467824) (lf 954862083760619572) (lf 1351106279510458404)) (node (lf 104466155454618) (lf 9060286488) (lf 1144037459111051360) (lf 104466155454618)))) (node (node (node (lf 1204359) (lf 106115691323553) (lf 105562176487464) (lf 7231844327605877866504)) (node (lf 12013707411) (lf 62127843418185) (lf 105559827677208) (lf 7674701301061115166742)) (node (lf 106113677893777) (lf 6510223393) (lf 1008911876090232872) (lf 106113677893777)) (node (lf 62126769446957) (lf 3424565) (lf 1008908578629353530) (lf 62126769446957))) (node (node (lf 11074183301) (lf 1613893) (lf 139647037456456) (lf 6494019600652427411464)) (node (lf 117110136283269) (lf 1728707) (lf 116555749425176) (lf 6494019617145101828134)) (node (lf 15235113123) (lf 1958087) (lf 116555749425192) (lf 15235113123)) (node (lf 12550824099) (lf 3457381) (lf 1053954470104891464) (lf 12550824099))) (node (node (lf 42334217805837) (lf 44535120453701) (lf 123151745089560) (lf 7231799293808627335180)) (node (lf 2214797321) (lf 1843415) (lf 8265006121918684200988) (lf 7674728344649111994430)) (node (lf 2751782921) (lf 15705145516) (lf 1008900881242652716) (lf 2751782921)) (node (lf 532521) (lf 3416479) (lf 1008918473428697164) (lf 532521))) (node (node (lf 1695879) (lf 14027432139) (lf 963869282075574296) (lf 6272586620770541846548)) (node (lf 86321998758028) (lf 630813) (lf 918833285130780712) (lf 86321998758028)) (node (lf 11879686309) (lf 1859795) (lf 1008905279289163828) (lf 11879686309)) (node (lf 4362592315) (lf 117656804573208) (lf 7674476113383164837896) (lf 4362592315)))) (node (node (node (lf 1335435) (lf 106115624206496) (lf 123154362794024) (lf 6493992579054663139336)) (node (lf 14161207443) (lf 123709085556881) (lf 112155286896664) (lf 7674737329858134196246)) (node (lf 1008894837821505680) (lf 7181475939) (lf 1144019866924613672) (lf 1008894837821505680)) (node (lf 864788446912544912) (lf 3440955) (lf 1008911876090298432) (lf 864788446912544912))) (node (node (lf 1237127) (lf 55531042086981) (lf 85764591550488) (lf 7674638242969750470664)) (node (lf 954862087049461892) (lf 14295916693) (lf 1053965465221333016) (lf 7674638259462424887334)) (node (lf 55528894308389) (lf 61030076604459) (lf 123152819290152) (lf 55528894308389)) (node (lf 99517816152213) (lf 3391851) (lf 1053958868151468104) (lf 99517816152213))) (node (node (lf 7527046280383705464964) (lf 1477224663142154308) (lf 139646432772120) (lf 6272586616372495335436)) (node (lf 102814874558611) (lf 14967005339) (lf 7822338307344378200092) (lf 102814874558611)) (node (lf 58827831877675) (lf 16040943823) (lf 8264979113515059462196) (lf 58827831877675)) (node (lf 4362412057) (lf 3473791) (lf 9371954912317672259668) (lf 4362412057))) (node (node (lf 7600842271574581133446) (lf 936861435992506508) (lf 98963563118616) (lf 7305793440084505690132)) (node (lf 12819112095) (lf 17114603743) (lf 98962757812264) (lf 12819112095)) (node (lf 11879702695) (lf 8523800663) (lf 864793387868880954) (lf 11879702695)) (node (lf 106115691405487) (lf 9060515864) (lf 7231790284410349322248) (lf 106115691405487)))) (node (node (node (lf 1597603) (lf 14161584323) (lf 102263910105146) (lf 6272640657369000624136)) (node (lf 1220629) (lf 123159329734800) (lf 128649974579224) (lf 6272613645666841002010)) (node (lf 11208532131) (lf 15772442819) (lf 6711476264) (lf 11208532131)) (node (lf 105564995944592) (lf 3408201) (lf 954868680830386240) (lf 105564995944592))) (node (node (lf 79174032212100) (lf 954875284410613892) (lf 1008892084880637976) (lf 7674701293364533772296)) (node (lf 963857191810515078) (lf 47834326425623) (lf 864776894657396764) (lf 7674728331454972461094)) (node (lf 98967590576290) (lf 1630361895557480490) (lf 8264952087519248678956) (lf 98967590576290)) (node (lf 12148048020) (lf 3408241) (lf 123152013983816) (lf 12148048020))) (node (node (lf 1302673) (lf 13893214411) (lf 1008900880973791256) (lf 7231871351402665394188)) (node (lf 18143888236565) (lf 14899888282) (lf 837764092583575592) (lf 18143888236565)) (node (lf 8633859947400709554314) (lf 1144045712696787118) (lf 1008905279020531764) (lf 8633859947400709554314)) (node (lf 1414164371814629402) (lf 9328459800) (lf 1053965465221365856) (lf 1414164371814629402))) (node (node (lf 10805715081) (lf 16040730831) (lf 954865381221548056) (lf 7010483406417541988374)) (node (lf 14966579355) (lf 17114587351) (lf 864793387331960872) (lf 14966579355)) (node (lf 12819226795) (lf 1720444884563640414) (lf 954865381221662778) (lf 12819226795)) (node (lf 140200686117023) (lf 85770967253020) (lf 6124994647185017716744) (lf 140200686117023))))) (node (node (node (node (lf 1204357) (lf 1144019871287689374) (lf 85771235917852) (lf 7674521149379438624776)) (node (lf 14027202705) (lf 16040845519) (lf 954868679756480536) (lf 7674593214670058078230)) (node (lf 106113677910173) (lf 1843297) (lf 105557948629032) (lf 106113677910173)) (node (lf 1450033) (lf 17114579134) (lf 8265096210403906191418) (lf 1450033))) (node (node (lf 10000375941) (lf 14161633475) (lf 117656804573256) (lf 7453232278088559411208)) (node (lf 99516339626117) (lf 14295916691) (lf 1008922871206674456) (lf 7674593222366639472676)) (node (lf 12013854883) (lf 195719848296484) (lf 1008922871206674472) (lf 12013854883)) (node (lf 12550840499) (lf 3375461) (lf 1008911877164236864) (lf 12550840499))) (node (node (lf 1269899) (lf 1630279) (lf 4832165912) (lf 6272559594774731063308)) (node (lf 1677910025) (lf 14430036119) (lf 8264952078723155656732) (lf 7674728336952530599984)) (node (lf 95668720124038) (lf 1925325) (lf 1144008871808401452) (lf 95668720124038)) (node (lf 532533) (lf 3391859) (lf 8265096220299510841420) (lf 532533))) (node (node (lf 1695883) (lf 44535388921869) (lf 98960878764056) (lf 7231799298206673846292)) (node (lf 88521223348365) (lf 794653) (lf 837768490630152232) (lf 88521223348365)) (node (lf 97318390292645) (lf 974947) (lf 954862084565925940) (lf 97318390292645)) (node (lf 104466155389082) (lf 9328721944) (lf 139646433362020) (lf 104466155389082)))) (node (node (node (lf 1335431) (lf 106115624206496) (lf 105562444922920) (lf 7305631303900850290696)) (node (lf 14161191059) (lf 62128917192781) (lf 1053947873035026456) (lf 7305793441184017317910)) (node (lf 123705863938193) (lf 15101321377) (lf 105559827677224) (lf 123705863938193)) (node (lf 62126769446953) (lf 3522869) (lf 102262098395194) (lf 62126769446953))) (node (node (lf 13221666949) (lf 46734412161093) (lf 963882479772155980) (lf 7231916385199915925512)) (node (lf 810733704834072708) (lf 1728659) (lf 1144030862041055256) (lf 7010555472807673069606)) (node (lf 1351717) (lf 1958055) (lf 1144030862041055272) (lf 1351717)) (node (lf 12550824083) (lf 3506533) (lf 112157702848584) (lf 12550824083))) (node (node (lf 112710479126669) (lf 40136939708425) (lf 6711214104) (lf 7453160222693544607756)) (node (lf 1269787) (lf 1843413) (lf 918820090991411228) (lf 7674737351848366751806)) (node (lf 3288670245) (lf 1957999) (lf 1008900882047959084) (lf 3288670245)) (node (lf 532505) (lf 3359103) (lf 1008922871475208276) (lf 532505))) (node (node (lf 1433759) (lf 13758980293) (lf 1008905279020367896) (lf 7010456383720266088468)) (node (lf 87971467526284) (lf 1826911) (lf 954862082686615592) (lf 87971467526284)) (node (lf 11879686285) (lf 1859763) (lf 8634085131775761973300) (lf 11879686285)) (node (lf 69823350956091) (lf 117657073008664) (lf 5534689829625983565832) (lf 69823350956091)))) (node (node (node (lf 1597579) (lf 12953452704) (lf 9060614184) (lf 7231862342004387381256)) (node (lf 12013756563) (lf 123159329751244) (lf 116553870278680) (lf 7674755344256643710998)) (node (lf 1008911880453079196) (lf 1925347) (lf 112155286896680) (lf 1008911880453079196)) (node (lf 105564995961004) (lf 3473723) (lf 7822338327135587500096) (lf 105564995961004))) (node (node (lf 1368199) (lf 117111747289283) (lf 810733698323546136) (lf 8781442887394336833544)) (node (lf 954862087519248516) (lf 14295802005) (lf 123152819290136) (lf 8781442903887011250214)) (node (lf 55528894341157) (lf 1630363545429098570) (lf 1144037459110920232) (lf 55528894341157)) (node (lf 12148162724) (lf 3441003) (lf 116555749425224) (lf 12148162724))) (node (node (lf 7527046286980775231620) (lf 1477220814650114056) (lf 810742494416699416) (lf 7010456379322219577356)) (node (lf 12550643867) (lf 14966939803) (lf 8265060165114212745244) (lf 12550643867)) (node (lf 129205167038635) (lf 16040943791) (lf 864790089333997620) (lf 129205167038635)) (node (lf 1531963) (lf 3539327) (lf 116555749556308) (lf 1531963))) (node (node (lf 9731940489) (lf 14027448523) (lf 1144013269854748696) (lf 7674728321559367811092)) (node (lf 14966595743) (lf 15101321375) (lf 1053941275965161512) (lf 14966595743)) (node (lf 12819243183) (lf 1040503) (lf 7822284280641524072506) (lf 12819243183)) (node (lf 106115691405471) (lf 9060614168) (lf 7305577260705321746440) (lf 106115691405471)))) (node (node (node (lf 7158066364012550996100) (lf 15235326147) (lf 954865384912748602) (lf 6494001586253917896712)) (node (lf 46732801155093) (lf 5839167571) (lf 7516782616) (lf 7010483408616565243930)) (node (lf 11476967587) (lf 15772442787) (lf 954875276826345512) (lf 11476967587)) (node (lf 1466419) (lf 3490121) (lf 8634031095177303195712) (lf 1466419))) (node (node (lf 79174032212100) (lf 112163408068740) (lf 94560953106456) (lf 7453367386077380771848)) (node (lf 117657878806662) (lf 12618104422856248672278) (lf 85766739132444) (lf 7674737338654227218470)) (node (lf 94569074278532) (lf 16040943819) (lf 7822284272944942678060) (lf 94569074278532)) (node (lf 516135) (lf 3441009) (lf 1053965465221333064) (lf 516135))) (node (node (lf 1433745) (lf 13758980291) (lf 94564711235608) (lf 7674728317161321299980)) (node (lf 18143888236557) (lf 14899822746) (lf 954857684640038952) (lf 18143888236557)) (node (lf 8633913990596238000266) (lf 62129856716849) (lf 7822338320538517733428) (lf 8633913990596238000266)) (node (lf 105015911276715) (lf 98965106622488) (lf 123152819322976) (lf 105015911276715))) (node (node (lf 11879456905) (lf 13893198023) (lf 1008908577555300376) (lf 7231844335302459260950)) (node (lf 12819095703) (lf 14967038111) (lf 954865381221548072) (lf 12819095703)) (node (lf 16040452267) (lf 1720444884563640382) (lf 1008908577555415098) (lf 16040452267)) (node (lf 140200551866543) (lf 85771235688476) (lf 6493929528659879837704) (lf 140200551866543))))) (node (node (node (node (lf 1335429) (lf 1144019871287591070) (lf 98965106622504) (lf 6125039683181291503624)) (node (lf 10134659219) (lf 1712209) (lf 963875879145439256) (lf 7674638250666331865110)) (node (lf 123705863954589) (lf 6510338129) (lf 954868679756480552) (lf 123705863954589)) (node (lf 35737416605737) (lf 140203706269886) (lf 954865383100809274) (lf 35737416605737))) (node (node (lf 11074117765) (lf 15235375299) (lf 117657073008712) (lf 7674593206973476683784)) (node (lf 117108525670533) (lf 1761491) (lf 116554944118808) (lf 7674728330355460833316)) (node (lf 15235080355) (lf 1958115) (lf 116554944118824) (lf 15235080355)) (node (lf 12148170915) (lf 3391845) (lf 954875276826345544) (lf 12148170915))) (node (node (lf 1400971) (lf 14430036163) (lf 112155286634520) (lf 7010429357724455305228)) (node (lf 2214797333) (lf 999917328870719638) (lf 864776895194464284) (lf 7674737344151785357360)) (node (lf 2751782949) (lf 1925293) (lf 8265096202707324796972) (lf 2751782949)) (node (lf 434217) (lf 3539315) (lf 954875277900152908) (lf 434217))) (node (node (lf 1302663) (lf 42336231399437) (lf 918833285130780696) (lf 7674521155976508391444)) (node (lf 87971467575444) (lf 696397) (lf 864790088797028392) (lf 87971467575444)) (node (lf 11611234469) (lf 974899) (lf 9371900851529957670964) (lf 11611234469)) (node (lf 102816283967642) (lf 112159246352408) (lf 7231754255613330292744) (lf 102816283967642)))) (node (node (node (lf 1597575) (lf 12953567408) (lf 9060286504) (lf 7674566185375712411656)) (node (lf 10403111059) (lf 62128917192777) (lf 105560632983576) (lf 7453367393773962166294)) (node (lf 123708011454621) (lf 15101206689) (lf 1053947873035026472) (lf 123708011454621)) (node (lf 106114751783085) (lf 3359035) (lf 918839882200711232) (lf 106114751783085))) (node (node (lf 13221798021) (lf 55530505183301) (lf 963886877818667092) (lf 7305703361494888349704)) (node (lf 954848892909928580) (lf 1531270608053633044) (lf 1008923970718318616) (lf 7231916401692590342182)) (node (lf 29140078370853) (lf 1630375) (lf 123152013983784) (lf 29140078370853)) (node (lf 837768498751226002) (lf 3539301) (lf 1008922871206674504) (lf 837768498751226002))) (node (node (lf 112710479093893) (lf 44535120453641) (lf 128649974317080) (lf 7674521151578461880332)) (node (lf 87421711769747) (lf 15034138836) (lf 954848888547246108) (lf 87421711769747)) (node (lf 2751766537) (lf 69826572574827) (lf 9371954890327439704108) (lf 2751766537)) (node (lf 335897) (lf 3383707) (lf 8634085149367948017748) (lf 335897))) (node (node (lf 1695903) (lf 13758980237) (lf 98962757812248) (lf 6272613642368306118676)) (node (lf 10805829787) (lf 69825498701911) (lf 963869282075574312) (lf 10805829787)) (node (lf 792728653582860428) (lf 1728691) (lf 1008905280094470196) (lf 792728653582860428)) (node (lf 8523358271) (lf 123154362794008) (lf 5903624711100845686792) (lf 8523358271)))) (node (node (node (lf 1335443) (lf 13356277955) (lf 963864887586111532) (lf 7305649318299359805448)) (node (lf 14161240211) (lf 114912791199888) (lf 123151745351704) (lf 8191291199919214952470)) (node (lf 1008911880453079184) (lf 1859779) (lf 116553870278696) (lf 1008911880453079184)) (node (lf 97318457409680) (lf 3522875) (lf 8265060184905422045248) (lf 97318457409680))) (node (node (lf 1630343) (lf 117111747289221) (lf 864776894657298456) (lf 7231979435594699227144)) (node (lf 5838675991) (lf 117112082825364) (lf 7517011992) (lf 7674701309857208188966)) (node (lf 99517413499043) (lf 1630363545429098538) (lf 128649974808616) (lf 99517413499043)) (node (lf 12148162708) (lf 3457387) (lf 1144030862041055304) (lf 12148162708))) (node (node (lf 1187979) (lf 1477224663142137864) (lf 864785690750451736) (lf 6272613637970259607564)) (node (lf 12550627475) (lf 14161633435) (lf 8265096193911231774748) (lf 12550627475)) (node (lf 129205167022243) (lf 17114718415) (lf 7527136372163099492404) (lf 129205167022243)) (node (lf 34638576050203) (lf 85771235328024) (lf 1053958868554301524) (lf 34638576050203))) (node (node (lf 10805715085) (lf 14027448519) (lf 864793387331960856) (lf 7674737328758622568468)) (node (lf 10671579287) (lf 140202833862863) (lf 98963563118632) (lf 10671579287)) (node (lf 16040468655) (lf 974935) (lf 8265006138411358617658) (lf 16040468655)) (node (lf 140200686117051) (lf 139647037456408) (lf 7674512142180183867400) (lf 140200686117051)))) (node (node (node (lf 9463472261) (lf 13624729795) (lf 1008908580441292858) (lf 7010510420318724866056)) (node (lf 99516339626131) (lf 14430150867) (lf 954875276826345496) (lf 7674584212968361459744)) (node (lf 12013838499) (lf 195719848542276) (lf 1008918473160097832) (lf 12013838499)) (node (lf 434227) (lf 3473749) (lf 954868681635692608) (lf 434227))) (node (node (lf 9195012228) (lf 116561454579844) (lf 98959536488472) (lf 7674728314962298044424)) (node (lf 117658348609670) (lf 14430134471) (lf 954848888546983964) (lf 8191291208715307974694)) (node (lf 810742502000967812) (lf 15772246187) (lf 8265006130714777223212) (lf 810742502000967812)) (node (lf 516119) (lf 3482023) (lf 123152819290184) (lf 516119))) (node (node (lf 1695889) (lf 8634004080183119200394) (lf 94565516541976) (lf 5682272796012252938260)) (node (lf 15944730714125) (lf 14094516378) (lf 1008900880973791272) (lf 15944730714125)) (node (lf 8633913991695749628042) (lf 202317723713616) (lf 8265060178308352278580) (lf 8633913991695749628042)) (node (lf 105015911276699) (lf 105562176487448) (lf 1144037459110953056) (lf 105015911276699))) (node (node (lf 14026940553) (lf 14966972619) (lf 1144016568389681176) (lf 7305631311597431685142)) (node (lf 14966579351) (lf 17114587343) (lf 1008908577555300392) (lf 14966579351)) (node (lf 12819226791) (lf 140203773386943) (lf 1144016568389795898) (lf 12819226791)) (node (lf 140200551866527) (lf 954848892238331932) (lf 7010438362724686807048) (lf 140200551866527))))))
set_option maxRecDepth 524288 in
private def p12509 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x107401b80350066031434286910d26052c20243e984c201ac0338059006a00c41ec829907d20b24181864302961afa130c06b00b2105c14c83dd07e6106413043f380ce01640078001022602a40dd81b706de04ec15b8349047909861ee806b00b200dc01a8033001e000400683e30802100c1bf833107ea0fcc1b68261036a0f9c1a4813c880f0f6405b841087bb101c1ec81c707b9101e0e481cf080d107601a80330062107220bc06b00b200d4019803105320fa420b841d8c0a07043134417806a00cc06284170d091066019803108321814061860e8833032c062868087d30fbc17083e8882f00dc0198031001e00040e086050d26052c11f8691080b09342074403806a100c0df81c10d6d100e01a80330d0a06f43454401806a00cc11386bf03821a5a113c06b00b20a62093c127028902b6154822706e1022e0458007034e02b21ffc11107fd0d061408341044e097a1ffc29306210ff611883f986260c7a1f6c0e901ce009402943d7869e0c4c39a8334877b0c4c1d283b106690986130822f05160ef411e829707d90ef6130822f051608f414b869083af0e641de403b80760f5c20f832107f20ba40eb43d785c2075e0e1841c81b70ccc35a403b83ae0c8432c80db0596100402b80150022000c20282cd07fe02bc1eb83fd007608fc05b82310cca032430040db8cae0c841668011000602bc32c806300c2012402280dd05ba082418680da83af1c440eb43ed83821aea11dc6bb03821a420ebc65f03ae08ec21882e1085d08ee0218045059203ac05483ed039210620ebc1c30476075c201423b8cbe195c32c8043002a000c3888417085e109c328842d009608b411d864b0382196a327c6690c9e098c325466984ca099c348465f8572070c167465780c6194e00981448ca3019402b804900860054001823f053209ca323c197042919160f886c083af0b841ff40e1869a07a41c140db81b6191c0eb80e08643010c022865081c3010c02280e10c8d037e189832081bb012402282f305b9036e023865301b6037406f866e81b7194c02180470c8a036c32b4651821e03a2324c31302a60cda19cc1530671070e024804505420b7a070c6510386197c33c80e10c910c9e19383708ca3010c02286990cd203843284655876e0e52329c043008e0114329869b01c219aa323c043008a191c32a46598022018405c46478c8e19c406f86588cab195434e471180920114388466d8086011407446558cda038432a464781b60374323412b8a4e14741178516825304a409583708e970dc409581e68e9303cc0394747810203d4039416582e2059408e81588e8b0a9c3934743805e0f223a0c05d022d1cfe023817b00e505b60b6819b80f2014a0cac19b00ba0652360c153069e1b0239ec17504111cee15382da816b022406c40b1816a00140584739869e0df239bc17b040d1cd618f873387320ed2121c349047308e400482428e6304b40dd472f834a079a396c2a1056d1cae0d281b68e53043c108472781aa0b6a392c0a7056d1c8e15082d88e430c4438fc10d020e01ca38ec1a503c10c7605481ba81df022407780e301b104ee09d813d034e06da04bc0d9012e0b62111c19700e20a5a08cc31d02310886111822106e1008603e80208e37001401d470b82ee065a36dc10104010f1e08083c6879f02bc05a808b03690f2610d823e878f060c36d43bf803608f21d4c6dd02790da61cb8368874708040c18380843b03f437b421b843a086c1b84021804200ea1ccc3c907510e5e1cc8396871b0e641c6438987320e221cec3a307390ede1df83b687570efc1d543c3879e0f0a1d8c3cf07610da61e3836887870f0c1b446e5806a1c2a1e6c04707991b5e02386e484ef00dc13b405580860152029c04300a5051601a814484bf012412f415f808e057a0acc04702b1056e023815a84fb011c36b415d808e057205cc033017102fe01980be808300c402040518086014205ec033017902ee01980ba81b3011406c4249806e092210fc21f04f91c6607886f780661bda08cc31b0039008e01181188e2f0c3c14c471581ea0c34089471386061c4615382de8c6305240a58630807b008c01e470f810a09e403943cb808e05c403943c587960f141b4470d806603fc16180ba8327016c0c9429b806a0a6a1c8c3cb07211c2e0b98144853705cc14d42138342076a03ac10f0425007e00f807500751c260d1870783e2076a382c27b00e51c0e010803e8e03008c01f438f879e0e3a37fc06f04111b5636a83a48dfb043c10a46fb8042046237cc451069e114a37bc08701710ece087831082830f441e583b2827704ec00381408deb017410446f3806a05fc14dc11b0289081614d837c840708140368202824f049409383708de30a3c1b146ef8dba0072376c02b02791bae0f181e50356056a1c5c3c907151ba6026810d01d11b9e085804d01d11b960bd8158879b05e40ad437b86f60a6e1af83cd079e0ee214ac29500be0a6a08fc11f023a079a371c1e303ce011c08e817b02b500fe018803e8dc3017c03781128dbf06940da46dd823e04841b8427d806e09f412446db850a01ca08cc07b007700c401d41158232016c08a46d984f20a6201ec03100fa00f213bc27704911b5e0918158874f0f2c1d346d5879e0f32369c2a3054a0072368c18b06c51b3e0d181eb03b1) (ReplayFast.packedGroup 6 0x58a29fc0490ad914b6170852c8a7b14f4170853e82e305c40ac419382a6076207bc06d0325023e07b808f017115b610c801c819f02a415b836f036d026606780e701e20262285c50705c2142a2b4c6330d8a0934363456181a20b6a2abc21709cd140e28181eb0a25024e049837089f7027c00e44e7834e06a400e44d783de07c427d43f987f21ad20d5c1ab091111fe0f5847e885b1a5c27381cd087d0fe607a80e687a31c9c307837b8556097a19ac34f06f502ce1e883a707f1004600880b285271a44300824f0d1906b602e805b040d034e02782cd01a50576189833481a7034c0ae81a5035a0dbc02780d50e4e0b7c178875e8167000c05986ce85230bcc393415d809e0dbc06a872705be09bc18680e882b70e9c32840d381a60354371815b036a1cda069c15d01a603540f181f303ea1d3c02780d502b61ba4006807304b60bc430740d381a6013c06a855706c2041c3b541fd85260a44039415d809e1d3c06a82f303c6056c335860f03fa00340ae86e90eba01ca1e6c2e10b350f161b88303862e10b217ec0d503c50be611a82b684ff0b8429c41e58cbe0c0a029c233046216b2027c04f00a603543b1856b03a307242584053809e014c3b4868b0ad906ae0e7850a81a7005c069405381aa06ac3ac87110e8a0a9c3a582ed05f20bf438981a5035a09840298745054e03543a581ad034a1d6417e871109ae017416481170ed506ae06a81ab0d3609fa0d5c1ab009e1a720d5c0d503a20a842f981c305be0bb436082610e96029c0d5825d0695074606a8313009e07443b485610ad21cd4236872706ee02dc14e819d05da0f141d082bc83a316640e684a4809f013c0f2804f03a2035413fc27f06d60dbc3a781e303ce056c00683cd03ea03541a586e70e7e096c30783c705060cc22b3c2e10acd0f2e1ce83ac83cb1da406a87110e8a0a9c17682f905fa0b7c3a58261035a014e02986e700e607cc1e581e480a7014c12f46d58daa037a360c0e70d6a01b407986ea87a70f4c1814697838a1b02181c313066d013e0e880d5009e0c0c3a282a705f20b7c3a5825f034a06b4029c00900a60b24059430384fe0dbc1508696809f03540e883030e221d1415382fd05da0b7c130825d0e9606ac02784d70e8203a23a5c74b02b50c0e06a81d106060dbc0ad80070dc60ab415086df0ead16c617085b084ff035439382df0eaa09fa34bc0d50dc61b7c39a456185421582181c0d505be1c9c12d87550605155e06a81a50bde1d3c1b0869701e60b7413780e883a3155c0e8476d826210fa330c1d706c507fe03d80ec83a3074406a876d054217cc0e182df0cc20bb4180825d04c21ad40d580a903fd1db63ac82ce8ecb073c23144d587060a141c241ff8eba1d3c0ad81e703c6001c006801702f604a40ff8073054213523aec2ff04b60b7239ac75d02b505f60fe838302fa1c720e8c1d10aaf035434d41d185c61cd42ab876503a21db22abc2e30e6a155c0e684668ecb0724241473585c20b8c0d287650152035439a476d838a119a39bc007002e1cda3b5c0e701d20094059476981aa1d8a3b3c09301791d9628e859503a6127a3b1c1a50dc61b7a2b0c0d50ac11d8614682890b691d7e12f80090e6f02cc029436183ce1cdc0f1418b83160d823aec007002e1d5a2b0c36f055a056c00387568abb0b84171855c8abf1584173855e8d3707dc34d405381ce03ac03b80528eb7169c17185ae8eb30bec3a2475781661cd23aac0610d2d09fe13f83028ea70a3c2324751835607823a7c0450026056a337c27f0cdd1d360d280a9036d1cd635a81e30e6703cc073472582da0852368c045008e0792069c0d302b506ae0d581ad00391b3e022804301d51b060e481c708851a6e0f280470d351afe0fb82108d6f0a3c36846b581ce03ac03b81168d3b07140e484888d3707dc37581e502fa0e0a34cc1f707091a5e03681010dd51a2e0e484b28d0b04d409984de82b7079c0f1817b02b50c8e1c5839903620c8c115809b056d19e6150802f00560ada339c1c70a5105762fa815d0cdf0a041c0466b83fe0e12334c2e50ac1131617084c489ab013426a44d7840e1baa26ac0b301d5134e26a866909a60b8c26b466985ca0bac2e244d585ce0b8417484d481af0ab406b82da84eb09d412f466580de081a330c2370e49197e1da839907f1196e154801c8caf0a041ad465187760d7a325c08503310cee189833b07f9190e017823e87970f2c107433b8e660cea320c24906610f4e1db83d306f909f607880ba844b05e413e415d84be006c112872702b9183e06a82dc8beb035416d836f03cd17ce06a84308bdf06940f145ed85f61cea2f5c23304621452218c2a105b510be07d80b4885b0c6400e442783ce08221e6c1230799107e03d804084db00cc20f824d049e1a42007c00f000209b411e441f806600c43008417849618121f9c1530d9d0fa61b782c687c70ad420042678c82099c2f543d983960f62130c3e904c20fcc1f14415806e105412782510ce5105601b80310bea092c2f9440f806600c420b43e987d2073c20943e984c2073c1f44401801e000411f43f387de0a3c1fa43e9881e0a3c20a426184c20fa41f98400882f100c20b80c7083b030c2f644178066100c01884058bf203042f7440381960324062866087e701ac03383030592003c0008227047e)) (q (ReplayFast.packedGroup 6 0xf3c2fb810f0e521cf4198837f05e20c42006c31f07ba002c0da826105da003410883e903760b3c0548095086100361ee800b036a098417683e90376019c02c83e3059e033c089400b8016003c165800c801f002c007826105da0b3c01b80330825003e164800d87d6073c208400b80d20c7c1ee800d0572019c02c82cd07de0984113800b0e5602a408980310d7e1092005c00d059a098417683dd0016033c00787228017098417680670016184a034c31f07ba003415c806700160b341f7826105da0fdc1c281f70e4610c400780cf01b10036035800d00d2108c1ef831e80d70ae4167400d88020ae403580590002003409e865d04da101c034826d063e002c000810f015e193c20a83490c1603041fa828b07cd0f7e08783fa85bf093435d4031881e0ad41ef803700621064136824b04a20b7a1fdc2e907f509b601b8033006209b414986010d25184e06c84308bef0c7c00580010dfa02ba20ac0370062105433b8675049a17da305c60b006a00c4359814b0c650f661ec81b880d30c7c03480590c251a5639e82108c27184c10a464f80d20164309c16b032d0fa601b803307d1182e01a8031097f054425f41e582a60792300c2510c050f661b782b685fb069417e431f863e07341ec44bf8292189a205c1490c250f7e0198031078712fc30080c30c150c7e20581cf07bd05ee0fb86d1063d04a60bd8128877f01c43264389877e0f0a0b1c38902c519361c08208866f193c19b864d04d21a52325c64b00e2172233cc0c5018217c20efc663019217fa04ac0f903be0252178c0850e1609ec32e42eb85d60b9c26740f785e20b72078c0fd01e2084407b428587060a141c245c9810a0a62265c0f301d5129625282e905c2132a1a0c34105b104a61b781288107020c33c425d838e172207dc25d01f51a3e120831e86b70dfc1ad402581ca009227ac02b0ddd11c623881cf09e919e613d84768cb70a8433c83a8847f00b411f41178102045a31fc1a1036118f638683848aaf155c1c245c983961d92289c513039e1242029c0530b6a08bc2e442c3858603fa17bc2f70bd70d5c1c045578422083c14283828a4300dc2ab42658c7e099431e43378c9e1a3a095c3370256148228dc1cf0396120200bc2210491001e0038017015d0e8e0bf86da825704ac19b822d0a350cde2f5812a81d70e8c1c2408d8056009c0754077811a196a028c3370caa0762012c077004a014234ec1a901791a1e00b800502791a1611b82b68ccf1a1433380c90c091a1606080c50bed19f60a9875688ff0d141a4804e88ef060c3a441ef88fe07bc0f884768cbb0d2414b4629810609ec38b415f810a05dc38241298252057a05dc06f00b60a62049c0bb0122024a03ec03100fa01ca30dc0f1017d183601580ae89ab0afc1b8447f88fe124225fc0cb018a19f220ec1e701f20782202c2e105ca12fa04ac09501b1100e201841d0809132605486ce8403018c030803b040112be30d83330c5108fe15a823e8483011c022872e802b005400181c304810b7e061860c81f7006415582df01f60b62252c59905ca132222dc2fb0701055636f872b0056055221dc2e108d910be174843487e30b9c23343c389e215ac098853a877f1a142a5812f0a5d055e36a873882ab05540ab813c863f07dc26a838507061ad435f42bb84360cc20a2c17f0de604960a281250369095e09880de843705fc093417d85be10bc16c413f83d20762025c13f08da012c1a4845b068a12cc25a84b107e20fbc22581310312037c1d7838902c611f4027817d0436072c244421b8d7e07dc34c86e10e8e083a025c04b09420b9c252404b89421a74025821b005a00bc09f81bb08d9086e025805509420a5411e8019043612d424b828b04560ad416484af063e02f43988377033a12c419283a5075a0e7412982570376112c09e816b068e12cc18983c305760544343431f88da04fe0e3844a80ab001c1df404b89620adc02583190dba0dc40d3846d027e015409a845a80970adc258804b027f0d1c2598313094212d424b8295045e0a2c18f83ad073a112c381825304ae09140a7815100aa05ac2b4404b856e12c422d804b0152029c236813f026a015625084b5092e0a54117828b0d4d012e22d84a1096a10ec0258497052a08bc145865d004a015234ec2e705421292142c2850d391d8e1a883808ebf053c0a886618cc20c923abc1f1034607621adc28506b51d56044808d05b51d3e34d8384863f08bc18f46538ca601ca1adc18306b51d2e09481588daf04a436b474580b601bc14b474181b200143a040fb81f6036207fc0ff017d10760638103080610723a0c019047906be00d8019035e086a0bcc46d08d60bbc23a4123824605e40a2473f85e60b6a39bc08701790d7e04782c682b70d3c0ad80de83af0a2c117835f03ae0c7a215c11b0289109621282ef08550fde1fb82ef07d5104e15382c687df104c0e783ee84fb021c13e47358322063c039472787021c4e0c183848e230bcc1c046eb810a0852371c1a9036d1b1e088869a84b7096c16c46c5812e0b72360c69b07060e1410886b5841e1a760bb87468d3707ec0fc80728d230bcc188468d80da01bc1ad466b808a012416f465f821e03b22d4c75b05c20b9c2d44651821608522f9c2a9045116b617184ea8b370b8c225456d8bde03cc1b0416382a6) (ReplayFast.packedGroup 6 0x92c31143338c6218d4199862a8507019414144fb8de604ec01d800905060fac3204283898e0d5c1c08283057513d60a582df85be094412786b885bf0b7c35e40db8d56036c35844af895e1892274c1b509cf0dbc16d4235818608d2017c251049a1a4a016c02d005e06ea268c267041d08d60e08606844702141114205869e081200ec2b5046a0072267c7030e0206ea266c07100be1b84323408b85361b940da808b0375132e12081a50e560ace18b82b2863308441c2820f01021c5218bc36d062e0c62263c0710dfd0d6e1ad82ba877f1b6414c8629077d0ace159837086ab0854108873d02ea0d52262c01901b100c63ac80308987130c2ca82e30b31130e17082e70b2d130629c82e10a7512f6171858089031544170855288f308ac396447787f20dc200ec01d036d07fe0278584803f010400f870303fd10e637981230e3910c618e80a9046e033a214c2e70905080601485b683ef0bf42c34099817a02fc0488098803b0dbc00e41dd83ee080207bc3f501ed04a60ee812887c71b441f144238b460b842ce436986da108c1b4440186da0dbc114865706610fe61b784010e7d0d5e1ab800086330c641fc44258a9a17842f1867d0b15108e1238330803b069c00e868506d1106e179869109960e12152c05b05490a7e14f852505c6147220cc5d70bb2152433e8586882b0f640cdc1690335104e13c83cd84f6193205ac3cd0b41025604a80f9016a06da208c55d0abd0406078821102020b1a207c1b5037602941b4400f86d2003c0db440785d21212202c1b5036e1a1c30643f7834e0fda1f4c3e9080a1492200c2f3012a0e121fdc36907f300740db43ed81a20bcc07542098d1a08221f4c2e905c213021b5c5d505c217721a0c36b05e60d0438843d9804e00ac0764285850a19a426143d185c216d21aac05b032d0d4e29982e10a550cfe22282630a290bd617a8310866f006c15bc00902790a9608280d107d90a8e3968741086105f6150817c853f0b84173851e803b02ac00e428585d2131200ec0a3003909f617085d484e30d641ab807284df0b8c17085c680b301642d3426781e61bd4089403586a60d540394029806a00a4166826705ca09a624b81cf0a31099e21c81cf0979029e14f83c480d70adc1ec82a5054604e409b801c805301ac0bd8035005202a401bc0a1039e00da014c029006a029c07680e704e209bc15b82d30e45070e1058284814f00d41e8806a814313a40e48444806f071c2324029806a01ac01480370cda029c05082b3038603a410a821103f2099c16a837f05fe019c1a5874b00660d0a133c381067e1c8c0c8833d0695070e01a8029006e029c392806a806f01ac0878295006a0b24014827d0df6009408580a9056a070c1fd80010cde00dc131c337018a002e005826704c609a42f4402980d600d415082b707a203b4014872487a31b3c085833f05fe000219fc3e90cde1c8a100c20107a1071604286fc82c70f7437e406b806a01ac0b184810e9a10020b1c06b02c611fc1fc81c5067d0fe6035874d006901ae03583f9090210060e4855487f7125c171849287f301ac0e281cd08c9058e166803480d700d405482cd02c60fe4169806b07f6100417181cd092510060e6849682c70e140b180ea87f7163c1718592867f156c171855885f303f41634237805e04ea0b1c0f90e6501ae05482b709920be411b8369036d00d619f806b006a16bc3ad847f02c50fde00381b8867f00d403583f708fe0cfa1fbc5a9006b01ac01a83f585e61a62000c0010d8105ee000817a87df000427a428580020a12041c001010501de00080768607000418143c580020f121f5c00108ed0fa6000874e87cf000434743e380021d421efc0010ca50f76000873487a3000434d43c780021b1a1bdc0010a7d0da600084e683fb00040fe435f80021d1a18fc0010e3d0bc600083c684c300043874073800201ca00ec0010039046600086d2806b046401a806b063e0bec130403585e201ac01a847f0b5100d6035835f05e600d21afc2fb05e6183c33783d085f70d241a280d284cb0bcc39f837b05b90986173858e80d7098403580f704ca0b3a0b1c2e5099d01ae035811982321642035c00104c201ac1a280f70692058c17085bb085215042de85570626054c0f48265034616e40ec829d06ee0da2132c2a705f6116c2f6832b06bd03de06e80f680d70994035833f85d20b84268406b84ca01ac01882e10b7100c615382fb006101ae035826584ca0bc418fc2e9098d0bc617481cd0871099613082f30e4e0004179838501ba0992175c15300a10996075806f01f21c8413582dc84c316a41308265092a073c28b426d8cde1b12132c2f3070a07ec06e871105d20b9c266815f80020ecc0af86fc84c316a417980dd0e4e09942d3826105d50996179872701ba0ba417384cd04c303ac000806f0e8a1c82113c00105ee1d3a112c1510c41058e2bd841b044a0b9c2bc816301ef00041798727070a0ffc0fd874f03fa19bc07b83b3012d089623c81cd0ae5058e170857c8233073424a406981be058c1d740678002155c0fd86c10e6a194202cc7610b5d00de0e48558806b183c19f85f48067000408c40318ac203aa007c001014a13ea006c315068e0d0c1128330801709942f34001800200d401b8067063e002c00683dd037606d436f82cd06da))) (q (q (ReplayFast.packedGroup 6 0x29409e82a70db9002e07880fb0536000c1b681a7036604f402f8237004e05dc0b2827302e60b1419f8059033609a4131800b07a204243af849882e703ec02f81b3046e069c09e802704e60a6c1b68177048a04b40c28003058a05f400a839b073a0e9c1e0832502e61bc41b5416581e20a6c1b681a5036603ec02f8237034e04f4013817704b209140b2819d025a0614067800306560b0416280ed08b61cec10580cd02ea08041a285a88337066c28a4201841208141e882010a8607fc2a2420185c208042d986450af508162de85bf0b8207fe1a783bc80b304ac02c819b046616ec2e18499051a199a0cdc1cf0925016602c8667092905d603c834502ea063c1b5819b051e08ea0c7c325074a0eb41c7839d04a609540cb828f031e07dc19d83d702b2054c2a7415982b213fa0fbc531007212ca0cbc42505c210620bac19702ea066c0f3c28f0cce0b84253419b8b12176c2a586450bbd05d613e8174832f08c40c78197051e199c254845900d211ea0cbc5d703ee01a42a4418f83fe151c03485ce80f305f400a839b073a0e9c1c883c1064a01e437885e50e12163203cc5890e0e177a00ac25304aa005401c807882fb014c13785cd045a172a029c05302e208bc118828f0cce127a0bbc0cf06621c2c08580ec81f710c406740f1819e06d41b781bb014a009420786df000603ec1b4824701e105d62ee82310ba105ce13984b104c6172a0b8c22f04621712067c0cf0596000a0b6c6950429033e0b680030692033a0acc1cf08f9033e164840506de0db40d481a502b20c640fd80b9068a033c160832b070105660ac84d106a9036e16f80da80bf017c2e4416d80060b24269415f852a057c09481cf002904a6094814f02961a920afc295025601e436581bd0d75056629d835481e305dc02f870b01e2020437b821106aa0dfc16341298c32051c313410186060cc2078c0f102020d7c16341198e321b8c05c4113896e08c425540fb82e6049a02fc07100be065a074c32909a9039e07380fb049a094436640e78d9618dc12786c8819f0d6c163408b86ea081203cc07905120a3c29140798a660a2c28f4055804611da001c00300aa022c167810f0dfa1ca403c872b019e039a03cc00300aa022c16781130e521bf40ba80e902d201e40cb40e98006015404582cf014a044c37e872902ea06cc190810f01d203e40fe834906220f2419982d104e5044e39486fd02ea1b7c1a480cf0dd2065a067c0f901ee1cf2045c4c9003b007406740558006015404586fd021e06ec20a865e8117000c052809f00aa1bf4190808b0366066c0b5834b00661bf408780e906e205ac18782d30621022e39486fd0642043c36f816d01d203e439e871105e6057a02ac003059e033c158805501161c8c05481b7019e00b4264852106da0c74218834702d60d6c1074109893a124c146849681f718e4125863a811700b4024821907f5005608484b505161282001c0fb002a000c0dd80ab036a069c1b6836f0dbe022c16682b5068e00941fd8113043e0cac1a181590dae14fc108411386da0dbc114833d066103ee07d8003002a150418a84cb059a0cdc266864106a20d54133820f01021c2a07dc3470029022e045821b041d00be0fa81c1052600bc0894025848200ea00ac0150696009400186df036a069c0dd80ab002a00ec07d83fa8227105c30141118b56098c24d409583ea052427a862f0ad2092c31640258006196c00ac015037606d41a48095042a083c012812902dd025600a81b5034e000c3728191031e06ec055836d056a0254024821f07f60cc41ab8400812b005400181bb0dbe05f2035c4f50a49005600182cd002a05ac0018137027201241fd8219042a083c079806a802b05ac04a8349000604e409b8015023208f410b820f042a03cc18b82b50e560d6c151410985120a3c251409582d6000c107821501e601ac0018215061a1c8a035c139026e044c02b831700d604640d983708007079c1fb8095036a1b7c0dd82cf06de0db41e7800300120adc0888109068e00d415d84c7043e083c0b8834285770cc415d86e5041d0ade0f3809503760f3c00482cf036a0db41b786df0422131c1a8834706a9079e15b8095034a1cac01580af011205540f344af88660ba422442b7856e12bc1078095059e04441a384fa895f02540b28081068e0a6c38583150662087c1a142b7842a08440ba8095068e0d542a08351056d11de37d81ba84ef088413b433380560ea216fc14902960cca06dc4af02a2036a104c5b10b7507d616f851682cf14c41708528812b02540dd81b506de1b7c167851d012a06ec1e78009036a0db41b786df059e11dc2634095812a1504167840506da069c09e800902ce08441078111032e1c2c038864082cf06941b6836f059e08242634095812a05ac1074095827202540d283e70e5607d40f980af0112059c2134095859e02542a8830d0a32139c0db4519859e14642a8c16b0429150614d86f3041d14fe02e806d022514ee040811300da065a29cc151029e052c351430f84460c3c10a45258c2e186412586148a3b084418680ef05b5145e28b862688ef1b7c0da82cf04130db41b784770307060c10444c78436190417b84c689f710141b7836d034a06cc27d4519861a04e43aa80ae856f065c202805f06da069c15b8640877b0ef406f45178c42) (ReplayFast.packedGroup 6 0x11540c482cd08da0a3c1b183bb074e095c046c34508e101f602782e3059a11b203bc077012d01ae07d842c807b033c01e40638e6e1d9c04c405f8a0a0734222405182a6044a026c469009a0d341a8847108ca0ff418983a703ae0eec233818b06921152027c0c308d203dc1f8404d8e2200c2022c2030de61b7a01fc697007d010e04780ff0ece0b6a01ec45d08de04bc226403b863e0bcc3898710802300ec008804501a20b4c16b838104e2042c02686eb04e5004601d86e70eba000c1508011000100ee0018349068a023401d803d0dce0334085804d01da026c335805d024e0144027804300be0b641c0838504b209ac1a681e900c601ac27184e109b6057432a821280d701ac27f8501026a0412035c21307260e541c583b70c7e04d419c853680c713cc23884d909ca0c4c0d182ea80bf0b541398261042901461ec83a8809f00f402e86e7009a19ac02180a5009e021403e827305aa0e04195806b0051013e328803d8cd6047a01dc29108fd00e605880af00561b7a018c10300be058401d804f007200c401e80a700c6142c09880b48063040c02f81610076013c01c81cb028a059c1a981a303d6054c02880ad00620b3a01dc3450075018e01c84228077046401cc09d026e00e40ea805f02c200ec1a2809d000611c403181a30156037c098813881bf00e402f815303b20e4c1cc809d02c213cc08080de815700e404e81e903e2084410781c3015500e604e810300be058401c81330006120201cc10300be058415280390822013c1f380d505fa06940f98155084d027604e813e80a30d3c0ec8051072e0d941ea8738827f071c0e882e10a4d01a60d0813501be054c03483a5030a0e3c09f820e828b13fc17084fc813b02741a281c7053d027602f8135028a037c1d7838d038e02740e48448813b0b840cf81b1013a112a0a2c67305c21a2a098c189026201a209cc56b05c2158a08fc0a50001017e09c811f00be000c0e384c082730d2408f829f038e04de0018410823f047c29e81cb00bd04ce1a2804e823f0d2408cc29f0396130a01cc1190072160a08cc2e10979044e18983d306ce0142081c103050a0fa40e580030949040e0e383e8806f040c00180368207040c0e681cb0889040e28d8504807f10fc0e58462800b040c002870300490016020803f00b6001405c40bf817e02f402d871a81fb0cb4089404785860e1407e804681eb047c099845681e703cc07a838480db01b408c4133831a061c22f411f8312061c247411980b6066208bc4d70a05044e1c183a3070100be091802f02fe1c72088c11700da0442084c1090a1904460408198814702dc284406b80d6051c0fa40538146014a084c50704621412082c10506120c1c34f41058d420c2c354410187120b840808389026204cc13f410189da04d426e40db88a2112c229844501b6113a07dc0f10a72102c30840f1829a051c0a7861c819f033c21e813308a902ce1a780b306f90396145866081b70a3c0ad40cf826a1db2061c43b08d10306032846c815b14b429a40ab8ace15c2053c5a505c2167a052c2ff04b5027e17f85ea811b0bcc19083ff044d01e6217846880ef131413a406585c6119a031c56505c215ba030c1dd0419017e26f82e109b9016613d8279070d015e0fd80d880a702ac0534049843a021c31e4047858603aa021c3010ac100f62bb82e10ae900e617385848067023c1b080fd03c500be0f0841d040d009e01385f1019619c2013c0c9018e1822012c025018e030c33140258ce2030433d40218cf2077a00dc0710cc900561a482948017002c06580c30bfd002e33d80c50c11000e0058003007a015410a400b800606ec37d8215000600840dd400380060b2c00580cf00060b241a4829504720054023804300ae018403180650cb20f7c013801b02de00bc36781b301d1006e001800b06920a541648239002a1964013801b00ae0184032806307be082c0b58024804f012402183e504c61082012c23902bd006e00a866d019d005606780030592002c1a48239001e006c00c800905520f141818247034a0aec2f9828100ce0054082810b07d60f741074015842a08440b6819105e20be2007c40f026e04e4007400b801600940678003002a06dc0da809f014a009c0278033014a08541b880e3023e01da013c0cf002a06dc05280a9013e06d400580250006085410783c9020a042c07283bf004e0fbc2a082bf02020d5c01a8182804f0aa4056837104e60c6c1a5401580b2069c0d2836d033a0dbc0058025019e000c10a820f020a042c08c81e90dae05141df828303ba0fac1b482bb001202940168245081e04b40138015007201e4104812d00a6017c1e8407984be0cfc06d811080bf009c0968273011a0964066805f01be0ef41d2834f071e076c2bf405f85c216ca029c5bd0b7e17041ba8156807300e402f8053051e199c17084ad02b612a2029c053064a0e941c7819680a708c408981cf0a5500e6029836b0a5e12c42a585db0bbe00e40c4834f0c69014e0ac80f104e60964029807904620c940c783a5075a0ec41ce825304aa0d740ae81f680f3173c0ff85d280a717442f0854d02a60cea00ac12d068a023406685a900f203ec1378053002903ee078852f0a9606242ee40f182e2005619283cb0029017e0f3836a80b30b24001400b81e2033c001800b036e)) (q (ReplayFast.packedGroup 6 0xc00a8028801306940da872b007a00040018011002a00cc2678019039a006c1e18009002e003c1668108801f000400c80cb00060044267805f034a0054019800e8037000c00a802f0e9a0b3408a400f8006005430285fb037a00e42ff4009806e003c01886030bf6088400481bd003617fa018c1c1037e188c30f82210036002200bc1a50006004400b805f0bf1005e0078031018a19fc00b8680807b0ad43a1403b869e1ce40a0815c807306b400d8298806f092c01b4031849a00da008c015002100be00181a50e5600e42b6402d8032045c00540298002045a00fc00100a1003e1288036801b000400c400981d20922000c00100060034000800908560492006c0090002048c00780450e3a073c0e5805d00e206040a18073092207bc1ba801f03520cbc2458037008200a4115802d06f602cc006848c8053039c143829701160d14246401f836e06d4015812d091604f40ab83470919003e0e781c7005100260e781c7009a000c00481e9039e072c000801504061b7c096807309220dd401b848b02ae12341a380f5068a00f42414009801200bc20f801f02220b3401840098396073c0178009086e003c17282cd0911003e0e581cf080e10da004c02f039e072c12e83e1099e007c0ca800f001200c418e80a900d203b2018c195039e072c24283490851007e00f806f038206fc01d401f8002000c0008031003e073c0e58073011e02e405e85ef00da0b2c0f7848900b600dc02080bb051e12fc361403b8c3e05443564031810e02440e781c7036e0132017c1cf00c90006000806080530054026401f802a007600080610031005e0748276802306940174001802e07240e7805700b20a3c01484ef06ee000427c82ef066a00c423840018392073c00b8029009e007400f8063081205ec018809f00ce00041a5810b0022100c0d7823e80630d142d64029802e0c1401f401d839e072425c82e5002f07240e7803b0596013c27780b706ee0b3402b84ed053a13cc00e83a1057a0bb4014839f07560ff42388347002e1bf41d98345044500a60e481cf0076013c16684ed00ae13cc11882cb09de0a7405b82e9055e12e406480c7021e007c02185f8803b07240e784f300760b342768057074e0b9c1fe808d09d5005e17484b8802b005c26780290006011c0248075051e005400c8031039a103417284bb0152007414a8666802b0124014800300ea0a3c02584cf002a192c0ca816b025100560e780030096133c078807500a6072c2458031009200a414780030096133c03584bf002a03d2035c04900520a3c23c866080a7072c2678003009603ec0d983e100a60acc16740538006122c1f080fb036600a415c82c900a61d0c118806a80eb0164039c1cf0396123a037c06f0292052c2fe406f8bf605443414039811203bc0718038809703f421c86de8093012400181aa809301240e9804a8093073400c4047808e0124395406b80d618b40a586ae80d70524112406982d204ea032c00300c3071c0264053890a014c243403d845e039200cc06108a601ac00c844705c6019200cc06108a601ac166806108a601ac028804d089a112c172843308fe0d241508441087a00f41a281a1089e0c4c1918393076a0062030c06900de0b34030844a80df01441bc8069089e01bc01e844d059a036a037c44d06260d2422380590df2075c02b406980a201342268449095e0b9c22382fb08820d2421e842d068a01a4227406b802e00c2028c05100d601bc1ed801d0061014600b80730006110c037844d00d60bec220844f08a61be41a481ed00a210f2039c34500df111c2cd844705ce0b34224406b895e10cc1728065859a112a030c34505c6111a02fc0c5046901662288059039a144202cc4510392000c27b405780be000c050403b807613c201fc2c9006100ee0e7846c803319240708192802f0bdc06e82cb007e00ec1fc80170e220d6402c807300f60bcc1c2808300c20b3400c805708361cac196832700520aac032864300d5019604a842c807f037417b871106b2016403982cb059a0bcc3b180190d2207f403f834104ca024c03283f900ee035c01c81b7080600fa032c71100b203741ac869103fa0bdc179876304ca006406a83ec80c30204042869080b30bcc1c280f905ba03cc17a826b0e89015e179875500320b34079803901d5013e0e7842c80330374179804f00320f1c1c2401980ae1a4402783f505e6006402d83ff0ec601dc132401980b2013c00c806080b31a4417980dd010a089a02bc2f3070a1a440278019038a0772027c2f307ea01c4037804f0d220f3402c404f80de0bcc1fa810f04d9006617983f500ca013c02b82d90cde013c06e8349068e0062027c06505e60fd406e83b301a2013c0fc841302c5006617983f500ca015c16c825f0032036402d822680af0ab402b838480cb0bcc39f82dd07020aac1a48281068e097a027c07500b20f72026c46f009e0134239404f809e0b24239806500f21d4c2364079859a013a032c04f059a11cc23a846b06e605e406083350119013e23483f108ea11a4239846508de08c403c82fb08c20d2403e8454809b013c026806480fb0d14238834f03c901962368065068a118c238804d08da119417284350692034c22a84610d6e0fcc1c783b8809b118c166804d08e5013e232804f087e11cc03e84670692) (q (ReplayFast.packedGroup 3 0x3c00380030042002c08a80a9059d002600a80030011001e0078003002a001c004c0090405003600980bf0c36009a003c0110596007c00381b70d3a004a003c01f000e0b2c39b82cd099e0d2412180010035001e00882cb0d0e02f4003800d002700840118024800f000400886ed023a00ac19b83e305961a1c05e8015059a001c267802d01de0c3408681070025006e0958637018a1a22009c2cb0022016400c81210236004c16e8259043e0cc401a81cd002a144c286850f06ea00ea008c6df002a000c01482cb0022005e05e8737035206e2008c4cf0dbe0054001820300020064016802101de0c34274400f8012) (ReplayFast.packedGroup 1 0x1d000e00fc00480030002003c00c8737001a005a001c0010032000c0008005039a028a002c00f0016001402a867a8017)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12509 : (runProg 5 (evenMask 217) (s12509,get4 s12509 0) p12509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h76 h91 h94 h100 h109 h115 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u115 Z3046 115) 121) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u114 := (R u124 (R u116 (R u115 Z2694 115) 116) 124)
  have u120 := (R u124 (R u116 (R u115 Z2697 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2701 115) 116) 124)
  have good : Claims4 f s12509 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z1600 u91 91),Z4088,Z6756⟩,⟨(R u71 Z368 71),(R u71 Z2019 71),(R (R Z4826 u76 76) u100 100),Z7197⟩,⟨(R u71 Z751 71),(R u109 Z2443 109),(R (R Z5109 u84 84) u114 114),(R u71 Z751 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z3258 u123 123) u125 125) u128 128),Z5532,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z63 65),(R u65 Z1700 65),(R Z4472 u100 100),Z6810⟩,⟨Z473,(R u121 (R u109 Z2115 109) 121),(R Z4852 u76 76),Z7408⟩,⟨(R u65 Z847 65),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5142 u84 84) u114 114),(R u65 Z847 65)⟩,⟨(R u57 Z1242 57),Z3718,(R Z5632 u114 114),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z1763 u114 114),(R (R Z4754 u76 76) u84 84),Z6869⟩,⟨(R u28 Z549 28),(R u108 Z2220 108),(R Z4914 u84 84),Z7659⟩,⟨(R (R Z916 u84 84) u114 114),Z2757,(R Z5251 u100 100),(R (R Z916 u84 84) u114 114)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z3831,(R Z5692 u100 100),(R u28 (R u27 Z1349 27) 28)⟩⟩,⟨⟨(R u71 Z324 71),Z1924,(R Z4785 u76 76),Z7038⟩,⟨Z663,(R u62 (R u46 Z2360 46) 62),(R (R Z5067 u84 84) u114 114),Z663⟩,⟨Z1076,(R (R (R Z2900 u52 52) u54 54) u64 64),Z5375,Z1076⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4000 u76 76),(R Z5847 u120 120),(R (R Z1495 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1605 u91 91),(R Z4128 u84 84),Z6784⟩,⟨(R u65 Z418 65),Z2041,(R Z4831 u76 76),Z7257⟩,⟨Z794,(R u46 Z2458 46),(R Z5118 u84 84),Z794⟩,⟨Z1195,Z3534,(R Z5566 u114 114),Z1195⟩⟩,⟨⟨(R u65 Z68 65),Z1706,(R Z4488 u100 100),Z6817⟩,⟨Z485,(R u121 Z2123 121),(R Z4864 u76 76),Z7558⟩,⟨(R u65 Z854 65),(R u116 (R u115 Z2642 115) 116),(R Z5153 u84 84),(R u65 Z854 65)⟩,⟨(R u121 Z1271 121),Z3778,(R Z5656 u100 100),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z1813 u100 100),(R (R Z4758 u76 76) u84 84),Z6901⟩,⟨(R u28 Z560 28),(R u124 (R u108 Z2271 108) 124),Z4981,Z7769⟩,⟨(R u28 Z975 28),(R u126 (R u118 Z2818 118) 126),(R Z5274 u120 120),(R u28 Z975 28)⟩,⟨(R u28 (R u27 Z1397 27) 28),Z3861,(R Z5714 u120 120),(R u28 (R u27 Z1397 27) 28)⟩⟩,⟨⟨(R u71 Z328 71),Z1937,(R Z4789 u76 76),Z7055⟩,⟨(R (R Z702 u94 94) u110 110),(R u62 (R u46 Z2367 46) 62),(R (R Z5076 u84 84) u100 100),(R (R Z702 u94 94) u110 110)⟩,⟨Z1114,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5383,Z1114⟩,⟨Z1553,(R Z4010 u76 76),Z6725,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z4154 u84 84),Z6793⟩,⟨(R u65 Z427 65),Z2058,(R Z4837 u76 76),Z7267⟩,⟨Z804,(R (R Z2504 u110 110) u128 128),(R (R Z5124 u84 84) u120 120),Z804⟩,⟨Z1222,Z3591,(R Z5588 u100 100),Z1222⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1726,Z4596,Z6833⟩,⟨(R Z489 u76 76),(R u108 Z2164 108),(R (R Z4883 u76 76) u114 114),Z7582⟩,⟨Z877,(R (R u115 Z2665 115) u123 123),(R Z5174 u84 84),Z877⟩,⟨(R (R Z1313 u30 30) u58 58),Z3801,(R (R Z5666 u100 100) u114 114),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨Z295,Z1831,(R (R (R Z4765 u76 76) u84 84) u120 120),Z6919⟩,⟨(R u109 Z629 109),(R u109 Z2332 109),(R Z4995 u100 100),(R u109 Z629 109)⟩,⟨(R u28 Z987 28),(R u115 Z2862 115),Z5330,(R u28 Z987 28)⟩,⟨(R u28 Z1406 28),Z3882,(R Z5771 u120 120),(R u28 Z1406 28)⟩⟩,⟨⟨(R u71 Z332 71),(R u118 Z1969 118),(R Z4795 u76 76),Z7073⟩,⟨(R u71 Z736 71),(R u109 Z2429 109),(R Z5081 u84 84),(R u71 Z736 71)⟩,⟨(R u71 Z1158 71),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z5402,(R u71 Z1158 71)⟩,⟨(R u27 Z1566 27),(R Z4024 u76 76),Z6739,(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1692 65),Z4280,Z6801⟩,⟨Z436,(R (R Z2081 u100 100) u120 120),(R (R (R Z4843 u76 76) u100 100) u114 114),Z7294⟩,⟨(R Z810 u76 76),(R u121 (R u115 Z2548 115) 121),(R (R Z5131 u84 84) u100 100),(R Z810 u76 76)⟩,⟨(R (R Z1233 u84 84) u120 120),Z3620,Z5610,(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨Z161,(R (R Z1759 u100 100) u114 114),(R (R Z4739 u76 76) u100 100),Z6849⟩,⟨(R (R Z540 u76 76) u91 91),Z2189,(R Z4905 u84 84),Z7605⟩,⟨Z907,(R (R Z2743 u54 54) u61 61),Z5198,Z907⟩,⟨(R (R Z1339 u94 94) u122 122),Z3826,(R Z5673 u100 100),(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z1871,(R Z4774 u76 76),Z6937⟩,⟨Z646,(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5057 u84 84),Z646⟩,⟨Z1070,(R u115 Z2869 115),(R Z5352 u100 100),Z1070⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z3978 u76 76) u84 84),(R Z5787 u120 120),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z2012 71),(R (R Z4814 u76 76) u100 100),Z7173⟩,⟨(R u71 Z745 71),(R u109 Z2438 109),(R Z5087 u84 84),(R u71 Z745 71)⟩,⟨(R u71 Z1167 71),Z3211,(R Z5521 u100 100),(R u71 Z1167 71)⟩,⟨Z1588,Z4068,Z6749,Z1588⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1601 u91 91),Z4096,Z6757⟩,⟨(R u71 Z369 71),(R u71 Z2021 71),(R Z4827 u76 76),Z7216⟩,⟨Z758,Z2452,(R Z5114 u84 84),Z758⟩,⟨(R u71 Z1175 71),(R (R (R Z3259 u123 123) u125 125) u128 128),Z5535,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z64 65),(R u65 Z1701 65),(R Z4474 u100 100),Z6811⟩,⟨Z476,(R u121 Z2117 121),(R (R Z4856 u76 76) u120 120),Z7490⟩,⟨(R u65 Z849 65),(R (R Z2585 u54 54) u58 58),(R (R Z5145 u84 84) u120 120),(R u65 Z849 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3763,Z5634,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z1764 u100 100) u114 114),(R (R Z4755 u76 76) u84 84),Z6875⟩,⟨(R u28 Z552 28),(R u108 Z2222 108),Z4942,Z7700⟩,⟨(R u115 Z956 115),(R Z2771 u125 125),(R Z5254 u100 100),(R u115 Z956 115)⟩,⟨(R u27 Z1358 27),Z3833,(R (R (R Z5695 u100 100) u114 114) u120 120),(R u27 Z1358 27)⟩⟩,⟨⟨(R u71 Z325 71),Z1925,(R Z4786 u76 76),Z7044⟩,⟨Z679,(R u62 (R u46 Z2362 46) 62),(R Z5069 u84 84),Z679⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5376 u114 114),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z4002 u76 76) u100 100),(R Z5851 u120 120),(R (R Z1496 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1640,(R Z4138 u84 84),Z6785⟩,⟨(R u65 Z421 65),Z2042,(R (R Z4832 u76 76) u114 114),Z7260⟩,⟨Z798,(R u46 Z2469 46),(R Z5120 u84 84),Z798⟩,⟨Z1197,Z3566,(R Z5569 u120 120),Z1197⟩⟩,⟨⟨(R u65 Z69 65),Z1712,(R Z4510 u100 100),Z6818⟩,⟨Z486,(R u121 (R u109 Z2126 109) 121),(R (R Z4865 u76 76) u120 120),Z7567⟩,⟨(R u65 Z856 65),(R u116 (R u115 Z2645 115) 116),(R (R Z5154 u84 84) u120 120),(R u65 Z856 65)⟩,⟨(R u121 Z1279 121),Z3780,(R Z5659 u100 100),(R u121 Z1279 121)⟩⟩,⟨⟨Z267,Z1819,(R (R Z4761 u76 76) u84 84),Z6909⟩,⟨(R u28 Z563 28),(R u124 (R u108 Z2274 108) 124),Z4984,Z7771⟩,⟨(R u28 Z978 28),(R (R u118 (R Z2821 u114 114) 118) u120 120),(R Z5292 u114 114),(R u28 Z978 28)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z3875,(R Z5732 u114 114),(R u28 (R u27 Z1399 27) 28)⟩⟩,⟨⟨(R u71 Z329 71),(R u118 Z1953 118),(R Z4790 u76 76),Z7056⟩,⟨(R (R Z703 u94 94) u110 110),(R u62 (R u46 Z2368 46) 62),(R Z5077 u84 84),(R (R Z703 u94 94) u110 110)⟩,⟨(R u118 Z1115 118),(R u121 Z2961 121),(R Z5397 u114 114),(R u118 Z1115 118)⟩,⟨(R u27 Z1554 27),(R Z4014 u76 76),Z6726,(R u27 Z1554 27)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1656 u94 94) u128 128),(R Z4162 u84 84),Z6795⟩,⟨(R u65 Z428 65),Z2071,(R (R Z4838 u76 76) u100 100),Z7273⟩,⟨(R Z806 u76 76),(R u57 Z2512 57),(R Z5126 u84 84),(R Z806 u76 76)⟩,⟨(R Z1229 u84 84),Z3593,(R Z5591 u100 100),(R Z1229 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1729,(R (R Z4733 u76 76) u84 84),Z6834⟩,⟨(R Z490 u76 76),(R u108 Z2166 108),(R Z4885 u76 76),Z7583⟩,⟨Z879,Z2735,(R (R Z5175 u84 84) u120 120),Z879⟩,⟨Z1322,Z3803,(R Z5668 u100 100),Z1322⟩⟩,⟨⟨Z296,(R (R Z1839 u44 44) u52 52),(R (R Z4767 u76 76) u84 84),Z6920⟩,⟨Z631,(R u109 Z2334 109),Z5002,Z631⟩,⟨Z1032,(R u115 Z2863 115),Z5333,Z1032⟩,⟨(R u28 Z1411 28),Z3884,Z5773,(R u28 Z1411 28)⟩⟩,⟨⟨(R u71 Z333 71),(R Z1972 u110 110),(R (R Z4796 u76 76) u120 120),Z7145⟩,⟨(R u71 Z739 71),(R u109 Z2430 109),(R (R Z5082 u84 84) u114 114),(R u71 Z739 71)⟩,⟨(R u71 Z1161 71),(R u57 Z3030 57),(R Z5509 u100 100),(R u71 Z1161 71)⟩,⟨Z1581,(R (R Z4026 u76 76) u114 114),Z6740,Z1581⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1694 65),(R Z4376 u100 100),Z6806⟩,⟨Z440,(R (R Z2082 u100 100) u120 120),(R (R Z4845 u76 76) u100 100),Z7295⟩,⟨(R u65 Z840 65),(R u121 Z2550 121),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u65 Z840 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z3653,(R Z5611 u114 114),(R (R Z1234 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1760 u100 100),(R Z4744 u76 76),Z6851⟩,⟨(R Z541 u76 76),Z2204,(R Z4908 u84 84),Z7607⟩,⟨(R (R Z912 u84 84) u114 114),(R (R Z2744 u54 54) u61 61),Z5201,(R (R Z912 u84 84) u114 114)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3827,(R (R Z5687 u100 100) u114 114),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R u109 Z1899 109),(R Z4777 u76 76),Z6963⟩,⟨Z653,(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z5059 u84 84),Z653⟩,⟨Z1072,(R Z2875 u120 120),(R Z5356 u100 100),Z1072⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z3980 u76 76) u84 84),(R Z5839 u114 114),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z2013 71),(R Z4816 u76 76),Z7193⟩,⟨(R u71 Z746 71),(R u109 Z2439 109),(R Z5102 u84 84),(R u71 Z746 71)⟩,⟨(R u71 Z1169 71),(R (R Z3232 u61 61) u64 64),(R Z5522 u100 100),(R u71 Z1169 71)⟩,⟨Z1589,(R Z4074 u100 100),Z6751,Z1589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1602 u91 91),(R Z4100 u114 114),Z6759⟩,⟨(R u71 Z370 71),(R u71 Z2023 71),(R Z4828 u76 76),Z7222⟩,⟨Z787,Z2454,(R (R Z5115 u84 84) u100 100),Z787⟩,⟨Z1182,(R (R (R Z3260 u123 123) u125 125) u128 128),Z5544,Z1182⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1703 65),(R Z4478 u100 100),Z6812⟩,⟨Z483,(R u121 Z2119 121),(R Z4861 u76 76),Z7496⟩,⟨(R u65 Z851 65),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5150 u84 84),(R u65 Z851 65)⟩,⟨(R u121 Z1268 121),Z3775,(R Z5635 u120 120),(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1765,(R (R (R Z4756 u76 76) u84 84) u100 100),Z6889⟩,⟨(R u28 Z554 28),(R u108 Z2224 108),Z4945,Z7707⟩,⟨(R (R Z964 u84 84) u91 91),(R u126 (R u118 Z2806 118) 126),(R Z5257 u100 100),(R (R Z964 u84 84) u91 91)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z3835,Z5710,(R u28 (R u27 Z1395 27) 28)⟩⟩,⟨⟨(R u71 Z326 71),Z1928,(R (R Z4787 u76 76) u100 100),Z7045⟩,⟨Z689,(R u62 (R u46 Z2364 46) 62),(R Z5074 u84 84),Z689⟩,⟨Z1103,(R u57 Z2939 57),(R Z5379 u120 120),Z1103⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z4004 u76 76) u100 100),(R (R Z5861 u114 114) u120 120),(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1653 u92 92) u94 94),(R Z4140 u84 84),Z6786⟩,⟨(R u65 Z422 65),Z2044,(R Z4834 u76 76),Z7265⟩,⟨Z799,(R u108 Z2487 108),(R (R Z5121 u84 84) u114 114),Z799⟩,⟨Z1200,Z3570,(R (R Z5574 u114 114) u120 120),Z1200⟩⟩,⟨⟨(R u65 Z70 65),Z1723,Z4520,Z6831⟩,⟨(R Z487 u76 76),(R u121 (R u109 Z2128 109) 121),(R Z4867 u76 76),Z7579⟩,⟨Z864,(R u116 (R u115 Z2646 115) 116),(R Z5156 u84 84),Z864⟩,⟨(R u121 Z1280 121),Z3782,(R (R Z5660 u100 100) u120 120),(R u121 Z1280 121)⟩⟩,⟨⟨Z288,Z1822,(R (R (R Z4762 u76 76) u84 84) u114 114),Z6911⟩,⟨Z599,(R u124 (R u108 Z2280 108) 124),(R Z4991 u100 100),Z7777⟩,⟨(R u28 Z981 28),Z2825,(R Z5295 u120 120),(R u28 Z981 28)⟩,⟨(R u28 (R u27 Z1400 27) 28),Z3880,(R Z5768 u114 114),(R u28 (R u27 Z1400 27) 28)⟩⟩,⟨⟨(R u71 Z330 71),(R u118 Z1956 118),(R Z4792 u76 76),Z7059⟩,⟨(R (R Z704 u94 94) u110 110),Z2401,(R Z5078 u84 84),(R (R Z704 u94 94) u110 110)⟩,⟨(R u118 Z1118 118),(R u121 Z2962 121),Z5399,(R u118 Z1118 118)⟩,⟨Z1557,(R Z4016 u76 76),Z6731,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z4178 u84 84) u120 120),Z6798⟩,⟨(R u65 Z430 65),(R (R Z2077 u100 100) u120 120),(R (R Z4839 u76 76) u100 100),Z7278⟩,⟨(R Z807 u76 76),(R u121 (R u115 Z2544 115) 121),(R (R Z5127 u84 84) u100 100),(R Z807 u76 76)⟩,⟨(R (R Z1230 u84 84) u120 120),Z3594,Z5598,(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1743,(R Z4735 u76 76),Z6838⟩,⟨(R Z492 u76 76),(R u108 Z2177 108),(R (R Z4886 u76 76) u120 120),Z7587⟩,⟨Z882,(R (R Z2740 u54 54) u61 61),(R Z5177 u84 84),Z882⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z3805,(R (R Z5669 u100 100) u120 120),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z298,(R (R Z1842 u44 44) u52 52),(R Z4768 u76 76),Z6923⟩,⟨(R u109 Z635 109),(R u109 Z2336 109),Z5005,(R u109 Z635 109)⟩,⟨Z1058,(R u115 Z2864 115),(R Z5340 u100 100),Z1058⟩,⟨Z1447,Z3886,(R (R Z5776 u114 114) u120 120),Z1447⟩⟩,⟨⟨(R u71 Z361 71),(R u71 Z2007 71),(R Z4798 u76 76),Z7147⟩,⟨(R u71 Z740 71),(R u109 Z2431 109),(R Z5084 u84 84),(R u71 Z740 71)⟩,⟨(R u71 Z1163 71),(R u57 (R u27 Z3031 27) 57),Z5511,(R u71 Z1163 71)⟩,⟨Z1582,(R (R Z4038 u76 76) u120 120),Z6741,Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u65 Z1695 65),Z4384,Z6807⟩,⟨Z456,(R u57 Z2086 57),(R (R (R Z4846 u76 76) u100 100) u120 120),Z7298⟩,⟨(R u65 Z843 65),(R u121 Z2551 121),(R Z5138 u84 84),(R u65 Z843 65)⟩,⟨Z1235,Z3658,Z5613,Z1235⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z4751 u76 76) u84 84),Z6857⟩,⟨(R (R Z543 u76 76) u91 91),(R Z2212 u44 44),(R (R Z4909 u84 84) u100 100),Z7613⟩,⟨(R (R Z913 u84 84) u114 114),(R u118 Z2748 118),Z5237,(R (R Z913 u84 84) u114 114)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z3828,(R Z5689 u100 100),(R u28 (R u27 Z1346 27) 28)⟩⟩,⟨⟨(R u71 Z321 71),(R u109 Z1902 109),(R (R Z4778 u76 76) u114 114),Z7011⟩,⟨Z654,(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5063 u84 84),Z654⟩,⟨Z1074,Z2888,Z5363,Z1074⟩,⟨Z1484,(R Z3986 u76 76),(R (R Z5840 u114 114) u120 120),Z1484⟩⟩,⟨⟨(R u71 Z366 71),(R u71 Z2016 71),(R Z4819 u76 76),Z7194⟩,⟨(R u71 Z748 71),(R u109 Z2440 109),(R Z5105 u84 84),(R u71 Z748 71)⟩,⟨(R u71 Z1171 71),(R (R Z3233 u61 61) u64 64),(R Z5525 u100 100),(R u71 Z1171 71)⟩,⟨Z1594,(R Z4076 u100 100),Z6753,Z1594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1604 u91 91),(R Z4126 u84 84),Z6780⟩,⟨(R u65 Z415 65),Z2030,(R Z4829 u76 76),Z7243⟩,⟨Z788,(R u46 Z2456 46),(R Z5117 u84 84),Z788⟩,⟨Z1193,(R (R Z3261 u125 125) u128 128),(R Z5548 u120 120),Z1193⟩⟩,⟨⟨(R u65 Z67 65),(R u65 Z1704 65),(R Z4480 u100 100),Z6813⟩,⟨Z484,(R u121 (R u109 Z2121 109) 121),(R (R Z4862 u76 76) u114 114),Z7541⟩,⟨(R u65 Z853 65),(R u116 (R u115 Z2640 115) 116),(R (R Z5151 u84 84) u114 114),(R u65 Z853 65)⟩,⟨(R u121 Z1270 121),Z3776,(R Z5653 u100 100),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u115 Z1805 115),(R (R Z4757 u76 76) u84 84),Z6892⟩,⟨(R u28 Z558 28),(R Z2241 u123 123),(R Z4979 u100 100),Z7713⟩,⟨(R u28 Z972 28),(R u126 (R u118 Z2807 118) 126),Z5270,(R u28 Z972 28)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z3841,(R Z5711 u114 114),(R u28 (R u27 Z1396 27) 28)⟩⟩,⟨⟨(R u71 Z327 71),Z1931,(R Z4788 u76 76),Z7048⟩,⟨(R (R Z701 u94 94) u110 110),(R u62 (R u46 Z2365 46) 62),(R Z5075 u84 84),(R (R Z701 u94 94) u110 110)⟩,⟨(R u118 Z1109 118),(R u57 Z2941 57),Z5381,(R u118 Z1109 118)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4006 u76 76),Z6723,(R (R Z1498 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z4142 u84 84) u100 100),Z6788⟩,⟨(R u65 Z424 65),Z2047,(R (R Z4835 u76 76) u120 120),Z7266⟩,⟨Z800,(R u108 Z2498 108),(R Z5123 u84 84),Z800⟩,⟨Z1210,Z3589,(R Z5587 u100 100),Z1210⟩⟩,⟨⟨(R u65 Z71 65),Z1724,Z4556,Z6832⟩,⟨(R Z488 u76 76),(R (R Z2160 u44 44) u58 58),(R Z4869 u76 76),Z7580⟩,⟨Z875,(R u116 (R u115 Z2649 115) 116),(R (R Z5172 u84 84) u114 114),Z875⟩,⟨(R Z1282 u91 91),Z3783,(R Z5665 u100 100),(R Z1282 u91 91)⟩⟩,⟨⟨Z291,Z1825,(R (R Z4764 u76 76) u84 84),Z6912⟩,⟨Z626,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z4992 u100 100),Z626⟩,⟨(R u28 Z984 28),Z2827,Z5297,(R u28 Z984 28)⟩,⟨(R u28 (R u27 Z1402 27) 28),Z3881,Z5770,(R u28 (R u27 Z1402 27) 28)⟩⟩,⟨⟨(R u71 Z331 71),(R u118 Z1960 118),(R (R Z4793 u76 76) u114 114),Z7070⟩,⟨(R u71 Z733 71),Z2407,(R Z5079 u84 84),(R u71 Z733 71)⟩,⟨(R Z1123 u94 94),(R u121 Z2963 121),(R Z5400 u120 120),(R Z1123 u94 94)⟩,⟨(R u27 Z1560 27),(R Z4022 u76 76),Z6733,(R u27 Z1560 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u65 Z1689 65),Z4220,Z6799⟩,⟨(R u65 Z431 65),(R (R Z2079 u100 100) u120 120),(R (R Z4842 u76 76) u100 100),Z7284⟩,⟨(R Z809 u76 76),(R u121 (R u115 Z2547 115) 121),(R (R Z5128 u84 84) u100 100),(R Z809 u76 76)⟩,⟨(R (R Z1231 u84 84) u120 120),Z3596,Z5601,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1756,(R Z4738 u76 76),Z6848⟩,⟨(R u27 Z503 27),(R (R Z2187 u110 110) u122 122),(R (R (R Z4891 u76 76) u114 114) u120 120),Z7600⟩,⟨Z895,(R (R Z2741 u54 54) u61 61),(R (R Z5179 u84 84) u114 114),Z895⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z3806,(R Z5671 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z1844 u44 44) u52 52),(R Z4771 u76 76),Z6934⟩,⟨(R u109 Z644 109),(R u109 Z2339 109),Z5014,(R u109 Z644 109)⟩,⟨Z1067,(R u115 Z2868 115),Z5341,Z1067⟩,⟨Z1461,(R Z3976 u76 76),(R Z5783 u120 120),Z1461⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z2010 71),(R Z4813 u76 76),Z7153⟩,⟨(R u71 Z742 71),Z2435,(R (R Z5085 u84 84) u120 120),(R u71 Z742 71)⟩,⟨(R u71 Z1165 71),(R u57 (R u27 Z3034 27) 57),Z5514,(R u71 Z1165 71)⟩,⟨Z1583,(R Z4046 u76 76),Z6743,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u65 Z1698 65),Z4396,Z6809⟩,⟨Z472,(R u121 Z2112 121),(R Z4849 u76 76),Z7406⟩,⟨(R u65 Z845 65),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5141 u84 84),(R u65 Z845 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3712,(R Z5614 u120 120),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z4752 u76 76) u84 84),Z6858⟩,⟨(R (R Z544 u76 76) u91 91),(R u108 Z2217 108),(R Z4911 u84 84),Z7624⟩,⟨(R Z915 u114 114),(R u118 Z2755 118),Z5240,(R Z915 u114 114)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z3830,(R (R Z5690 u100 100) u120 120),(R u28 (R u27 Z1347 27) 28)⟩⟩,⟨⟨(R u71 Z322 71),Z1920,(R (R Z4781 u76 76) u120 120),Z7037⟩,⟨Z657,(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5066 u84 84),Z657⟩,⟨Z1075,(R (R (R Z2899 u52 52) u54 54) u64 64),Z5366,Z1075⟩,⟨Z1485,(R Z3998 u76 76),(R Z5842 u114 114),Z1485⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z2018 71),(R Z4825 u76 76),Z7195⟩,⟨(R u71 Z749 71),(R u109 Z2441 109),(R Z5108 u84 84),(R u71 Z749 71)⟩,⟨(R u71 Z1172 71),Z3257,(R Z5531 u100 100),(R u71 Z1172 71)⟩,⟨Z1595,Z4084,Z6755,Z1595⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12509 ok12509)
