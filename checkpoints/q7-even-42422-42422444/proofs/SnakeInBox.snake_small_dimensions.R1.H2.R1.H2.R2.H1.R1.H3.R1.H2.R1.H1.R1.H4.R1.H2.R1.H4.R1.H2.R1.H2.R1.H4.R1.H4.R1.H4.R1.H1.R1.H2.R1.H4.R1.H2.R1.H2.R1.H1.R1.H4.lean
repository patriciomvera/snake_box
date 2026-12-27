import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s28967 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144030862645379156) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 1008905280094470196) (lf 11476983971) (lf 11476983971)) (node (lf 15772246211) (lf 8781370831999322030092) (lf 15772246211) (lf 15772246211)) (lf 2007253)) (node (node (lf 24740957888517) (lf 9371765728147973521432) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318390292621) (lf 102262635282490) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 6125039693076896153626) (lf 1728707) (lf 1728707)) (lf 3211543)) (node (node (lf 1220629) (lf 9371756723147742019612) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 123152819322976) (lf 30239992635415) (lf 30239992635415)) (lf 123709622493337) (lf 3342667)) (node (node (lf 119307817394325) (lf 8265060173910305767468) (lf 119307817394325) (lf 119307817394325)) (node (lf 13356277955) (lf 7674566185375712411656) (lf 13356277955) (lf 13356277955)) (lf 1603336999258325028) (lf 819738704125280280))) (node (node (node (lf 1597575) (lf 9060679782) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 1144013269855240244) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062963875027697860) (lf 8191327227616722354196) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 139654554370230)) (node (node (lf 385041) (lf 954846690597830680) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 9371954907919625748556) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070629994644) (lf 7674728328156437577760) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3326241)) (node (node (lf 117110136316053) (lf 918820092602056732) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120623129) (lf 8053981284) (lf 8120623129) (lf 8120623129)) (lf 696349) (lf 3424613)) (node (node (lf 1286173) (lf 9371954890327439704108) (lf 1286173) (lf 1286173)) (node (lf 14295867589) (lf 8781397851398063046664) (lf 14295867589) (lf 14295867589)) (lf 131407411765419) (lf 918820090991050763))) (node (node (node (lf 10000375941) (lf 702645112806801432) (lf 10000375941) (lf 10000375941)) (node (lf 1450149) (lf 8634031089679745056822) (lf 1450149) (lf 1450149)) (node (lf 14027448523) (lf 6125057705276382412822) (lf 14027448523) (lf 14027448523)) (lf 140204310257855)) (node (node (lf 1140957193) (lf 1008889886931681304) (lf 1140957193) (lf 1140957193)) (node (lf 1369155862660497424) (lf 9371909876321398472788) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 135804653084887) (lf 7969786166841337839658) (lf 135804653084887) (lf 135804653084887)) (lf 3244337)) (node (node (lf 84023517438318590189256710) (lf 9371909845535072895004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855786745484361882) (lf 7231754255613330292744) (lf 855786745484361882) (lf 855786745484361882)) (lf 14967038159) (lf 3375473)) (node (node (lf 2080595991) (lf 7527109350565335220276) (lf 2080595991) (lf 2080595991)) (node (lf 14027382981) (lf 8781587002582412951560) (lf 14027382981) (lf 14027382981)) (lf 69826438324327) (lf 954862086109429812))) (node (node (node (lf 1122313) (lf 8264952076524132401176) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 1144014369366786102) (lf 129204361715875) (lf 129204361715875)) (node (lf 123709085573325) (lf 7305766419586253045782) (lf 123709085573325) (lf 123709085573325)) (lf 3514795)) (node (node (lf 14027071633) (lf 7527046286976412385308) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 1053958868554301524) (lf 12282388627) (lf 12282388627)) (lf 48934106603545) (lf 3277119)) (node (node (lf 48930482233367) (lf 1144000075715772444) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200551866551) (lf 7231799291609604079624) (lf 140200551866551) (lf 140200551866551)) (lf 123710025113761) (lf 3539321)) (node (node (lf 10805813393) (lf 7896161325630509187124) (lf 10805813393) (lf 10805813393)) (node (lf 1712265) (lf 8781316788803793485836) (lf 1712265) (lf 1712265)) (lf 202317723467824) (lf 100064618741814)))) (node (node (node (node (lf 155659) (lf 117656804786262) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1053941275965554740) (lf 15235113123) (lf 15235113123)) (node (lf 5436448843) (lf 7969759128750899150860) (lf 5436448843) (lf 5436448843)) (lf 8121147495)) (node (node (lf 95118293082253) (lf 8264979098121896673304) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 954875277900152908) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933445) (lf 7674566195271317061658) (lf 5704933445) (lf 5704933445)) (lf 3326231)) (node (node (lf 46732801187861) (lf 819740900799725596) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 123152819339360) (lf 100617327796375) (lf 100617327796375)) (lf 14967005387) (lf 3342673)) (node (node (lf 972861642219094152) (lf 954857685714108460) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13624729795) (lf 6272631650169745866760) (lf 13624729795) (lf 13624729795)) (lf 13208400242012121219142) (lf 963853892201398296))) (node (node (node (lf 873787397950718084) (lf 139647037456504) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 837769594302578742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062963875027648652) (lf 7305604289999667413014) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2105581)) (node (node (lf 385055) (lf 954846691940007960) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 1053954470105104460) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 8781587015776552484896) (lf 52232775721031) (lf 52232775721031)) (lf 3260711)) (node (node (lf 117110136283269) (lf 918820093944234012) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 8053981286) (lf 34638576050203) (lf 34638576050203)) (lf 69825364418639) (lf 3359079)) (node (node (lf 88521223397525) (lf 1144008871808794668) (lf 88521223397525) (lf 88521223397525)) (node (lf 954875284410613892) (lf 7305766411889671651336) (lf 954875284410613892) (lf 954875284410613892)) (lf 1071986469458493610) (lf 1008892087498440732))) (node (node (node (lf 13221666949) (lf 7822194189957278826520) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 963870382661222454) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 7231871356900223533078) (lf 13893198023) (lf 13893198023)) (lf 1153061708849987774)) (node (node (lf 5435957257) (lf 83570400722968) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 1008922872280514644) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 7969930282029413957674) (lf 122609976631495) (lf 122609976631495)) (lf 3424565)) (node (node (lf 100615582834835) (lf 1008892085954936860) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823216705567) (lf 5534689829625983565832) (lf 69823216705567) (lf 69823216705567)) (lf 1144037465621446862) (lf 3482023)) (node (node (lf 6375596055) (lf 837768494254080052) (lf 6375596055) (lf 6375596055)) (node (lf 14564335815) (lf 5903624713299868942348) (lf 14564335815) (lf 14564335815)) (lf 140203773485263) (lf 98965107032116))) (node (node (node (lf 1188963496369373188) (lf 810731503327019032) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1053944579064430763) (lf 100063612108854) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 123709085556881) (lf 8191210135125922136086) (lf 123709085556881) (lf 123709085556881)) (lf 3260681)) (node (node (lf 1543675923) (lf 9371720694350722990108) (lf 1543675923) (lf 1543675923)) (node (lf 3557187621) (lf 1144030862041284692) (lf 3557187621) (lf 3557187621)) (lf 66526963769429) (lf 3195205)) (node (node (lf 2214797333) (lf 8264952087519248678956) (lf 2214797333) (lf 2214797333)) (node (lf 12819243169) (lf 7969669054559328321544) (lf 12819243169) (lf 12819243169)) (lf 1153045214564909216) (lf 3359103)) (node (node (lf 123705863905425) (lf 8634031088580233429044) (lf 123705863905425) (lf 123705863905425)) (node (lf 12175202411205714526218) (lf 7231799293808627335180) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1666396739890462770) (lf 1008908580172857402)))) (node (node (node (node (lf 548899) (lf 123154362826848) (lf 548899) (lf 548899)) (node (lf 55528357404677) (lf 1053941275965571124) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436448837) (lf 5903633724897170210836) (lf 5436448837) (lf 5436448837)) (lf 8523800663)) (node (node (lf 112710479093893) (lf 8265060162915189489688) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 954875279242330188) (lf 3288719403) (lf 3288719403)) (node (lf 5704818709) (lf 7674593220167616217120) (lf 5704818709) (lf 5704818709)) (lf 3244315)) (node (node (lf 99516339626131) (lf 9371765730346996776988) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 1053965466160939104) (lf 135801968320663) (lf 135801968320663)) (lf 14899888282) (lf 3227993)) (node (node (lf 85231410240267290920763402) (lf 954857687056285740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 7674584199774221926408) (lf 15235375299) (lf 15235375299)) (lf 61030076604459) (lf 1053925884748972056))) (node (node (node (lf 2483101701) (lf 7526974227183351070744) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 918834386387435574) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 6125039690877872898070) (lf 6376005711) (lf 6376005711)) (lf 69826438225983)) (node (node (lf 1187975) (lf 963853889986805784) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 112158240014412) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 7969786163542802956324) (lf 52232641470487) (lf 52232641470487)) (lf 3195179)) (node (node (lf 7822230218758660702340) (lf 954848889621086236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414162721943142426) (lf 139646433427568) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 12913288357932668928030) (lf 3359083)) (node (node (lf 87971467575444) (lf 7896026217641687826484) (lf 87971467575444) (lf 87971467575444)) (node (lf 12027736546106338197510) (lf 7453376393276635529224) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906726061) (lf 85770967646236))) (node (node (node (lf 73735) (lf 8633850929201975492632) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 1008906378800791606) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 8191102048734865047574) (lf 16040714439) (lf 16040714439)) (lf 2105569)) (node (node (lf 9731940489) (lf 83570937610264) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 1053958868151599188) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 8191327255104513048646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227961)) (node (node (lf 963853893275631750) (lf 1053928081826021404) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11732696719070564040734) (lf 7674512142180183867400) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 53332690018385) (lf 3473779)) (node (node (lf 53328528777233) (lf 7896125296833490157620) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564253833) (lf 6493920523659648335884) (lf 14564253833) (lf 14564253833)) (lf 131407344681134) (lf 1144013270459334708))) (node (node (node (lf 10268844169) (lf 7527091320773662916632) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131685) (lf 7896161328929044070458) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 7969876227838769135638) (lf 5839167571) (lf 5839167571)) (lf 3244301)) (node (node (lf 12013707411) (lf 7822230220953321111580) (lf 12013707411) (lf 12013707411)) (node (lf 134152566751396) (lf 1008923971792142422) (lf 134152566751396) (lf 134152566751396)) (lf 12691900407449987498008) (lf 3227975)) (node (node (lf 48930482233353) (lf 9371756731943835041836) (lf 48930482233353) (lf 48930482233353)) (node (lf 12752126112) (lf 7305604282303086018568) (lf 12752126112) (lf 12752126112)) (lf 6913040483) (lf 3473791)) (node (node (lf 1335331) (lf 8265105214304626065460) (lf 1335331) (lf 1335331)) (node (lf 13893214411) (lf 7969669056758351577100) (lf 13893214411) (lf 13893214411)) (lf 2007219) (lf 1008918473160097803)))) (node (node (node (node (lf 1335429) (lf 123154362990688) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 1053941276368257076) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886871749) (lf 7969669061156398088212) (lf 130305886871749) (lf 130305886871749)) (lf 7986667575)) (node (node (lf 918820095555379332) (lf 918817894920978456) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3154468903) (lf 1008918473562914892) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070630109380) (lf 7453340377673756033056) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3178785)) (node (node (lf 99516339658901) (lf 837755300651417628) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107986125593821334) (lf 1144037459111116896) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 794709) (lf 3342687)) (node (node (lf 10537361555) (lf 1008900881242652716) (lf 10537361555) (lf 10537361555)) (node (lf 11953868503918561476612) (lf 7305658325498614562824) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 130307900334283) (lf 810733703893778460))) (node (node (node (lf 4630814725) (lf 702645111464624152) (lf 4630814725) (lf 4630814725)) (node (lf 1368229) (lf 9371864823832450269238) (lf 1368229) (lf 1368229)) (node (lf 7449731147) (lf 7453205264187376533526) (lf 7449731147) (lf 7449731147)) (lf 1720444884026638398)) (node (node (lf 1695879) (lf 9371909843336049639448) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 963886875335639124) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 7969885243834116915238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522861)) (node (node (lf 30238650343447) (lf 954848890963263516) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466155454634) (lf 6051162634893771505672) (lf 104466155454634) (lf 104466155454634)) (lf 17114603743) (lf 3539307)) (node (node (lf 2214846491) (lf 8633895980591412068404) (lf 2214846491) (lf 2214846491)) (node (lf 13893165251) (lf 8781541966586139164680) (lf 13893165251) (lf 13893165251)) (lf 62129856929895) (lf 819749693805658123))) (node (node (node (lf 1122439) (lf 6862999526919656341528) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 9371954895824997842998) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502292496) (lf 7674611229068567592982) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3318163)) (node (node (lf 10805715081) (lf 83570937692184) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 1053958868151615572) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 8781623070961850581072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473723)) (node (node (lf 1253401) (lf 85769960865820) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 6051207670890045292552) (lf 17114325179) (lf 17114325179)) (lf 6510223393) (lf 3424633)) (node (node (lf 10625756950164750401552) (lf 8633995059783214399540) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1777861) (lf 7453151215494289850380) (lf 1777861) (lf 1777861)) (lf 62129856716849) (lf 1008906381149601846))) (node (node (node (lf 221195) (lf 819738701776470040) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 8265105217603160948794) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916691) (lf 8781541974282720559126) (lf 14295916691) (lf 14295916691)) (lf 3260687)) (node (node (lf 14161207443) (lf 810733701679185948) (lf 14161207443) (lf 14161207443)) (node (lf 3691405351) (lf 117655798071382) (lf 3691405351) (lf 3691405351)) (lf 15101272279) (lf 3162443)) (node (node (lf 88520954929301) (lf 819749697698054188) (lf 88520954929301) (lf 88520954929301)) (node (lf 17181311136) (lf 7010483398720960593928) (lf 17181311136) (lf 17181311136)) (lf 15772442787) (lf 123154362793995)) (node (node (lf 11208532131) (lf 9371909858729212428340) (lf 11208532131) (lf 11208532131)) (node (lf 15772262603) (lf 7010483400919983849484) (lf 15772262603) (lf 15772262603)) (lf 1859795) (lf 1008922873824018516))))) (node (node (node (node (node (lf 155653) (lf 1008923973335646294) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1008905280631341108) (lf 12013854883) (lf 12013854883)) (node (lf 1053955576194228418) (lf 7969732107153134878732) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 2007221)) (node (node (lf 42334217805837) (lf 7527109335172172431384) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1144016568390189114) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 7010483408616565243930) (lf 1728659) (lf 1728659)) (lf 3227927)) (node (node (lf 29139004497941) (lf 7527091322972686172188) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 123153356193888) (lf 34638307581975) (lf 34638307581975)) (lf 14564368537) (lf 3178833)) (node (node (lf 720660063086346376) (lf 918828890037256236) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624713411) (lf 7969714090555602108424) (lf 13624713411) (lf 13624713411)) (lf 195719848296484) (lf 837753102634795032))) (node (node (node (lf 1335443) (lf 128651921129578) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 1144013269855305780) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 936861435992506508) (lf 5903651740395191353366) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121147481)) (node (node (lf 647185) (lf 954846690732048408) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 112157703045196) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 7674737335355692335136) (lf 1761367) (lf 1761367)) (lf 3162407)) (node (node (lf 99516339626117) (lf 918820092736274460) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120606745) (lf 139646433427556) (lf 8120606745) (lf 8120606745)) (lf 630813) (lf 3457381)) (node (node (lf 15944730714125) (lf 94566053871660) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931077) (lf 6494019600652427411464) (lf 13758931077) (lf 13758931077)) (lf 129207851638955) (lf 954848891969896476))) (node (node (node (lf 11074117765) (lf 9371648634557661675544) (lf 11074117765) (lf 11074117765)) (node (lf 1351817) (lf 954863184614424630) (lf 1351817) (lf 1351817)) (node (lf 14027448519) (lf 7010501420816051503126) (lf 14027448519) (lf 14027448519)) (lf 140203773386943)) (node (node (lf 5435957261) (lf 1008889887468552216) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 1008922871475208276) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 7674701312056231444522) (lf 122610110881943) (lf 122610110881943)) (lf 3309873)) (node (node (lf 84023517546404981246148614) (lf 1008892085149630492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 7453115184498247565320) (lf 1564735) (lf 1564735)) (lf 17114587351) (lf 3408241)) (node (node (lf 4228112411) (lf 7822257255745224917044) (lf 4228112411) (lf 4228112411)) (node (lf 14564253893) (lf 8191327221019652587528) (lf 14564253893) (lf 14564253893)) (lf 61030076833839) (lf 963869285364187188))) (node (node (node (lf 9739988966106397196292) (lf 810731502521712664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167022243) (lf 1053942375879884854) (lf 129205167022243) (lf 129205167022243)) (node (lf 15101206735) (lf 7453340372176197894166) (lf 15101206735) (lf 15101206735)) (lf 3178761)) (node (node (lf 14027202705) (lf 7822194192156302082076) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1053958869091172436) (lf 12550824099) (lf 12550824099)) (lf 66526963769431) (lf 3309887)) (node (node (lf 1677910025) (lf 7527082324569524437036) (lf 1677910025) (lf 1677910025)) (node (lf 140200551866543) (lf 7305586267904576503816) (lf 140200551866543) (lf 140200551866543)) (lf 123709622460577) (lf 3187075)) (node (node (lf 123705863938193) (lf 8265096207105371308084) (lf 123705863938193) (lf 123705863938193)) (node (lf 1777801) (lf 5903633720499123699724) (lf 1777801) (lf 1777801)) (lf 974947) (lf 100064618807350)))) (node (node (node (node (lf 286731) (lf 117656804851798) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 98963563511860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 7674638245168773726220) (lf 44535388921869) (lf 44535388921869)) (lf 8121147479)) (node (node (lf 112710479126669) (lf 837753101628162072) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 954875278034370636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933397) (lf 8781370839695903424538) (lf 5704933397) (lf 5704933397)) (lf 3490073)) (node (node (lf 86321931657363) (lf 8633895967397272535068) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642742935) (lf 123153356210272) (lf 105015642742935) (lf 105015642742935)) (lf 14967005339) (lf 3490133)) (node (node (lf 972865490711134344) (lf 954857685848326188) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14161600707) (lf 6493992579054663139336) (lf 14161600707) (lf 14161600707)) (lf 13208400242012121219110) (lf 1008889888475185176))) (node (node (node (lf 1089541) (lf 6346382606463792283672) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 7822338321638029361206) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 7674539171474529533974) (lf 1695823) (lf 1695823)) (lf 2007277)) (node (node (lf 647199) (lf 9371900836136794882072) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 112158239932492) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 8191327234213792120864) (lf 52232775720983) (lf 52232775720983)) (lf 3309863)) (node (node (lf 6641530511650192507012) (lf 9371864809538799108124) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1414164371814629418) (lf 139646433427558) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 69825364418591) (lf 3408231)) (node (node (lf 88521223397517) (lf 6863008549512073887796) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630279) (lf 7453367386077380771848) (lf 1630279) (lf 1630279)) (lf 1062978719843958954) (lf 1008892084880637963))) (node (node (node (lf 13221798021) (lf 7895981166252251250712) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 8634040096878999814198) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 7305658333195195957270) (lf 14966972619) (lf 14966972619)) (lf 1153061708313116862)) (node (node (lf 3288604689) (lf 83570937593880) (lf 3288604689) (lf 3288604689)) (node (lf 1450129) (lf 1008922872817385556) (lf 1450129) (lf 1450129)) (node (lf 135804653068487) (lf 8191291210914331230250) (lf 135804653068487) (lf 135804653068487)) (lf 3473717)) (node (node (lf 118209782161559) (lf 1008892086491807772) (lf 118209782161559) (lf 118209782161559)) (node (lf 11732412989545260630046) (lf 5903624711100845686792) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1843297) (lf 3359091)) (node (node (lf 6375858207) (lf 837768494790950964) (lf 6375858207) (lf 6375858207)) (node (lf 1712327) (lf 6051198665889813790732) (lf 1712327) (lf 1712327)) (lf 140203773485231) (lf 1053941277911760948))) (node (node (node (lf 1188963496839159814) (lf 810731503863889944) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1053944578930204834) (lf 1144014369366933558) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15101206673) (lf 8781505945485701529622) (lf 15101206673) (lf 15101206673)) (lf 3293449)) (node (node (lf 1812127763) (lf 6715425576528734748700) (lf 1812127763) (lf 1812127763)) (node (lf 3557187605) (lf 1144030862041350228) (lf 3557187605) (lf 3557187605)) (lf 53332287332377) (lf 3227973)) (node (node (lf 1677893641) (lf 810742497772208172) (lf 1677893641) (lf 1677893641)) (node (lf 17248542897) (lf 8191029983444245594120) (lf 17248542897) (lf 17248542897)) (lf 1153045214564843680) (lf 3383707)) (node (node (lf 15100813465) (lf 954862084565925940) (lf 15100813465) (lf 15100813465)) (node (lf 99740291179273090748661770) (lf 7305586270103599759372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023669) (lf 102263642062906)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362843232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 98963563528244) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 6124994653782087483412) (lf 44535388872717) (lf 44535388872717)) (lf 8523800631)) (node (node (lf 112711552835717) (lf 918817893578801176) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 9371900864724097204300) (lf 3288719399) (lf 3288719399)) (node (lf 12544182333624451366932) (lf 8781397864592202580000) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3277083)) (node (node (lf 117108525670547) (lf 7527109337371195686940) (lf 117108525670547) (lf 117108525670547)) (node (lf 855784546461073558) (lf 9371999954911015813216) (lf 855784546461073558) (lf 855784546461073558)) (lf 14899822746) (lf 3162463)) (node (node (lf 10404098780955983101962) (lf 9371900847131911159852) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8338874188302428700867) (lf 6272640657369000624136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1630363545429098570) (lf 83571944325144))) (node (node (node (lf 4630585349) (lf 7822122132363240767512) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 8633995060882726027318) (lf 12282355879) (lf 12282355879)) (node (lf 7449747535) (lf 7010483406417541988374) (lf 7449747535) (lf 7449747535)) (lf 1720444884563640414)) (node (node (lf 1433745) (lf 8634040080386325397528) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1144026463994839116) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 7674611237864660615206) (lf 47834326425623) (lf 47834326425623)) (lf 3391789)) (node (node (lf 7822230220957683957892) (lf 954848889755303964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276715) (lf 1103463281961631756) (lf 105015911276715) (lf 105015911276715)) (lf 12913288357382309134366) (lf 3391851)) (node (node (lf 87971467575436) (lf 8264961099116549947444) (lf 87971467575436) (lf 87971467575436)) (node (lf 12027736550504384708614) (lf 7674737322161552801800) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15906480301) (lf 810742499986800684))) (node (node (node (lf 188423) (lf 774702706307989528) (lf 188423) (lf 188423)) (node (lf 96218878664867) (lf 8634085132875273601078) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 8781397859094644441110) (lf 16040845519) (lf 16040845519)) (lf 3187075)) (node (node (lf 10805715085) (lf 1143997876692369432) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 116555749556308) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 8781623065464292442182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359035)) (node (node (lf 7896026202252887867526) (lf 85769423978524) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 96114251522628260181950494) (lf 7969660047360073564168) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 53332690018337) (lf 3252619)) (node (node (lf 10625473221738958618640) (lf 8265060178308352278580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630345) (lf 7010429357724455305228) (lf 1630345) (lf 1630345)) (lf 1144045712696787118) (lf 918834388602028086))) (node (node (node (lf 1187977) (lf 7822239225953552613400) (lf 1187977) (lf 1187977)) (node (lf 26941055131661) (lf 8265096210403906191418) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 7674737329858134196246) (lf 14430150867) (lf 14430150867)) (lf 3162383)) (node (node (lf 14161191059) (lf 7896017197248293535772) (lf 14161191059) (lf 14161191059)) (node (lf 134152566751380) (lf 1008923972329013334) (lf 134152566751380) (lf 134152566751380)) (lf 123709622509781) (lf 3260743)) (node (node (lf 5972959257) (lf 7822239236948668891180) (lf 5972959257) (lf 5972959257)) (node (lf 17181425840) (lf 6051252706886319079432) (lf 17181425840) (lf 17181425840)) (lf 7181475939) (lf 3506559)) (node (node (lf 2617548835) (lf 963869283015376948) (lf 2617548835) (lf 2617548835)) (node (lf 129206509478091) (lf 8191029985643268849676) (lf 129206509478091) (lf 129206509478091)) (lf 2023651) (lf 112159246549068)))) (node (node (node (node (lf 1597573) (lf 123153356161035) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 1053941276905127988) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 8191029990041315360788) (lf 112713566560397) (lf 112713566560397)) (lf 17114783959)) (node (node (lf 918828891648401540) (lf 9371864807339775852568) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228243499) (lf 8634085144969901506636) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070630109332) (lf 7674701306558673305632) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3211553)) (node (node (lf 117108525703317) (lf 7822338307344378200092) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220062870) (lf 8053899364) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 794701) (lf 3514795)) (node (node (lf 12550643867) (lf 8634085127377715462188) (lf 12550643867) (lf 12550643867)) (node (lf 13758931139) (lf 7453232278088559411208) (lf 13758931139) (lf 13758931139)) (lf 130307900137643) (lf 819740903148535836))) (node (node (node (lf 9463472261) (lf 702645111598841880) (lf 9463472261) (lf 9463472261)) (node (lf 1450151) (lf 7896161326730020814902) (lf 1450151) (lf 1450151)) (node (lf 6375989319) (lf 7674566193072293806102) (lf 6375989319) (lf 6375989319)) (lf 141304358887647)) (node (node (lf 1695919) (lf 1008889886126374936) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 8634040113371674230868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511405016791359471638) (lf 8191246172719034187814) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3408175)) (node (node (lf 47830836387863) (lf 9371900838335818137628) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466155454618) (lf 6124949611188743929864) (lf 104466155454618) (lf 104466155454618)) (lf 123710025162959) (lf 3260783)) (node (node (lf 2214846487) (lf 819754095744565300) (lf 2214846487) (lf 2214846487)) (node (lf 14430036163) (lf 7674755336560062316552) (lf 14430036163) (lf 14430036163)) (lf 69826572574827) (lf 94567060668460))) (node (node (node (lf 1237127) (lf 7527082313574408159256) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 100063612010550) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396716465226540220432) (lf 7305703369191469744150) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3326211)) (node (node (lf 11879456905) (lf 1143997876692516888) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 116555749572692) (lf 12148170899) (lf 12148170899)) (lf 1777753) (lf 3522875)) (node (node (lf 1677910037) (lf 1144000075715624988) (lf 1677910037) (lf 1677910037)) (node (lf 12819292335) (lf 6124994647185017716744) (lf 12819292335) (lf 12819292335)) (lf 53332287299617) (lf 3449251)) (node (node (lf 88521223381137) (lf 918833287546896436) (lf 88521223381137) (lf 88521223381137)) (node (lf 14564237449) (lf 7674512144379207122956) (lf 14564237449) (lf 14564237449)) (lf 202317723713616) (lf 100064618643510))) (node (node (node (lf 352267) (lf 8633895965198249279512) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 1008908578629353530) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1761491) (lf 7674755344256643710998) (lf 1761491) (lf 1761491)) (lf 3293455)) (node (node (lf 12013756563) (lf 8633886960198017777692) (lf 12013756563) (lf 12013756563)) (node (lf 4228309031) (lf 1144031961552830550) (lf 4228309031) (lf 4228309031)) (lf 123709622509721) (lf 3195211)) (node (node (lf 88520954929289) (lf 819749698234925100) (lf 88520954929289) (lf 88520954929289)) (node (lf 4765294659) (lf 7231844327605877866504) (lf 4765294659) (lf 4765294659)) (lf 128658095751330) (lf 702645113813434392)) (node (node (lf 11476967587) (lf 1008905279289163828) (lf 11476967587) (lf 11476967587)) (node (lf 13893198019) (lf 7305631306099873546252) (lf 13893198019) (lf 13893198019)) (lf 1859763) (lf 116557293060180))))) (node (node (node (node (node (lf 286725) (lf 117656804687958) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 9371954894725486215220) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 8191102043237306908684) (lf 1679437) (lf 1679437)) (lf 2023543)) (node (node (lf 81000833945388945089052676) (lf 7822257240352062128152) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 7896161338824648720460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 7305631313796454940698) (lf 1744981) (lf 1744981)) (lf 3277079)) (node (node (lf 46731190542357) (lf 7822239228152575868956) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841255) (lf 1144037459110953056) (lf 105015642841255) (lf 105015642841255)) (lf 15101272217) (lf 3211601)) (node (node (lf 7969714099905612644488) (lf 7896161321232462676012) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14161584323) (lf 8781370829800298774536) (lf 14161584323) (lf 14161584323)) (lf 56631493189671) (lf 918817895927611416))) (node (node (node (lf 1597587) (lf 9060679792) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 8633913996089433210934) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697804) (lf 7010456384819777716246) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 206716307161176)) (node (node (lf 385035) (lf 8634031073187070640152) (lf 385035) (lf 385035)) (node (lf 91277957943850287122169894) (lf 112158239916108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106587207) (lf 7674755349754201849888) (lf 48934106587207) (lf 48934106587207)) (lf 3211559)) (node (node (lf 117108525670533) (lf 8633995046589074866204) (lf 117108525670533) (lf 117108525670533)) (node (lf 171531867439128) (lf 128650914381926) (lf 171531867439128) (lf 171531867439128)) (lf 1826911) (lf 3506533)) (node (node (lf 1946378261) (lf 94566053888044) (lf 1946378261) (lf 1946378261)) (node (lf 14295801989) (lf 7674611221371986198536) (lf 14295801989) (lf 14295801989)) (lf 1071986469458690250) (lf 963856091224653852))) (node (node (node (lf 13221601413) (lf 6715389545532692463640) (lf 13221601413) (lf 13221601413)) (node (lf 1450121) (lf 9371900852629469298742) (lf 1450121) (lf 1450121)) (node (lf 14966989007) (lf 7305649325995941199894) (lf 14966989007) (lf 14966989007)) (lf 1153061708850118878)) (node (node (lf 2214731785) (lf 9371954879332323426328) (lf 2214731785) (lf 2214731785)) (node (lf 1450159) (lf 1008922871609426004) (lf 1450159) (lf 1450159)) (node (lf 119311441649815) (lf 7674728333653995716650) (lf 119311441649815) (lf 119311441649815)) (lf 3375413)) (node (node (lf 84023517546408279848181766) (lf 1008892085283848220) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216705591) (lf 7674476113383164837896) (lf 69823216705591) (lf 69823216705591)) (lf 17114587343) (lf 3441009)) (node (node (lf 6375596059) (lf 8264979113515059462196) (lf 6375596059) (lf 6375596059)) (node (lf 1630405) (lf 5534689831825006821388) (lf 1630405) (lf 1630405)) (lf 69826438324303) (lf 1008905281637974068))) (node (node (node (lf 9739988966106397196292) (lf 810731502655930392) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654370) (lf 1053942376416755766) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15101206733) (lf 7674701301061115166742) (lf 15101206733) (lf 15101206733)) (lf 3211529)) (node (node (lf 7674638256168252833928) (lf 8264916049926136627228) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 9371999948313946046548) (lf 12550824083) (lf 12550824083)) (lf 53332287348761) (lf 3350935)) (node (node (lf 48929945346057) (lf 7822230229749414133804) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200551833775) (lf 7453160220494521352200) (lf 140200551833775) (lf 140200551833775)) (lf 1153045214564909264) (lf 3219847)) (node (node (lf 15100813469) (lf 954862083760619572) (lf 15100813469) (lf 15100813469)) (node (lf 972891882010476680) (lf 6124994649384040972300) (lf 972891882010476680) (lf 972891882010476680)) (lf 811091) (lf 1144014369970962486)))) (node (node (node (node (lf 548875) (lf 1144031962157006934) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 98964100382772) (lf 1351717) (lf 1351717)) (node (lf 5167996997) (lf 7969786150348663422988) (lf 5167996997) (lf 5167996997)) (lf 8121147447)) (node (node (lf 112711552868493) (lf 7822338305145354944536) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 8634031101774372962380) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973385285) (lf 7010510433512864399392) (lf 5973385285) (lf 5973385285)) (lf 3162395)) (node (node (lf 99516071190675) (lf 819740901605031964) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322663) (lf 1144037459110969440) (lf 135802505322663) (lf 135802505322663)) (lf 14966939803) (lf 3359063)) (node (node (lf 972865490711117960) (lf 8634031084182186917932) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15235342531) (lf 7231862342004387381256) (lf 15235342531) (lf 15235342531)) (lf 13208400238163494748198) (lf 83571944226840))) (node (node (node (lf 872488965) (lf 6641530511643681980440) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 8265060179407863906358) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 8781343815899115896854) (lf 5436465227) (lf 5436465227)) (lf 17181868268)) (node (node (lf 647215) (lf 8265105198911463276568) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1053954470507790412) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 7010510435711887654948) (lf 48934106488855) (lf 48934106488855)) (lf 3326247)) (node (node (lf 7822122132367603810436) (lf 7896161312436369653788) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1414164371814629402) (lf 128650914431082) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 12913288357932668993614) (lf 3424615)) (node (node (lf 86322065875085) (lf 7527091336166825705524) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687948871) (lf 7674728314962298044424) (lf 56630687948871) (lf 56630687948871)) (lf 1071985919098699946) (lf 85770967482396))) (node (node (node (lf 7231862348606289805445) (lf 8264916047727113371672) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831894059) (lf 963870383869182006) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 7674593214670058078230) (lf 16040714443) (lf 16040714443)) (lf 17249067233)) (node (node (lf 5436088337) (lf 1143997876692353048) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 9371954912317672259668) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 8781587021274110623786) (lf 122609976533143) (lf 122609976533143)) (lf 3522869)) (node (node (lf 118209782145171) (lf 9371954881531346681884) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732696719070832541742) (lf 6051198663690790535176) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 6510338137) (lf 3391859)) (node (node (lf 1318945) (lf 9371783757939645825076) (lf 1318945) (lf 1318945)) (node (lf 14027382921) (lf 6124985642184786214924) (lf 14027382921) (lf 14027382921)) (lf 139654017663182) (lf 98965107114036))) (node (node (node (lf 10268778629) (lf 9371756720948718764056) (lf 10268778629) (lf 10268778629)) (node (lf 1053944579064422562) (lf 8265060181606887161914) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1008921229322190992) (lf 7453367393773962166294) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326217)) (node (node (lf 10134659219) (lf 6862999529118679597084) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 1008923970986836054) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 66526426865689) (lf 3162439)) (node (node (lf 5972893717) (lf 810742498443296812) (lf 5972893717) (lf 5972893717)) (node (lf 17248542881) (lf 8781325793804024987656) (lf 17248542881) (lf 17248542881)) (lf 1153045214162190496) (lf 3408255)) (node (node (lf 15100813457) (lf 954862085102796852) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 7453160222693544607756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2007267) (lf 1144016568994218042)))) (node (node (node (node (lf 1106053) (lf 123154362925152) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 98964100399156) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 7305586274501646270484) (lf 114912724082885) (lf 114912724082885)) (lf 7986798679)) (node (node (lf 112711552966797) (lf 918817893713018904) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 8265105227498765598796) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 7674611234566125731872) (lf 119311307530389) (lf 119311307530389)) (lf 3293467)) (node (node (lf 117110136283283) (lf 8264979100320919928860) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 123153356292192) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14094516378) (lf 3277151)) (node (node (lf 10404224882845061103626) (lf 8265105209906579554348) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1613893) (lf 7010510420318724866056) (lf 1613893) (lf 1613893)) (lf 1630363545429098538) (lf 83571944390680))) (node (node (node (lf 2483134469) (lf 7895909108658213191704) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 918834387058524214) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 7231844335302459260950) (lf 5302214727) (lf 5302214727)) (lf 1720444884563640382)) (node (node (lf 1695889) (lf 963853890657894424) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 8265105231896812109908) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 7305766428382346068006) (lf 52232641372183) (lf 52232641372183)) (lf 3440941)) (node (node (lf 7822230220957885309060) (lf 8634031075386093895708) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015911276699) (lf 5460866824533992112136) (lf 105015911276699) (lf 105015911276699)) (lf 15101321431) (lf 3441003)) (node (node (lf 86321998758028) (lf 819754094939258932) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027736550504854511622) (lf 7969885227341442498568) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 130307833036972) (lf 819749693805658119))) (node (node (node (lf 319495) (lf 774702706844860440) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 1008906379606097974) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 7231889371298733047830) (lf 1712209) (lf 1712209)) (lf 3227907)) (node (node (lf 11879456909) (lf 1053925883742339096) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 116556286427220) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 8781650087062056714310) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391803)) (node (node (lf 963870386017198214) (lf 85769960849436) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819325111) (lf 5682272789415183171592) (lf 12819325111) (lf 12819325111)) (lf 53332689952801) (lf 3375481)) (node (node (lf 10625756950164884652056) (lf 918833286741590068) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14564335813) (lf 7231790286609372577804) (lf 14564335813) (lf 14564335813)) (lf 139654017433774) (lf 954863185621057590))) (node (node (node (lf 1253513) (lf 7896026202248525037592) (lf 1253513) (lf 1253513)) (node (lf 24741897609229) (lf 8634031091878768312378) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 7969885235038023893014) (lf 1745107) (lf 1745107)) (lf 3211535)) (node (node (lf 10403111059) (lf 8264952078723155656732) (lf 10403111059) (lf 10403111059)) (node (lf 134152566636692) (lf 9371954913417183887446) (lf 134152566636692) (lf 134152566636692)) (lf 14564384981) (lf 3293511)) (node (node (lf 5972893705) (lf 8264961094718503436332) (lf 5972893705) (lf 5972893705)) (node (lf 17181425824) (lf 6125039683181291503624) (lf 17181425824) (lf 17181425824)) (lf 7181492323) (lf 3539327)) (node (node (lf 2885984291) (lf 963869283149594676) (lf 2885984291) (lf 2885984291)) (node (lf 13758980291) (lf 8781325796003048243212) (lf 13758980291) (lf 13758980291)) (lf 2023635) (lf 112159246712908)))) (node (node (node (node (lf 1204359) (lf 1144037459715145824) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 9371999930721760002100) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871693) (lf 8191246162823429537812) (lf 130305886871693) (lf 130305886871693)) (lf 17114783927)) (node (node (lf 918828892453732493) (lf 7896161310237346398232) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7449468971) (lf 1008918474234003532) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 8781505950983259668512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244321)) (node (node (lf 99516071190661) (lf 7896125283639350624284) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421721) (lf 139646433280100) (lf 3691421721) (lf 3691421721)) (lf 794653) (lf 3375461)) (node (node (lf 12550627475) (lf 1008900882047959084) (lf 12550627475) (lf 12550627475)) (node (lf 14295802051) (lf 7674593206973476683784) (lf 14295802051) (lf 14295802051)) (lf 131407411962059) (lf 918820090991050759))) (node (node (node (lf 10000343173) (lf 8633778871607937433624) (lf 10000343173) (lf 10000343173)) (node (lf 1368201) (lf 8265096208204882935862) (lf 1368201) (lf 1368201)) (node (lf 7449731143) (lf 7969714098252183502870) (lf 7449731143) (lf 7449731143)) (lf 140204310388959)) (node (node (lf 113261375783046) (lf 1008889886260592664) (lf 113261375783046) (lf 113261375783046)) (node (lf 1450033) (lf 963886876006727764) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 8781541983078813581350) (lf 119311441748119) (lf 119311441748119)) (lf 3178801)) (node (node (lf 47832447000599) (lf 8265105201110486532124) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466155389082) (lf 6272523563778688778248) (lf 104466155389082) (lf 104466155389082)) (lf 140202833862871) (lf 3285391)) (node (node (lf 4228128799) (lf 819754096281436212) (lf 4228128799) (lf 4228128799)) (node (lf 14430101703) (lf 7969903241739952013320) (lf 14430101703) (lf 14430101703)) (lf 69826572574823) (lf 819754097288069172))) (node (node (node (lf 1368199) (lf 7822230218754297856024) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 1053942375477198902) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396716473473078771728) (lf 8781442895090918227990) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3350935)) (node (node (lf 14026940553) (lf 6641602571436743295004) (lf 14026940553) (lf 14026940553)) (node (lf 12550856883) (lf 116556286443604) (lf 12550856883) (lf 12550856883)) (lf 53332287348821) (lf 3162431)) (node (node (lf 18143619768329) (lf 1053928082765594652) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114325175) (lf 6493929528659879837704) (lf 17114325175) (lf 17114325175)) (lf 123710025179345) (lf 3473785)) (node (node (lf 10805813401) (lf 918833288083767348) (lf 10805813401) (lf 10805813401)) (node (lf 1613961) (lf 7969660049559096819724) (lf 1613961) (lf 1613961)) (lf 202317723713584) (lf 100064618659894))) (node (node (node (lf 614411) (lf 819738702581776408) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 1008908579166224442) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134467) (lf 8191327228716233981974) (lf 14430134467) (lf 14430134467)) (lf 3326223)) (node (node (lf 14161240211) (lf 810733702350274588) (lf 14161240211) (lf 14161240211)) (node (lf 4228309015) (lf 123152148234336) (lf 4228309015) (lf 4228309015)) (lf 14564384921) (lf 3244363)) (node (node (lf 119307817394327) (lf 8264979109117012951084) (lf 119307817394327) (lf 119307817394327)) (node (lf 5033730115) (lf 7305631303900850290696) (lf 5033730115) (lf 5033730115)) (lf 195719848542276) (lf 774702707851493400)) (node (node (lf 12013838499) (lf 1008905279423381556) (lf 12013838499) (lf 12013838499)) (node (lf 129206509461699) (lf 7453205258689818394636) (lf 129206509461699) (lf 129206509461699)) (lf 1728691) (lf 116557293076564))))) (node (node (node (node (node (lf 548869) (lf 117656804704342) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 98962892423220) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 7674611223571009454092) (lf 44535388921925) (lf 44535388921925)) (lf 8523817079)) (node (node (lf 81000834017446539126980612) (lf 7896044216647034552344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 8265096220299510841420) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972369477) (lf 7453205266386399789082) (lf 48933972369477) (lf 48933972369477)) (lf 3293463)) (node (node (lf 46732801155093) (lf 8264961085922410414108) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841239) (lf 1053965465221382240) (lf 105015642841239) (lf 105015642841239)) (lf 1008925627905638552) (lf 3244369)) (node (node (lf 972865490711134356) (lf 8265096202707324796972) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15235326147) (lf 6125057697579801018376) (lf 15235326147) (lf 15235326147)) (lf 61029808136231) (lf 954846692946640920))) (node (node (node (lf 1597603) (lf 139647037456496) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 837769593765707830) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062962225558880396) (lf 7231817313704694988822) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2105589)) (node (node (lf 385031) (lf 954846691403137048) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 1144026463994675276) (lf 11879702699) (lf 11879702699)) (node (lf 48934106587159) (lf 8781559994178788212768) (lf 48934106587159) (lf 48934106587159)) (lf 3227943)) (node (node (lf 117110136348821) (lf 918820093407363100) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 1144042956669141094) (lf 1531963) (lf 1531963)) (lf 69825498701911) (lf 3539301)) (node (node (lf 1946329101) (lf 94566053969964) (lf 1946329101) (lf 1946329101)) (node (lf 117111747289221) (lf 8781442887394336833544) (lf 117111747289221) (lf 117111747289221)) (lf 1071986469458690218) (lf 1008892084880637959))) (node (node (node (lf 11074183301) (lf 7527046284777389129752) (lf 11074183301) (lf 11074183301)) (node (lf 96768164659336) (lf 8265105215404137693238) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040730831) (lf 6272640665065582018582) (lf 16040730831) (lf 16040730831)) (lf 1153061708850118846)) (node (node (lf 3288473609) (lf 83569729634328) (lf 3288473609) (lf 3288473609)) (node (lf 1450157) (lf 8634085149367948017748) (lf 1450157) (lf 1450157)) (node (lf 135804250415255) (lf 7674737340853250474026) (lf 135804250415255) (lf 135804250415255)) (lf 3391797)) (node (node (lf 84023517546408279781031942) (lf 8634085118581622439964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705583) (lf 7969624018563054534664) (lf 69823216705583) (lf 69823216705583)) (lf 140202699579599) (lf 3457393)) (node (node (lf 4228112407) (lf 837768493582991412) (lf 4228112407) (lf 4228112407)) (node (lf 13356277897) (lf 5682263784414951669772) (lf 13356277897) (lf 13356277897)) (lf 110621361574202983892762670) (lf 98965107015732))) (node (node (node (lf 1188959098322862084) (lf 8633886957998994522136) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1053937981860438178) (lf 9371999931821271629878) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14027432081) (lf 7969849206241004863510) (lf 14027432081) (lf 14027432081)) (lf 3227913)) (node (node (lf 1204243) (lf 774704905868115996) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 116556286525524) (lf 1482805) (lf 1482805)) (lf 66526426882073) (lf 3547567)) (node (node (lf 5972893719) (lf 7896017206044386557996) (lf 5972893719) (lf 5972893719)) (node (lf 1144019321196298414) (lf 7674521149379438624776) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1013431976446263456) (lf 3416479)) (node (node (lf 10805780625) (lf 954862083894837300) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 7010438364923710062604) (lf 1663051) (lf 1663051)) (lf 811059) (lf 954865384644313146)))) (node (node (node (node (lf 286739) (lf 1144031961552699403) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 1144013269855141940) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 8191327223218675843084) (lf 42336231399437) (lf 42336231399437)) (lf 8523800679)) (node (node (lf 95118293049477) (lf 7896125281440327368728) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 954875278705459276) (lf 1433647) (lf 1433647)) (node (lf 5973385237) (lf 7305658338692754096160) (lf 5973385237) (lf 5973385237)) (lf 3195163)) (node (node (lf 117108257235091) (lf 819740902141902876) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322647) (lf 1053965465624068192) (lf 135802505322647) (lf 135802505322647)) (lf 14899888330) (lf 3490135)) (node (node (lf 1269787) (lf 954857686519414828) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 7305649318299359805448) (lf 14161633475) (lf 14161633475)) (lf 1925227) (lf 83571944243224))) (node (node (node (lf 1409359877) (lf 6715317487938654404632) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 918834386253217846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 6051252714582900473878) (lf 5436465223) (lf 5436465223)) (lf 2089087)) (node (node (lf 81605370723245044590002182) (lf 963853889852588056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1053954471044661324) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 7969759141945038684196) (lf 52232641470535) (lf 52232641470535)) (lf 3162411)) (node (node (lf 7822230220957885309074) (lf 8265096193911231774748) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1414164371814563866) (lf 1144042956669255786) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 12913153249393488019486) (lf 3457383)) (node (node (lf 88521223348365) (lf 7822239241346715402292) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027664488512300269574) (lf 8781532959386884407304) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15906726093) (lf 85770967498780))) (node (node (node (lf 1105927) (lf 774702705636900888) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 9371909859828724056118) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 7969741119849947774998) (lf 14966972615) (lf 14966972615)) (lf 2105599)) (node (node (lf 5436219409) (lf 1053925882802782232) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 116555078467668) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 8781623050071129653290) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178809)) (node (node (lf 819738705199775878) (lf 85768752889884) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11732696719070832541726) (lf 6124985639985762959368) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 6510338129) (lf 3424627)) (node (node (lf 53328528777241) (lf 7822338320538517733428) (lf 53328528777241) (lf 53328528777241)) (node (lf 1777863) (lf 6272559594774731063308) (lf 1777863) (lf 1777863)) (lf 139654017663150) (lf 98965107179572))) (node (node (node (lf 1122437) (lf 6863008534118911098904) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 918836586618650682) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 7674728322658879438870) (lf 1728595) (lf 1728595)) (lf 3195149)) (node (node (lf 10403094675) (lf 7527082315773431414812) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 8634085150467459645526) (lf 99517816152213) (lf 99517816152213)) (lf 66526963769369) (lf 3211591)) (node (node (lf 2214797321) (lf 810742498980167724) (lf 2214797321) (lf 2214797321)) (node (lf 17248428193) (lf 5903651732698609958920) (lf 17248428193) (lf 17248428193)) (lf 1859683) (lf 3441023)) (node (node (lf 1008894837687255184) (lf 9371900851529957670964) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 113813212455107) (lf 7674521151578461880332) (lf 113813212455107) (lf 113813212455107)) (lf 2007251) (lf 1008918473160097799)))) (node (node (node (node (lf 1204357) (lf 123153356161031) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 1144013269855158324) (lf 12148056227) (lf 12148056227)) (node (lf 130306155323595) (lf 7674521155976508391444) (lf 130306155323595) (lf 130306155323595)) (lf 7986798647)) (node (node (lf 774704907479523460) (lf 918817894384107544) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449485359) (lf 1008918473428697164) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 7305766425083811184672) (lf 119311307415701) (lf 119311307415701)) (lf 3326235)) (node (node (lf 86321931657349) (lf 8633913981795782049820) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107989974220161174) (lf 1144037459111051360) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 122059885199514) (lf 3318163)) (node (node (lf 102814874558611) (lf 963864886311043116) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 7231871349203642138632) (lf 55531042086981) (lf 55531042086981)) (lf 1630361895557480490) (lf 1143997877296545816))) (node (node (node (lf 4630618117) (lf 8264843990133075312664) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 918834387595395126) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 7305631311597431685142) (lf 6375989323) (lf 6375989323)) (lf 1720444884563509310)) (node (node (lf 1433735) (lf 963853891194765336) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 963886875201421396) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 7969849215037097885734) (lf 65426780905495) (lf 65426780905495)) (lf 3457325)) (node (node (lf 1237015) (lf 954848890426392604) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 5534653800828964536328) (lf 105015911211163) (lf 105015911211163)) (lf 15101321423) (lf 3457387)) (node (node (lf 87971467526284) (lf 819754095073476660) (lf 87971467526284) (lf 87971467526284)) (node (lf 98531217821735768159698950) (lf 8191246156226359771144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1957999) (lf 819749699241558060))) (node (node (node (lf 581639) (lf 9371720692151699734552) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 1008906380142968886) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192781) (lf 7305676347593705472022) (lf 62128917192781) (lf 62128917192781)) (lf 3252619)) (node (node (lf 14026940557) (lf 9371999915328597213208) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 1144030862041186388) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 8781623067663315697738) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440955)) (node (node (lf 963870385950048390) (lf 1144000075715608604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819325103) (lf 5903633718300100444168) (lf 12819325103) (lf 12819325103)) (lf 6510288977) (lf 3408249)) (node (node (lf 10625756950164884619280) (lf 918833286875807796) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1712325) (lf 7305577262904345001996) (lf 1712325) (lf 1712325)) (lf 1144045712696787118) (lf 963870384875814966))) (node (node (node (lf 106507) (lf 8264961083723387158552) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 954865383637680186) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 8191246163922941165590) (lf 14295916739) (lf 14295916739)) (lf 3244303)) (node (node (lf 12013723795) (lf 810733701544968220) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 117654590095446) (lf 1499191) (lf 1499191)) (lf 119311441764505) (lf 3342663)) (node (node (lf 84628054144109948558278664) (lf 8633895976193365557292) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 140750240481440) (lf 6272613635771236352008) (lf 140750240481440) (lf 140750240481440)) (lf 15772442819) (lf 117656804573195)) (node (node (lf 2886000675) (lf 8634040095779488186420) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 6125039685380314759180) (lf 129206375243971) (lf 129206375243971)) (lf 2023603) (lf 963886877550231636)))) (node (node (node (node (lf 1335431) (lf 9060679780) (lf 1335431) (lf 1335431)) (node (lf 12148056197) (lf 98964100481076) (lf 12148056197) (lf 12148056197)) (node (lf 130305886822541) (lf 7674755343157132083220) (lf 130305886822541) (lf 130305886822541)) (lf 16577650871)) (node (node (lf 253969) (lf 8265096191712208519192) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 1008918474770874444) (lf 4228243495) (lf 4228243495)) (node (lf 1098995421161226388) (lf 7453367399271520305184) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277089)) (node (node (lf 117108257235077) (lf 8265060165114212745244) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120623157) (lf 128650914381924) (lf 8120623157) (lf 8120623157)) (lf 696397) (lf 3391845)) (node (node (lf 102265051635858) (lf 1008900882584829996) (lf 102265051635858) (lf 102265051635858)) (node (lf 117111747289283) (lf 8191102041038283653128) (lf 117111747289283) (lf 117111747289283)) (lf 131407411962027) (lf 918820094950866972))) (node (node (node (lf 11074084997) (lf 702645112269930520) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 954863183272247350) (lf 11879620745) (lf 11879620745)) (node (lf 7449862223) (lf 8781370837496880168982) (lf 7449862223) (lf 7449862223)) (lf 140204310388927)) (node (node (lf 1187857) (lf 8634085116382599184408) (lf 1187857) (lf 1187857)) (node (lf 1369121227842879504) (lf 963886876543598676) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610110881991) (lf 8191327237512327004198) (lf 122610110881991) (lf 122610110881991)) (lf 3211569)) (node (node (lf 84022336846697872777953286) (lf 963856088875843612) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816283967642) (lf 6493884492663606050824) (lf 102816283967642) (lf 102816283967642)) (lf 140202833862863) (lf 3309935)) (node (node (lf 6375612447) (lf 9371765743541136310324) (lf 6375612447) (lf 6375612447)) (node (lf 963883583311200390) (lf 8781559980984648679432) (lf 963883583311200390) (lf 963883583311200390)) (lf 62129856897071) (lf 918833289090400308))) (node (node (node (lf 1630343) (lf 7896017195049270280216) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 100063612026934) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448525) (lf 7231979443291280621590) (lf 14027448525) (lf 14027448525)) (lf 3482023)) (node (node (lf 11879587985) (lf 6715389547731715719196) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 1144030862041202772) (lf 12282388643) (lf 12282388643)) (lf 66526426882133) (lf 3244351)) (node (node (lf 2214797335) (lf 85769960947740) (lf 2214797335) (lf 2214797335)) (node (lf 17114325167) (lf 7010438362724686807048) (lf 17114325167) (lf 17114325167)) (lf 123710025179297) (lf 3506553)) (node (node (lf 123705863938201) (lf 9371864822732938641460) (lf 123705863938201) (lf 123705863938201)) (node (lf 1777873) (lf 8191020978444014092300) (lf 1777873) (lf 1777873)) (lf 1657386792661942320) (lf 1053942377423388726))) (node (node (node (lf 1155085) (lf 819738703118647320) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 102262635266106) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 8781650060673777647638) (lf 14430134419) (lf 14430134419)) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 810733702887145500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 1053965465221365856) (lf 3691307031) (lf 3691307031)) (lf 15101272277) (lf 3260747)) (node (node (lf 119307280507017) (lf 7822338316140471222316) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033746499) (lf 7453205256490795139080) (lf 5033746499) (lf 5033746499)) (lf 195719848542244) (lf 810731504870522904)) (node (node (lf 15235063971) (lf 8634085131775761973300) (lf 15235063971) (lf 15235063971)) (node (lf 15772278987) (lf 7674566187574735667212) (lf 15772278987) (lf 15772278987)) (lf 1108019663920054450) (lf 116557293224020))))))
set_option maxRecDepth 524288 in
private def p28967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba639e87148d3f1cf434f46bb8eca1ba22f4c7510bd1196e3a585e8854b1aec15240138cb6004a32ac65500253816062806380a2018a701c32903860a6c1a54d4180aa35026afc0eb00a6357a11ac05d0469126e300849a829f016c0a7415580b605520abc05b02ad054e02d815282a3016c0a844a18c02128224ec601093912663008498893f180424f42f38c060bca17ac60305e930863018c2099b7017466d4dab85723642031cdab00c5356602d81791ab101ae2ad806a9c0315dc01446b78e921ada6c2c0c71b0937fe0698099012e37dc0f74dfd80b605ec0a74dfb8b660a1a6fcc0cb057d1afe17d86a68d631afc3584df78ca2338a6fac5b3084137ce2af81ee877f017c1df4df19ada1b7a6f7c5491b7f11ec28a46e38e2e1b8a6dec0c71b7d1a9e14f805503861a9c6de4ded85fe1aaa380c6e50e011a363b1868c8de305cc0eb467980aa1bc2057c679015d37ae282856c9bd3038c6f3c443017937960718de3888a02f206dc0db01791a9e35386de9bc3176422d4ddf8dda198a32ec05100fa19746bb4cfd80a233f2160c5d9058135e66bc81d69b930dfc6e44ddd80a205bc0318005044d35a66b480ae9a830a646a04ddb81c635aa6ecc6ef0df71d9437d4d6b854e02f2378c2fb045d19de06f81ee8a6718c42994673815e35ac0a04065815e19cc33b87630ea6198c3788065000e0eba6eac0af0ce619dc3b187530cc61bc46ea83ae9baf13e42b64d8b80ba0aa405e406b80d6362c0eb4dd5800e019a6e9c3030d55374606f80bc9b9f0c0c3694dcd88ce02f267ec2c119fa35026bbc42d00a235da6e5c2b304d919f633e80ae9b9316441f64dc79b121c1a6d2c15d1b49371633980ae8ccf199c3a986c10581370e028806a9b8302bc33987630cc6019a6a1cd43045136fe0b186aa8e9b1d9c3a685e89b6f01446db4dbd86520d2a6ddcd890d8136e669e806a9b6f00c40314db582ba031414986aa9b6701440324d5780a200cc03246ab80a235c438b86ab044e003c0028d569ae3014433586871ae135a66b4822c9b6318c41a846e18e7a1b826d7c2ab06cd36b602d84c302a11bae3a986ea8def1b9437b46758cea02ba6d5cd8b03a536a66c48670849f01ec1274da78eda1b563b386d49b4b014406281bb03a604fc6bccd6d0d390a0e06a82831af1368e0ee81b0914b0804157826c907b20f40818107126920f6452810910791d663ad87588cf719ec057477386860dd2387c70f0e361dca6d0c23306291a9e3a986a71a81367e0f283769b3b184429386369b370c5411b83729b3321ec19189b89b2f34ec1bc4d9585a60d141964d3b81a634ea3b4c76b0ed234aa6c9c0e11b23111c05e46af8ec61aba6c7c1f70b0e08ba6c6c7530d4d362e34e8d898ea6199a6c2c0551b09361e0ae81d28da7014c0578d6b028d1af63b586d28ca7094435786530d79361601780628cdf1d943374d8395e21c726c0c57f1aa317a46a8871c9af3010c04b4d699ad21a9a6b2c1e506f1256e02a8d788d4716ec4ad465d8dee02bc32e867c8cb31a8c35586530cb2198c37a8d649aff19dc0574d659aca019a6bec7530de135ee35587170de935e60fb82289aef0dfc1d84d7586fe12d41db4d73856209b2341c1631ac1195e02980c702c602bc33986770ca6195c33186831ae3018c001813e8d7f1d9435f4d6f888202f26b3cd67015d35b63a986829ad71a0c6b4c7530ced359e33c8cf5027d1b0e32c86c29acb001c1d84d3b835e34ea367c6cf0cff1d8c33f4d6380a600c4062815d1ac3018c69ec0af1a7a198a349c73d0d25354e6a986a29abf070409f46bd8d7a0afa6aec7630d451a3e3b2868e8ddb1d8c3764d4f815e353c33d4d5b86ce0aac1bc4d5981da053a342c6850e7a1aa26abc13f00c6355633f8d538ec6198a6a8c76b0e95353e1138d4d8cb21aaa6a5c1e50ad5352615a83189a8f1db4399c7670e65351606681d29a871aac05786590cf535060fb82269a7f0afc05786bd1a7b1d8c3394d3b8082025a3a3c7710bba197e32f87469a73181c31a8cdf99be189269bc4550841347630083a10931081668e86d28407080c10285fe9a6b079c699c2cb06f134c603881e7031534be0a583189a5b022c2144d2b8c0e18da363c7670d8d34a608c8d278c060b541794d2589fa1352691c6130c6d348608d81b09a3f180423984f70236126a68ec76b0d89262628c89888e9f1d3c2f4468b81c20de2330c6610d15346e0f2856c8e1b1dac3864d1986760cf417182668d931d6c3644d17804600942bd41e38116078c0d94d1583c2022c0d94d138c32139409e84b89a2317b43164d0f85620992686c2af04cd342e2d783f90841342631985db0ed21dac3a04d0786760cfc0fd8d058562099a681c3590675340626684c901fd0bc630182f099ff05e4076812a99fb1a8c3b186bc8dbb1d8c36e4cfb8c9e18b267cc0b503dd33de3798cf58e7a1a12610c2d705e107fe05c802883fb07f40ff85fe983b114c05e4c1b9842306c2568c1c99e703640bd81ee8e271d8c3894cf181da04b226bc2ad0ba9134626b85f509a133be328862c99db0f042684ceb8bde18b2674c20104c9339e3ab871f8ece1c7a672c5ef19c716cc3164ce188c611ac05e4cdf8eaa2bc63b58768957b2af456484df15e12af627184e91579337623b84790051336e10082af0469) (ReplayFast.packedGroup 6 0x18927b7c4731edb187c2ff4f6b8ae615f27a1c61d06ba3d0a7b4c5931a8e18ca7b3c6070c493d961fc84269ec7187c2674f618c520fcc2124f5f8b763b662b98ed90b253d762dc85750b253d6e2d9809505113d6615e85dc995b1c6c3a24c6f85fa32b2635c70d0971314e0f5837497df31ac17d8c5297d331bc5f7840717d131be205840f18dd3d5e14c86f8980b0f7424c4bf397e60bfc6024f55857a09f27a9c1eb06f13d4657886349e9f140c24d4f4d80ea062a7a5c7230d953d262798ebe9e8f15cc2bf4f4588ea14527a1c64f0c913d0639786d89e7f07740d94f3d858e0de2103c207041217fa79dc5ff04120cfa79cc4531e6f190c2ea4f35886a0dfc1db8dd907d93cce2af85489e63038c2364f2f88720dfc2c383b6876b161c1da4f2d80fa10dc37c4f2b823a0bd2140c0d50502026a794c337033d3c9e30786349e4b10643164f23854e09fc790c1fb04c91da63b487549e3f0eec0144f1380b63c4a78ec47b1d4d3c6e2b985809e33102c2038bd49e2f177478ac65f0eb9399e73383ae82cb2f740b28bc49e27017c2684f1181c2034c5ed4ddf885e377c1da4f0f805a3c3620580849e17161c5f54f09808e04c20c8c1c101d60642783c2b101793c162d785a69e0703a40758bc68ce7014c3394f01809600a277fc0b50166190c2e946b1859216cc0468288849f0a4415f86b1049d094614881f504e2094277ec0f502ad3bee19b8d0e9df30d5416e83389def02540db4ef39de60de277ac45309ad3b6e0f58eda9de738bc2b64ef185fa313a777c5710afd3bb62c587170e3936062b88d809dd7086c1784ee982320bca773c12105e53b9623d8510826b03bc0cf412f826a005c0974ee38b7618d2770c3431b393b7e23a8d1c9dbb11d424c4edb8ada15a41bc8e2f06e93b662be871b0e693b5e23a849a9dab07ac328856c9da70fe47284ed188ea0e8424f4ecf89fe126a766c475093d3b2e16b82f29d93187c26c4ec785aa3ad2762c61f062d3b0e32885649d8301d40c64ebf88e6126a75ec4651a153aee0cd8eb987f2145275bc4ff09313ad630f814b062d3ace3288eb18c0618b2757c65103ca0dd2756c3f90a1d3aae30f814b09fa134a754c61f029613dc2694ea783361442752c21b18413a8e10d8e449d430e542be4e9f824a127a74ec46708493a6e23a850e9d3317ac3164e978236126a74ac3f90a1e17bc6e24e9388aa3a4627f85649d1f09742d34e8d8c0218b2745c25d06713a2616b83389d0f0b441984e858eb21cd2741c2c706e53a06320833a9cff15cc2cb4e7d85620cdc1b34e7b80aa1bd46be8d4d1afe002c1144e7980fa10e437c4e7781a602f22f4c58b0e5217a21a9c32906a539d633786ee9817032406080c7181539ce1d88ddf9bbe019a738c0e11bc533de02984b50e7a33dc0a34e6f852a0d2a736c0331cd7031c0334e698cf61b8c1a54e679bbe36ca732c2ad088e1742731c0f51bf939862a08e5f88f6143a72ec0f5033d396e2d984269cb30bf409f4e578a0a159a72ac0fb05ae067a729c1c7060604fa728c47b0a6a143a727c14f02ae130c0c64e4d81de06a40cf4087818600dc20980869c97067c07e850e9a9f01e402a829f0386353a700c5791c010e361818e0287170e341c585fe9c931bdc1d74e4783e636dc6a982269c8b0b541784e43889e0efa720cd5d1c6938fe30d864d0a7a19226d4c02d082636cc6d480849c7b19b4384845c9c770dbc3164e398b5e16aa71bc64309ad38d617d8d409c67016c05e4063818200b40314e318c9e191a717c2ab1bc938b61b5862c9c5704b409a80f105e138a627a84731a39389e2ad84589c4b0dec1d74e2381da055a6d5c05b1b55388600883b09c3f114c70c4e1d861e0c1c2ff4c1d8572307270dc2ff1abe1a141164e198c86383a70bc2ff1abd3856168832a9c27104c0424e11896a051a707c2b90ba9383631483789c170e041df4e098c9e0de2703c4a3077d37fe0fe82229bd335343358dc29bbb16c41434dc981da053a6e2c5af0c5936d615c80bc9b1f1a746c48dc29aeb16c4144438780f609c41c34d6982d636ca6aac2bf0eca1b02329cd551b650e1e0fa8652870b0e1c1c285fe9ac7193430d853d0c890db61b6862c9a873534335806699fb01040d78dfe8ed705646e14313862617dc18d47679af60ec23b2cd8900cd01ae028806a8ca70a44329476380aa350a3adc0551ad11d4e0628ddc8cbb10d432e4751852633f232cc0570cb11d3e0dd8d628e97032422c474980fa3722299c43f0a651cfe02b8d8e8e7b10dc6ba473780be37a2398c1bb1b69019e028806680d30144034419180f20642113c055044d021e03b808684a301ec128419380f2064a0cac07903290ece02b83b28763015c1d843eb80fa0faa1d7c057075d0ede02b83b6876b015c1da422b80aa08aa117c055045d08a602a8228845b0154116414780a6051a0a0c0530281050e0298142828b014c0a2413f80a604fa1f4c07d07d1021603b808487db01f41f6472d8eb61d3a390c75b0e591c6e3ad87208d671d9c35946558ea61952388c7530e211b463a986d08df31d8c6e246e78ec61be236dc6e70db51b3637386cc8d731b9c35c470b8e361c2a397c7490e6d1ca63a4872e8e471d24391465b8ed6196a38cc76b0e611c5e3b587288dcb1b9438c47098dca1c2238ac7170e7d)) (q (ReplayFast.packedGroup 6 0x418c832891b0a3624ba832c51d0a462a1a831c51f0a32148448f404380860262830c9390a462a4282fcf4b05d941762208564a0b7339c7b35059872215ea82bc441080541561c484490805414e1c183e499933324324505189be24f2827c6070c1e2c6a826c4df15dd412e20a8edca093186c2ff504799ba126424d8383022600a2509ca131a71411680c8f5c937f21b419089be9d3f0e9c74f50439c9a15a2820c3a11a3a127c281812aa03f19440f2901ea07f11f4014503d8c9e1912761c4651d85133e2fc85f3099d40ee2de8d38a073033c14a8d3ea027193c1ac9012a06f1ccc3a185daa06b183c2de863295c32b842de8ad8961316ec2e08b0895b716ec2e08ada942716ec2e08a12a06711fc2ff4ec988fe05347645001a002062a818c2c9051940be2dc8adea05b16ec66f502b8e6a165a814cf670c4a182c4fc5027826e12e2812caf11e4d408e2dd8d38a0431cbc3b8863488cf119c072501f88ca15aa793c5bd1e4d407618f8a50a0372c4418f8a52a00f138c80350199d0a3dc280bc18707b6060a80ac2c70519404e7ff864aa02302cc1368023033d403e18f8a40a01b1d64312500b89c62272804c7ff063e1f52803c5bd0a4e337a2e9c2b30ba53e3e0648f8e80d703240354fcf8c1e3f3a755c47b1d550b0606782c09fd711142a44ddf8192377a67bc1c919ed0d4e14d83529b7b0a4c6de465d819219723a8c0c70ea13f8e2d88fe29f9307140ca4f6f8c023dba1dac43d0769384e0618e129cb30aac6e84da9838e39623a4c0c31b511cfe21a87488a67072c299429d853a1cfa39ec0570e793e362168fea9e730adc11a48058c9e2012674c2af19d139ce0f083769ccf100c23a8383093d38c60be8cf89ad3161c32c4d538336144a666c6291d21332e22982b3017933262fb8338998f083c13d4cc383363fba659c2dd0629316615e8378980f13d424c4ba589fe3b72402c35d1f191dde27e84d080cb0194000800d1ccd0c6e30d8e3080d30c6c02f8cc700ba32cc0348587199a02e402d8c5900b22e9405b85d502c6177e17f8f970f010c6e18d85de8d570bfc7e8431b8636017c02d8fc51e2602e402c83e502b2331c02e8cb300d2161c6668c59174a02dc79c85d50ba2330c71f8fb3053e0c0c0e38fd90d5638e4060841b180d177e02f8cc700b6316418d815900ba32cc0348587199a01645d280b70bbe031c149877719963ce47e48cc28bbf017c02c83e5072a331c02d8c59199212b402e8cb300d2161c2c288090bbe1d0c38f857d10090c6e281850509fa0c6c40185190fed0c6e05c84fd0a0a140c02f8cc700ba32cc0348587199a016c62c84b519961524321863d19860c0c18d87d50a321f62662ce73045501a6662805f198e0174659805b18b201640348ba4998b017c663805d1966016c62c8cc9095a20844038f13198a1ff42748535102533167d4861f05fe1f72034c3d9198a0dec01982ff00d2198c3768d5d076202b411640e985fe058c074802f1ad204fc054809f045a354c6d94d69805e1a1c67a8d4d0cd208b40508d68a00b17f418c500385ae0cea800c1551c4606327ffc44d056616842e846599ce61962034c16300d13e0e0fb8f829ffb150c7724ffb8c9a19227fcc04702653fde1cb8f1a969318543058611165505b60b68b4895533bbc2bf857315513fd619f827f1a0d3fce2ad845c9fe307cc14f82269fdf11d42884cdf8c0e337c3194fed910221b418f88da9fd70df420383e89fd30cfc1b34d0d840234327f3c29f05f61d6a7f2c16f018a36ca2e7c5af0aee0fdc2d245cd8b9a02ec2e74fe384ba0a1a776c5711dde16f47764fe183ba3f7e32783749833011404b4b5396a6058c60c4fdd89c213942738aca9fb73f6c3fc84e30fed3f6e27484df10053f6605c80b100be01640108015075211b41f24f918b0e3e427d3c0b9016e3e9a7ebc1c71f7d3f5678a85da9fa70c0c3984fd183e6089a7e7c5bd0b113f362fe85f709b11dde21d804f039212d43bb80c705261be43398663000636ca7e5c1f70ec5256e14c895a9f93071c6e94fc7803a0054301860102612d165dd840f16893e560cd8f949f8b17e42f984d49f871bec3524fc18ae215f27dfc29f1ba53ef60168d609f77181c3194fb987f216927dbc5b3012a10a27dac37f07d13ece30d8fa89f631eec3e7820f103d3ebe10785829ce700440028e729f3f016c02c8f9e9f5b049c0f74fab8cc61bb41d74fa58172017c02d8fa50a913ea602f805b08e613527d3c5af0ba12ede02f805b00b22f0c5b584ad176d3e9623d84d49f47059c5ab4f9f98223e7c0b48fa182be2d227cfc05b182201645a5cb5702b62d2a608c16f02d6058c6084f9d845e1a140a34f9b80be017402d8c7705fe32ea7bac19b03613dce7b98f749f33017402d82d506312e0602d80591f322d9c0af8b809f3305bc0b18c3a9f2f017402d835d062539be0de8e6e9bdb058c6f646598cb208a27cac2dd06753e4e0f98f91854208a27c7c4590ecb1d9438346eb87d20e6437586fc9f1b18743234f8b838203ac0a34f8981a606ac04b4f8788fa3e161c885fe82f305e40a84f83853208ba7c0c1ad02693dfe1f88e609efb13e42b28f1319c13dde0f68f769ef70d7471f4f798a723d0a7bbc4690ad53dd63bd878702121dfa7b9cf730f32041c3d14f73820a040c3e04f718c12) (ReplayFast.packedGroup 6 0x2bbc89584db04be2a4487e819b0412419c8bb815703ba3d32895d14104be2a440cd9067067e092419d8343117e0c7c8b88a58a217137c57a48bf917e3cee1048f3a917f44ac548917313fe442c7748a53064222fa8b9d12b152245d44f1917309be08244f85173952244ac8b98a0120460d0c8bcc19b067545d68958a9122ea3ba41049177915a2ad4273889ea2eb44ac8b9860705e208348b35173a2562a448a08a051dd22314885832114b144ae548910514051c3e38784b8a20b441412f484586462112839c32120e626e2434c32110d1448e09b83129523082479d8a909f0b15c47b88ce70afd2a4686b8a91226a066c833833b067e44ac7c284e309d2448a7c2c19b20ce45cc7c282490686066c8b8d1711ecd45ce0cd90670c0e083c28c9167201d44ae0cd9067049214644d789e113d2149c2b9912b13d545c63ab87550e662bc473f8d2b07ce1494289513789c613a44c24c6b98d61d5286bd0d70413066c6838d05067e343410450d784be3cee0cd833b0c0211d466191510c823cea68ac4f51d7d2a7e10b821f00512a4628c914104be066c8338d07148a0c7c61089ee84bf45b4548913722e2280c12f82dd14ae17f440c819b0a2a147c54f912f21ad097e8b891371406450458c8a91133e083c588819b20ce0cfc6838d0514ae3434167861304124584579420983360cfc10480271e3a11ec2a0851504be34542014ec189fa3b02697c61f1a5d442e16b8ee921fa442a8b8c51915234504565913713da2a44521916f8336419a548cae315d615cc0cd8a9106760cf42fe82491d4e14948958ae69523066c3ff834306ae146c5488d15017a0fc47bf8515157e11bc8af876f1b39442e77c83551a1a432430f910aa25716ec8958d470b2945b6581916b8a322b528b4c31f1495459e3128ce71e8d22b627684df115945961f38e7e9ce739cc05e514b833643dc5828aff15da452c23885fd06760d0c31a876d0e9a15d457e4f519ea21d028b1c0af0dd214ba8b0c57308e2196c38e86c51e36124417650fd804643f28a6c091036d44be0cd83f5229a43ea584cb09225e2c5a8afc2cf0c321cb28aec51915c9456e28c89eea2b335ac1b95157841a0bc2810d02122ab15cc2ca5153841e09ec8a78f469e773cec682515183363a9c88ad1150a29453e35c8726a29b045c04881b4a297066c28a8ea707e215228a4c41d036544d60cd9134a1c30e8487051478a8a0fc42894dcd88be37327a2c19b1e8945162da862c87170e2c1df5143816a15228a0c19b21ed44de0cd91369a6f0f9c69b513f88fa0eec1c9513d85ae3ba289dc47d0bfd44e61f38395084144de16b91359a0e3082899c5272069011688f804503692a86566851f154144c628f8a9ca25f16e4586512d8a32146c4e75129a24e1464894512b8b76184c31951298a362a42893cacb0a3e2a7a87bc35921ed44962258402a2470c7c51d5121a1b23c547b8511f836206d4069809aa23b150c78e511b959a13bc4554ced9ab233b288cc445222f0fc4210511588961522889d0fb0671097e00f820b04be02f2888c31f0f01443e02d80590311443618f87d8908b0c7c4224a618c0e18343048a60a2170d540a88312a21326cc1908860a20f15d42dc85949363183430589b0a20b049c179510386860dc2880d10110c2139c4f8510189de138c42f50ffa1f60cea4cbc85509ca265a87ec1971a0943ee17182e5005143de87b833aa1f3193c1ac8374a1ef17dc32783591a320cf487ac2b30c8d43ce2fa90f18c9e0d6432450ef863e1f92876c31d0f2943ae18f832310f543a61c18402a1cf0c7452b4fbb8b763eea869c31f21a543962398c06a1c70c8c42b4fed86463fb2870c11b21bf140c25050dd8c0e437284dc11b213543762de8d08a1b70d5465950d98b7a176a86bc31d1185435618f8a58a1a70c8c43b50c985ba4322868d0d30a324342839c3551df2187c83950d3958e147449a50d18a42251a577cb0f13362bfc589820f063e0c8c52988bf06aa3be4686831302962bbc58390cf8ae23bbc38e872315e21c5c3ae90351f9e12a47b8501386aa0dd2664d0130c9e3322492c51d0a362492866ca9b0a46251a865c5e705d943268398338a18f010406ac0d5012d43160d6849e9a0b0cfc682833a90f30c8c43c50c399ce1892860c5fb067142fe364871b05da42d42c050bd863a28da85dc31f145942e628e87b0a16f146c4a250b5872a040424f50b39406147447f50b1a16224a428d894aa163148c28e8a9ea15f42bc28d851d124142be54b8523128542b68568aa10a462532856c51b0a3a24aa855cb052153146c55350a785f61cd4390858aa14b42944e9852311e9429628d851d11dd27564ea852311ed428e23a804b008e127a850c2551eb5406680c906aa13f41ac6a39098a13b0c84431509b83ba06da84cc5c10c1e18ca84bc31f12e942562748a50a127034c04b50918a4625fa544c5231511423e29189ce99930d64664508d8a422382845c51f135942262938632a10f147c4ef50858a32241a841c2cf0c2e196a840c4e913f941fe28e89e2a0fb1474566507b84660c4a83cc47b1ec541de28c894aa0eb0c7c48350739a1a32ca838c31f147d41be0f585689f0b0c7c4bb438f871e3e12836c4df09d22bb2835c5750b82164a834c44d0179419e16e8355067541962fa85109237))) (q (q (ReplayFast.packedGroup 6 0x396a71fc6511a9537ae2d78f6482f303b40bc4d6780a6359a531c6511db5297617d8ff08ecf161c3b38f9094670b2416180bc8fbf28cc3ef8a4b8c9a465a3efc4630fbe38fc6b147df9bd6298c52584550fbe16dc53284e714ba3f547b84e3f9c7e0ae42e851a38c16139c3124deb94c611545328d631496182c3ef84e70c4a1d7432f85e1057a28cc32683788fbf37ac43d8a330c9a1f7c8d4850508c6468c1ba51a98c9a38fc6b1835f088e02f40718378a34f399432551a3a33603748004deb9bd621ea8cfc2db05e537ae519864d1bd528ce519919f23463fea8cfca330fbe14fc0f6919e9e4b07b48cd4a33a34614e40f2890b0bea19343258a331ffe143a519c5eb0bee17d432683390a42148c5208a330a1e14447928e4d093d468e0f2890b03da1f7c8cd853f234617d42918a33234b0fc428751a383ca0d643ef81ed233614fc81e844d2343392c289519f8c9a466c323837506e646761568dd0a3370d7c05e51998a0241ba8cbc5390ad5465603a814b09fa06223b4c7691ecd464e0449030a323053418c518fa28240ca8c6c14906310346068809aa3170b7c10551898bf617cc18b51878462082a78ec6071e3944ee73080bca26b07841bc4f09836e06cc0778f08998301240984cb18052065c87f4caf88fa0e4a5a4c61f22752bee5a48afa950f13bc5434c0d849609e2604c5351dc9265e4cb899e954344d45504c039806330460682751961300e601827104ee3022601cc0304e632ba7b6d1411ed942760cc909ca30b0a9c1344f6d88f63db28c1cdef0a25460615382ad0b4d45fe15382649c2700dc7094b5396a605ac0ad8b68a2fb03d40a7517b870600a2442c4e9110945de2fe82f2a2eb054418c4f1d96923c728b9cfa51e252a0e2fd8fc51dd20bcc088814e8baf0ae42eb49a9950626a28b8c3f50841458618c914f81f217fa541cb2f04962a0a819c61f2065452e0888028a2930b6416d8028a2830b7c8a044c7898e12f42ff514185c200a289ac5190a362a4a897c61f08fe0b842ff512b99ba00a4089849aa23b0254212510582960c4a87ec11905e943de2fe8314a1eb2984312406580ae0192078c0f101e617fa382c6070e09435e1708314a13f02240d9509d8906144257dc60915f5425e1ab80bca0e3135c7078370a08f16c46775017835a405a816c14f09a9407677e81b0a037092478b500f8336145279dc5f51a393c763078af89e2f0f9c2cb4dd7934a083c50a4d058ae6164a62cc46507c9301e54f82f0952f16ec78b8f6683c7078c2f88209152e2bbe2da8cee952f17c42fe820903ca194454b862c95a3083c8b04a978336452428a42818ca207946eb41e383c6066c104865103ca341419f81b300320a041bc4a91a29e09f2382c6110c262932234cc590bb90d8e37d870483c7066c19d83570412066c68281e3003e02f41f885371aa50b962328dea85c70d8c87a833884bf11a423080bc84130b8c12f8b0305ca3cec1044a09863e27ea104c2e304be2c0c172913522de0824171825f158645044fd851f152e2c0c582860715fe2944167914b0b762c0245fc8bb09ce2bb2172c2d705ba40744fd425f85c6097c28c8ad105c6097c58f84750336330c28a844b1522049c50482e51e75097e57788bf05ba0b5c12f82e3180e146445f82dd05ae097c1718f1c95df2bbc45fcf3b117d301e68f8878936b138c60348bf84be0b8c8a0851915ae082445f8ab70a4e40b45694879a01e21e44da500f863e427278ed07113c9301e27788ae917f41b4422c4e3156d097e1718845141a450486b85fd05ba0b8c52d825f22a2347c18e88ca908b0b5c88242e3917e0b5c16e82e3108a406c4ff48459e3a450487e884505c622fc16e82cd0bfa066c75391510a2a150454890970202301a78ec2e3117e0b5c80790fc908b411c422825f05c622fc16e82cd213e0c7c51e848d091e3c7284fc8bf208e097c17182dd212d411e17188bf05ae097c807c2dd136618348a08a050ae617f40cd8ea70a2a14941f38f690b762802422c84504be450417188bf05ba17f47538525063e29648168a54908b097c17188bf05ae450450285fd1d4e14948168a0085c722fc422900f208e0b8c172c2dd0bfa066c753851508962a4408d90ea85c745044228823201e22fc17282e30bfa066c8a88ea70a2a150454881250052146c1fa8aae9e9f046c7a75047917e0b5c42291411436403c2fe91511a3e411a807c8bf05ba211412f909f0a32403a84fc8bf108a0b5c839c51913d1411e83988669e3b083c82f8f1a908b43dc87e88bf05ba0b342fe819b1e3a14542a0912b152204048238d1f108a301e10782ed0d961c8c78d8395180d411e2fe8f1d0a82066c28a8a91024a347c1f38525223a0b7416b82e3225e427c8b883210efe411a8b8c2dd05ae26da897cd1f137d44ae45f90fd22560b748b8819b0bfa145416e831f0a32146c3ea912f145545c628c831f064621ca895d0f7223a066c45f85fd0a2a3c7487e82d70bee44ac26d84ef09d23e9442e912f225944ae45f82d721fa43dc88e8f1d0a4a14644f7902d13d543f687b825f117e0b5c17182cd0bfa330c0cd85150a822a44080812521fa44ac3dd9046a257083c17686cb0e463d1a87ec7cf208f13d482350f7917e2bbe2fe819b21ee4542548c49f036a106c73348bf9e7622fc548914104be) (ReplayFast.packedGroup 6 0x12be2c785d0860300bc3fc852b0bea02e4058805f00b61f0c27187c90602149425c84b1095e143c1f387cd208a1f2c1fc87bf08da115c63944b98a561f0c017830110321fe430e87bd0f92138c02e805b1ee21d5c3ae87550cbe12e425d8c4f0642304c3bf44bb8e1a181427184bb0e3e1f2402e80590b0e16143e387cd0d8b15fc2ee820d057a091a25cc61d0f7a12d417f813d0efe138c02f805d182632e2180c8190c3a1ef43fc802f0a56017c02e805b060212e465d8813189512e6017852b0ff22064180861d0f7a1f0c27184b900ba016c23884b30f821b1462744b9805e207429587c30c0a1fe401784e310321f2430e87bd1ee21d543868d130efe12e4180805d0a0632fc32082fd196d0c0630e87bd0f921f0c271860500b630542c386250eaa0c0417f8c7f0c7e0bec63443018f92161430e87bd0c0a311425983010cb53116320863d0f92161c30e87bd00ba016c5f74c158c3a1ef402f805b1f36190417f82fb18c120663fc802f0a561f0c27180b90a921f44293881900ba017c65d805b18ee0bfc3de8b9f86260d0c3b44819805e14ac3e187d10a4e02e42a487f909c6017402d8059103232fc5cf8c1518a11d861a1876106261ef260acc1302c61dfa609c503103b14643e04819902a1f22362c5030d8920562c38cde8ff31fe43e748138c82204617e8cb48ff300bc3fc85190ffd200e3cb85270f111fe629585f500b21fe430e87e3063a1e5428190011a3a077485847f98bea00bc05c805d00b61524414880b0ff21f8c189834306aa36743f5876d05a21b54196818f0a211fe617b86208fd320a4293880a8f531f5c29387e48ec3017402d82fd05f63142295c02f0c3e14ac3b087cf0fc60c743ca8d1f21711d86295861b0c3e1d84017831f06461e0468f878b8a3a1e6a3b0c7d10f921d8427b8f130a4a3b741ca87c70ae215f438e8af1206a1f323b0c7bd0d8b0c843bf452b805e016c02c801d002a14ac36287cf0f8213a43b0877f02622d4a3b0c05b00b2007400a87608d8b14ac3c587a90d891f6618f87dc8d8b187c02d80590d8a062c88846c58c3e016c02c801d002a1b1488847c5826606223d4c3230f1714ac30f87e30ef2443c876477980b6016400e8015026604c42c6c1dd031514ae30f852b0f9e1f8c18e84fd0f2914ae30f852b0f7a0c8427e877e8a57187c18f832309fa1e02017c819005e200c2c687c50a56187c886452b903214ac2c687c50bfa017402d831922191d860c586c58d8a0622295c819102a204c017880300be016c26a84d909b614947b8875515e240d4295881c8b1b2064017880300be016c1d687d906421e2c3b0858d0bfa34922c6c819005e200c1d687d9064216343c54761903200bc40183ad0fb20c843c585f70b1b3b9c77487e88a57186c02f805b08f60be2294c4f51f510eb630f8f9885f3150c26c402f805e204a027c5fb0be60c62017c04f0fb2017402d8313068600bc40c84a301723e5c40e8549102a02e405b805f0b7a40ec2ea84ab095a33520d1c2d10cb5013e027802f027a1e2c40c831f0f8a43f460982f4809f083401788190c160bfc40885710afe1c7439187170eba16342568f70805f0eb426d8819005e1e2c19083230fb21f14722820d10223e14409402f9032017402d804f03461f1418f87d906260d741a1881d075a136c01788191a72161c40941a3809e0eb401781a30302349c3ec82f905ea20441068813075a00bc40c860b0b0a3bbc38e85030cb611c43fc41a380b60164294404f875a206402d8059009e0c7c3e281a30a5331140c141a38162017c02d801d002a06040ee8c151d960bd43d4819f043630a404b81a317d5013e02f805b00b22d8c0ac802f09461de405c805d009e1f641898761030630541ae8369103a152462d8c77018e0a4c6c285290a5634f23b0c05d00b61f641898159075a017c0c08761186d311608c8c1382421fa63d485210ff11d8602f805b00b22d8c06287d9005e128c3bc80b9009e0d741aa881d0a9231dc0df852903ae1a7434c8d891b1a1be46db8d410526311462b8f2318b50eb625188190172017c02e805b00b20eb463a8fdb09ce1e2c0c481210f8a2054409831f0fb20c4c1ae8e0f103a16f463c43ad8946206405c805d00b601641d6878b09ce2d4c5b4832102de0c8c3ec8c3d0f8a0c4c1ae83551f3215247269064875b016c02c818b03120eb43fc8761023214843d44761803a0054362c1dd02650eb602d8059031204040c5881902421f1488688190c16017402d805906260d741aa834306d220743f4824705a2083417686c50d9a2bc43b0863709523d9a017c4a3103202e402f805d00b6312c7d6802f18260eb462784a91fb6314409085490f8a0c7c7f843ad80ba016c0178c131f5a056402f8c4b00b22d6c28181810ff230c40628dc30cda1c241ef83d9102620446268c49075a0e5c3a5402f9f5a016c02c81010312140c3fc805d16b600bc02f8c4b07be0f644098811189a31241d683971f1d3eb602d805d1032128c3c584e7189e141c3c5805b00b201745ad8819016205ac0b78323182630c47d687c4a35f1c7c3998eef235b45541068249050d46ae2038d04a32f0af41b94ff19f2e1f627eace8f04ba4302747c5b11d1d3d962518fdb0ffe137440c4eed8c1e3bb2160c29705810d4e0e183529b7b0bfc6de4edb812a)) (q (ReplayFast.packedGroup 6 0x2dac3d382cd8686465a08ec11d059a23d44a4820d1286252c4a28eed16d6433c112834305f624f4483861f05aa0c523d3c5bd1dde32b42ee44879dda0bec5b542cd823a25244a5831f0646241c41b8945041a0b343b6871f1dde250a166c239041a3c9c1a19105127a433c4a1427999ba126208ec94b1286306c4a482cd057a0b1c16288e5023a241c72288f50646083c41b84871df2092413c86b50e363bbc4a2448791ca252448a84870e8617742de8944890f0b44107871f0d8e3ebc17683950202124486f892e823b252c303802f06420c7c41b88f505e20bd461082d905b617f408e8121122a0994014892f068a121c36a8d9520c6063c1fa8514890f1d0c3b685dd1dc616dc2d38946859b250c4a58949059a121c12387a718b6241a3d3c247188a252c1918c50890f252c30387ab0f4e089424389450ae216f4776858b0e521c843b88745206a3c9c86c85dd03960a5440c820f188b391447a44879296241c18f88f505e20b6411a42cd9296252430380b3188a089411982b5120e25141b8831f0ae216f40f788f50b160bc417a872b0e520b34090871f0e9a1d74497857d090e3dc2622c24718d2241c1ad8c4498d3252c62dc32118a301d441b4c45862633cc1b84c1b929617ec2f982f111ea0c7c1918907106e306c18a8355122a0b444a485fb1a5e24f42f98315068615bc4a286071e4e40ec3b6876f0e9a1c842528fce9837252c2fd82f111ea15bc4a186070f561e9c112894512923bb42de820f0b161ca439087710e8a40d479390d90bba305621881cb2071304e1a182250629303e3948770976f10042874b9f8572364a5b5cf271b063bba40ec1dd06e1206606784311a7d20362b987230e5e46b42bf44698b76181c1ba83431dc61dc432f8468901340dc2c94807809645ea401c5431cbd20060708d6e8ff3033c6f047e980a237023f2c2ff1a811f462568e248f87037402c8de28f830abc05e4779886a0dfc1d74761839238422e9c5a10ba506162c2802f0ef21d840c290b88f17017402c8015003e088c123476180c61d843bc8585005e0c7c7cb81850f151ea61d083e48ef31d84031802f1f2e304a0c2c05b00b206123b0c58d0f821614017805b00b2140c0c4811b0a3a1e622c6c519005d161603185850b1a3e5c3de458d80c616143bf83210f9d16167cb87d921da1f8a25dc5db23563daa074c6691b65018e25d80e900c602e42a4802f0b0a1f4429387610fa2136c2c6476180ba016c3b0458d8a4e1da22c2c323005e16342c287968b1b0c7c2c687d90a32140c3ea458d8a4e136c02e805b173d12ee074806309b620343e1831f0fae200440483432076201a074c80b01d202e42a48301005e016c02c87e90976056c0b58b6a89771f3c25d84e5863a1f8a25dc7cf1052017402d805906260c641a182cd1b3a1db436382ed041a091c1638fb081d3018c01787950a32140c3ff406381721524017805b00b2018c0c480e910161e542728b5281d3016c02c818901d21e242778b5281d3016c02c818900be01742718b530f2e200c5db8cd1197e31f460d881501d1018e031880d005e12ec271882889771de4031880d0fa202e42a48301005e017402d858d176e32fc63e87f905fe1e5c3f2831921b617f425d458d805e163440183231051163605c854908ea1444017805d003a046c0cf90db10520c7c3d44063803a005403181310266016c02c858c8ff313940b18c7c89630a7c1a540638172152440c84b1176e11d4288802f00b6018c29587b10ff23a5c0d48c7d0f2a0574655452b8a3a00ba031cbb709c6147402e8cbf00be334440a84750a22018c74b87ae80c7016c63e801d002a04ac0d481ad1956303c0ae81bb00c512c623a87c3101612c43d28e970a5512c623a87c30a22007400a81a1096204aa40cc47501721524288802f003a005429387c31032068409584b11015206623a85270f4a3a5c40183230fd11fe626d802f1eca139474b87948fdb17dc2fa819b1d023a9a3f3c34306251efe21e81f30ecd14ae1918788897314643ea4301860200bc3fc852b103a12e427184ef1fb61e24258c7ed096112e640e87bf06021fe43f384b910320c8c3cb48198fda43ba25cc52b0f7e18843f3881d031e12e418087f90c0a017402d87ed06260d0c1aa863706461db43c186d50f991fb602d8059003a20041aa88188fcf20740c787bf09720c0401787f90c0a1fb4609880106860d5431b876d0daa1f3428c87e69827146480447ed8fda200487747ed8c0a0d0c87783550fda1f3480686d6903b02e429587bf0a924192400c05d00b60c4a3dfc02f0ff20c0429588010f7d1e7e28e851b0f3d1e8e28c851d0f451efe30e87bf0eae1c7c32785eb0c5a0c7c3ee881d0f6e1f6c1078eee903b16cc28d87d29003187401784e3096112e6180802f0ff2149425c861d10020c7c28c87d5102617d402d8059003a144440cc19f030b077408d85030309204e2fa8cc90a1d200630e87d9863e0c8c3c047cd85a20cb23dfcf710fb112e629584b90a56149418087f90bea00bc02e805b0a4e0c7c19187e510060c4c1aa84bb0b0b140c0178519100112ee02d8059097512e629283010ff217d4017805d00b60164406831f0fae0c8c189880306aa12e425dc1890316393428844b980ba016c18983430a56201c3fc84db20762022258c31f0fad) (ReplayFast.packedGroup 6 0x2f3c0fb8de9044d1a9e02d82f708560f345eb8435087610f45ec8bdf17c202f415b82b3179a2f3c35391fa9e030e14780521780ba2ccc6db8db3179600ac0fc803300520e145ea4e2782b205d46d68bdc8dfb03341bf8057085a01f402c824517a247b471386fd0e0e35fc0de81bf037606e45e98bdf178a2f1c07a92171fe62f740bf8daca42f10b42ec8be1183a3bfc2c783eca3730c2c5e64e27a3da35f43bc84a31b1a389c0de81bb03722f4c5e28bc71dfa0bdc1858bcd1fa2090c5e54e27a3da015c03e842d019a1be438183e3019a10b45ee91b91c4d47b61499216a3730f7478c40cf80ae2f44067803100ce198c3768d5d23722f3414981f3240e089c5f082f708a611345ef8bd91e5a1de40e481c509462f1477e8bc6a3732f44067803100ce198c376842b0cce2f84229844d17be2f6403e8779094612d42548bc517ba05f48dc8cb906162f1c5e981c323d948760ab8bc4a43710cc5f05205887648145ef5219801e089a90bc23d179948562c78251179d47d68fa83dd06f62f52909c24517a1353e25192152426353c5e25213895a484a6a7c0d902f632e40aa8e33178e0bdc15682b905660adc1f08bd117a62f3c5e68bdb019e07dc6a7521588a62f7c254921387c62f72908c0c900cd483e5e682b7017948361b48bd29f9701ec7e546c187c22f6a160d20b0d820b02905c587087a35f46c683b1241300447c85207819e34961508fac882b10546925205885e1f0c5ed5203979206e40df91fb17bd48065e480e5037a30745e951ff9b7a2f128fecdc31669374e5e281651ba547ee2868bc6a3f3079c0a751f78c5e1522333cbd1052e033c7d68bcd0bb208e45e580310cce019a8fac23d04862f343df8bca9f4710cc06485d91c7a370a74bc089036d361e24d8e97026930f61788d27008e04b2265c4ed09de2b0a264c4fd1e99080e26484cb04052e0e6c38b8302c630f26c3c1751f4512ee0628d86872f0e5c25d51f3a2823b128f8c61f09a547be11b8370986b05bc0b18c34983f47bc60f840f17b547be209840717b147b614a87e88ecb03243b28c109fe710bc7f94dc78866117260dc049026530462038c1a88bb032422e8dc71b652e8e2f585f10631041e41d8933020e23e25c5c9b312ea083c5284b898bf6167c7f44b4b81f6067a0b4cc1102d22d2a59fc5210a462a2a59cc1eb06e109de06781f484e709dc1398b3904e22cfa139c27304ea2e2a59ece830c520a2213bcb3d171209dc5d151eb82be2df28f4c0250902479e0cf8514a3cb430c7b550778b76181c3128a97101a1d7249cd0771271478e28e8519126134262a685571a11096687f8259222543fe014819d21fd396e1cf83f51cb547861f885370a1d477e2d982c31466097c1f88424922b146c2918914a3bb14644f651db8aaa06fc0eb51d99186115c44c51d79152146446151d59dde162c1068225048d474e1f985a49b7736ec16051d1864622e28e7c31f10e947361de84d4845707cc1154e73946639ca8e5c1e50ad135466a8857ca3930b141b94f7d8c4e3df405e51c7863e27928e2c11d12993df629d8f7ca3872b1427788a2a38321ac10788caa37f13a427688bca37b24e408388fea37713a427688c0a373053c8dbc023046946d62f585ef00b6017c26a51b383ba06328d8c8d1020e28528d6c2d10663092c19851ab9dc6360c7a3480d857a20328d4c0f100514676327835d1d05465e1ac8372a31f11d424d9159826a1452888c3430655443628f889ea1fb463c01450f78c9e0d747a1880506ea0dcc877c4532339354e1fc8d52a1db014487649c792d6271c1258a10a1db014c02b8b62a1d307040dc8b569b8337046db50df88e61c3e30f814b09a90346308870f0c6d00ee01d80d09d5311cc75450b99e9213cc831c049093141761a282d3065540e607780f30a2140de2de860f8c1e3422804c2b31b253fc657c88d109c22b727edc5f521ed3eb621e8d689f4303040334f658b9a174422986489dd3193c8cd86489d03159407085688ecf10f40f9837b0ecd2da60af816f02e62da2708c20704c9378619b8e4a9b8336ec15f4c25837a30926c2c37f086a0ec26bcc501031934f607c81569a4b11048744d1387ce143a679c2d3065905a60b481cd18223e82127c30b06e107d60fa8271049d0e1e5e88bcb070e2f3a66ac1bb02be35e409f4cd180f60a441388d3e997f0bec6204cbb85f62f92408c2ff102132e607a8150996b11241c483be99570b5402382f28ec739ec1d8800d801a00443b14c7f870644922e3c43f0b8d31f629c851098ef03b40a94c698a6e41742874c51a12e4564744456783d614f48d48566988b052c0c54c1b885a116a4a5d1490052043417949478242140c24e491f8bf2144428a839122490e5e1cb884d09d2212225dc991133e13ac42a439789de13b44c3411d9296251408e8c51128615c44a485bd0c52306c25d89470b6216bc38f88e5123e15f4107839711ea24bc17a8e451889251e30387430eda177416686348977252c4a489430c0e18a44a385bb097616cc4728c6918e71d0c3b685dd059a3b8a634c71f0e663d1c8aa820f049623d46108914897725244a385bb1296250c3038629123e16d4163837306863b8c3b687710e3e1ccc32f84ba98b70d6c1b94c519286083460d8944988b241c0908321106d306e31489490f57)))) (q (q (q (ReplayFast.packedGroup 6 0x120c91240a7979a0a4c5e8828f014a0a7c5e9801d017a0a645e780230592343a052c01d179a376c5ed8299179e0a4c5e8829f17a60a845f080a1051e039c0118b3308a62f7c37280a506ce0da413682f705c22f242cf855522c20c3c66a8bc4814b0a845f0844d17b211445eb837f08a62f7c00e8ddb17b60a645e7829317a20a7c5e980ad014e02940738025002e0c9c87d8337178e3f2434886970e020fb47c6858f17aa3fd45e581f30caa00c41ee8b348dcb0a845f0844d17b211445eb837f08a62f7c00e8ddb17b60a645e7829317a20a7c5e980ad0152029c052828f01ce008c31785c904ce09b413f8327066e2f2c5e381f31f921a4434b86550dca00c42988b350aaa494a6edc2a117c2111c6ed525b82ea2f72297c55108621b941e28bd508ba14ba389cb350aa210c492783c517aa355c22e86630e2614ba296cfff179d117602f8551249e06fc0e58bc917a605d46ab866d0e12497c1c484491cb22f441df84a3089200cc2a88431249e355c22e86630bb21c4c5f08e0f0c5e14b28b1c0510aa210c492786f90e06497c1c484491c0e458a8dcc05300aa46e45e24f03886610f45ed873717ad35c65e480bf02ba06ec17b8d710dc60d3c7819223a49a04fa781c15d0376039c0018f0324463812900c51d03ad3fce21982a31afd371e21e858707611bc62c3925a8abb1b9437b8bd50ab6493c6e38bd700ae10bc7f98e250bb212a45f08bdf1ffe387c5e78bd300f606f42ae86990de1371e2ad8dc717be10c40df8cb5094614ba6e3cbd50ab60f4c9008b3517c200cc0b885d91b8d48062ad81cd249e115402f82bd07a60f1459a8bd502e2355c334869f2402075a92fd24f08aa2f6460f842d08b1497622882ad01b536461568d90a4af495c92dc23b1799495e92b8b35249e161c5f08453055a387c5e980bd24b30a7c02d8bc5038e37b292bc01317921bf45ec844b1b16036c5e682ad0b0e2f820b0c16117b949561e28bd4a49f0324066924ea4a7004c5e4525187962f5a065c20704d9031e06580c7249f2f240098b349b83031c14a8dc1069609bc1388bcf064e33a2926ccf50cd2370a925c239179549260b18b34a48f057c5e4524588621fa2379c6e90de5490e0b18bc4a3df2cd45e98295018a47bc5e58dc104e2336c5e7524187822f528f7c1cd23dd476e22883be87d3064c29183e8981703248ed40cf856e115411e823b04722cd45e88c0b179600c47e88bd7085e484433186690d5e1b9c34f923f019e114c5e48bdf23b705bc8ed523f97a20adc2e8858f04a22f3c7ff923d97b20dfc1f64fd1806211541e28fd117aa163c90886630d5e1b9c1288bcf1ffe2f6460f923b885a0df41f551f584762f427e8c2b708a21742731c37f0761353e17e8bc480270f4c5eb801317a6484c8f6823d179a47d45f0824317960f841ee82fb1fa22f6c5ea86ad085e0dec37b8d4f075d004e11e824504862f345e581f300262f441498fd10d5a1bdc8fa8be1057248146a78e2507ba2f526fec3c917b5004e5e582f7179a015417f8bc51cc637f40bd8bc701ce05541ee83d307c201e42518bd517ae2f6c01c842f06f63924009523986520652007c1c700a60c0c7ce8d7f0da63634007822e9f3b00240058f9ca46f06ec0de9235978a0c2c5e9514f81ee453a3a7c0510e9e1be45e281b9037a2f1c5e9830b1df948ce70f8be0a46305640ae922f829e2f1290ec29104e2370277fc4a3096a4872764c2b51666008c07d8ec9206608d2764c0e7004604dc25182b500ba08d417b922f02861a2467a86f70cd248c45eb8ec9183a3bfc2ce877917b148c622880bd23fb01cc05f91fca45f2f140b3816317ba48b61f18b34a45719fc66d82f706162f140b18144a45313345ef5227817e2f6c78880dd07922f2459a8bdd02e2370a912c5a10a29483e6f68bcc9bd3163c13640db80b2036a1a7c62f05ee0c9c1b0834f17a5363e5ef920f09522f740be8bc9037e357403882f702b2014405f8d8f17a60c2c5e68dc30cd21a7c6f486f90016089a6f4c1bf017e02d40588ddb1bd22f6a6c7c1bf0dba01c40a482f702b2014405f92250aba2f440718bdb0aaa363c0eb522580f202940008bc70696381419392238342067a907cbdf00e21bb40f38bc900c206340ac80bf075e001c1bd8db317aa19a434f920f07aa2f6a907c1bf02b237a62aa81d68ea7038c5ed80bf17aa355c33186e71f1915760de82950df10a6e03d829b1afd05fe2e882390b1e0e1a038c05b02b20bdc215817f166a1574038875317ae10f46f4920f17c11d4e02d814b02fe15740388b35014610ac0ac82f7196a382c5ec8bd50872355c05e8be10cc60adc1598d5d179a1a9e6a08bce8abb052c2ae922317b515760bf8b350856052c59983c917ae489421d8435087a2f7c5ec8be10aba1d4c2a48bcd0c3a18ec2848309056e17fc2ce8f6482ff05fc353475380c202ac056842b08aa052c0ac82f7244a2f4c9138bc9031a15742a4862f06a21b7c6c48d8d0ea5489e02d8f111bd1376e149829917a2376c5e752258296016c215843b087a2f7c5f08643183a15242ae80708d4f05ec9128bdb0d4e2f4c1e68bd7087a481415c8be0a44b052c911407182964894038818ca44b3c44911c42f244310b45eb921f996a2f62353c6a701ba0632353c6a7031937a605180ad085610f45f080bd0566) (ReplayFast.packedGroup 6 0x17420fac0551a9d07166b68e07028d03e611a83bf05ee128c7c540f58d2a1b8c1c6405581f201545f082b7179a0ae45e982b3179e38d407c805517c203d45e382b917a60acc5e78329038a039c0e8c1f50d4901561a586a501f207445e882a9179a0aac5e982a7179e01545eb82fb0539015607c81d117a20aa45e68055038a03d45e38079014a0d2c2e286750a2f493c1a9c3cb17b50d2e07a8bc701f207445e882ab17a60a9c5e78329038a039c0fac68f032907460e88bcd01ea2f1c07c82b517a60abc5e78329018e07d492541d1818e07445ef843f06962cd41a983ed87a62f5a1a9c2c10d810d2e0e2805501ea2f1c03c80a51afe35f433d8d4d06962f5c2c38f910eb6004400282f7076e3584251815902a90d2e0e280f5178e01e405287e9006649520e8c5c500aa031c0e280f901ea2f1c03c80a5004a19ec6a681d117a6071407a8bc700f203e405d802506962f5c2c38fe683a302ec1588bcf03ee3e441a58bd6838b03e405d80b301ea2f1c0528025003a027c0e281b903862f7c5e48bd3183a004c15a8be1166a2f341a58fad17ad03e607a8bc7004a0d4c0e88bd701f207145ef834b899a0efa07cc1d117ae03e45ec80f5178e01e407b80a5196a131468083c507960f4c5ee8bdf17aa2f6c8b18b3483a307445f0801d06a602f405f834b179a03d45e380a50b0e10f41f68bc903721d8a1f6c0bf07d3004c7d68b3481f30f9c07a80f90a2907461a981d117a60d2c5e680f501f203dc0128b330a2e171c2eb8bd907d214cc2ff859f17122f3c17b814d1a821a9437d83ec87d303d407b81d117a6171c2aa83e88baf16742d083e90bfd171e28b835303a2175c5e9451783a22f4c07a80f90c8614421f6c58f07da476c1bf8bd687d318fc1878fe886a70d2c5e6851706a62f3c215805501ea2f1c03c80a507d22f5c227844908a22f7c5ec8be1038a39e42c8867d0cc61c042e343e986962f3428b8353179e10ac02a80f5178e01e405280e70cf22f84229844d17be2f640e2837f015e19f4349870107d119e60fb842b01ea2f1c0528f910b0e1ab47e586f7038a1a445ef837f08962f6228bc0f501f2493c28b435388560d2c5e680f5178e02941a981c503722f7c5e48453089e004c5f08bd71ad22cd21a9c42b06962f3402a80f5178e01e405280af0cf635fc33e86931a9a35f4380835317c219e42248bd70b0e4824348c42b076119e607a8bc700f20294215834b179a015405786930cfa1c041a98be11afe35f4073802317b21a4413683271f9219e2348cbd9085601e405280550cfa1c046bf8d890b1e171a33ccbdf089e2f5c2c38e628b8f10ac1f6837f06fa2f5c5ea83c707862cd4298d25b1b850d4e21580e700461144229844d17ae2f7c5ec8fc906fe1a420e8c5310d26074407a8bc7068603e407b80230b8e0d4c5e745c78386039c91c4353a44a0d4a299c53317be10ec5eb8ee523b514ce5998533099a476a298c1d1068203d45e381c306962f3402a8079014a007433480af085602f42988bdf0b8e10bc2168bd717b2133465a45c781ee03e40e8866901ea2f1c0e18079014a0d2c5e68055068202bc00e842b017a14c45ef8b33244e14ce5eb843517b217442ea859d0c7a17fa298c4310876489c5eb4341803a02fc92780bd088e2f6a0e8c0f5178e070c1a1834b179a03dc05280e7003a008c5f08341017e493c05e8bdb088611142208bd717be2f642c386310a6612a45ee81d10e761bfc2e3873f0b1e0d4c5e741d1a49e2f6c2228bdf01461a4c37481930a6206842a581d11c622f22299cf2f0de614ca1a0cbe101ea2f1c0e1834b179a015403c80a50b8a19ec0578d7f1a9a1ba46be834109461aa45eb8587076e004433c46a9894613342998bde868303d45e38079014a070c1a58bcd00aa171433e87010cf61c546a686a917be0d042c38bd7196a0f2c5ec83c517b63e345ea43418c620d0c1a58bcd01ee03d405280230b8e163c1a98bcf1f060bdc1a046a986962f3402a80f5178e01e405281c30b8a35fc6be867b1a9a00947218bd70b0e0bec117ce21045d171607b80f5087e10f421c8bdf17ae2f646808cb4868303d45e3834306962f3407b80a500460d4c5e782fb06810d4e19d826c8683070c1a1805500f209241948f83068228943548d8d0dc235fc2e283529b2719ec3718e02869703d407c801d069602fc92780bd0a2f2f6c22084450a2d0d2e6ed8bd700ae03d45e391b706162f4c0e180f701f22ccc18885ff05ee01e40528db117c2364c5ed842f0cf61b8c0e180a50046380c1a58bcf064e167c6e54d9381ea2f1c8db82f706162f4c6ed8bd71b622f8400e8d93088e02f4071824e9b63015c0e18079014a0074011843d0cf61b8c3618f3917b636c405e8f1101c62f245e88df91cde09bc701832704ca2f3a6d8cbdb038602942228db117bd3ce611e8b351bd308ec3334ddb81ea46dc07c814d004a32d41df844f0a2d1a461f683271bd10296011828f014a1a4411a4cd58ec204fc0a38bdf094612b42a48bdd0abe491a372cbdb1e2203745e48b3502ba370a348c2f7014a02a405080e704762f4414a8bd306162f143488697847a2cd2348c1632445029e01280231e72167417080a68cab00c4329c653027d029e81991da814b0a3c5e682a117c202942e88bcd05322f3c14f8bd3014e0cdc1508be10aab)) (q (ReplayFast.packedGroup 6 0x3d41a092471acd0a6e0538bd700aa2f142568bdd015e2f3402980a5060605040fa8be101ea35fc6c48d8d045f058491641f5815e2f340538bd700aa2f1402980a50b0e0ca46bf8d7d1b1a08ba0a0c0dd17be036c5e3829b015e2f3402a8bc500a602946bf8d8d02822f8415986a68283029c5eb80a50b0e08b2057c0dd17be02bc1578bcf056e2f8403d80a505522f440638055178a014c15a8bd3038e19f438080fb81b62f1c0538bd70a1a1cfc5ec40af81ba2f7c06d8bc700aa2f1405280e7003a008c07e80af01f62f8407a8453046a02f417b86d30376071c5e48bd30c863b240f6854881f703ec0a0413b82c6370a07dc23d166a029c6f48bd6815f05040538bd7015e3ce45f040af80aa2f140fa813b027a03745ef80fd01b62f1c07d80a717ae014c05280e7004603d42298235015e33d466a86430c3a0c5a0fac697014e2f5c02a8bc5095a2f74251814101ba2f7c07e80a501ce008c19481f50376071c5e48bd306822f841b486668683114c3218f32865303745ef80db178e0a6e03e83c683eb07d46b3414181ba2f7c07e80db178e01545e28053014a00745ed8e71088a2f2405e81bb0a1a2f6403e86f90cc61b9207ec01d017e493c05e844517b5037601180dd179a050415a80fd03eb0bdc11a40fd81ba2f340a082b500aa2f140e480a717ae12d406d8bc701fa03ec05280e700462ccc2ae86d300f601f45e78bd9066e229411a85a3061a17fa0a0c0dd179a15745e980a717ae039c02a8bc503ea1d846b680dd179a072425a80db178e03ec02980a500461b4c14d8bcf055e03d411a8be1062e3b1430e8631101d037622180dd17a2029c5eb814117c2161c1948055178a072425a80a501ce17147ce86d28653029c5eb8055178a039c15382ab179e2f4c181838d0ec1050606e8bd100aa2f140e480a717ae12d405280e7055a0d0407a86d302820c0c0e8d20d179103d606d8bc7004601ec03e8bcf01ea2f620a0c0dd17a20ab41a08055178a07240538bd7096a0294073829c81bb01545e281c9014e2f5c25a80a501ce031c06e8b3500262f240e88be102820a760af86728283008c03d807d179e2f640a085a11b9507460638055178a07240538bd7096a02942c3800c8283036c5e380a717ae01545e280e7064e0cdc5e983030ec237c473740dd818e037207ac5a1033a09b206ec055178a02940e48dec801b39ec00683b681b703740a08be10aaa2f3402a8bc503820294156834101ea036c6f68b3481eb05045f08055178a070403c80a717ae014c052842b089a114c33e8bd917be1bdc1bf84b5075d037602a8bc50aaa2f3417f8bd101ea15545e680a717ae01545e2801d01ba10ac2179205017a3c4459a8731179103765e880dd17a6031c0a08be100aa2f140e08079014e2f5c05280e70da612d40cace1f17bd037607a80c702822f842aa8bcd00aa2f140e08079014e2f5c02980a50046037433a85170a661bec5e7832704da163c2d0923c81bb029c5eb8055178a0074215842f017a2f6c06e8f11166a3f4c5e440f582822f842aa8bcd00aa2f140e080e705720acc5e98bcf065203d40ca41418aaa2f3402a8bc50382029c5eb80a50b0e10f42eb81d117a2031c2e3830302822f4a0e8c5d7014e2f5c2aa8bcd00aa2f140e080e7054e0aac5e78bd306520c0c0e8829c8baf029c5eb8555179a161c02a8bc50bae0bfc2e245d780aa2f142aa8bcd05fe171e0538bd7087a01545e281c1014a01e4029867d0dee19ec6a68555179a161c11745c5814e2f5c02a8bc501ce007405f924f017a2f6c222844117be33dc5ec45558aaa157606391f48aab063c2ae8055178a155415782b5179e2f4c17e85168aab01540c780230aa915760538bd700aa008c21e8be1056e155611a82e101ff120c07f453380aa2f1403c81c1014a014c734451780aa2f1403c81c1014a014c6c9444380aa0bfc5e2414185560ac45e88bcf018e3f2a074c055178a007471780e317a6362c1818bcc814f0d4c01280a7077e01545e2801d08aa493c0748bdf097e0f4c59a8165028202ac0dd81c703822f245e98bc71cb22f441e28bd51aae19b438483d108b6143460f43d18bb248ca1e6c0330eca0f1e2868bd88283009405383bf01d22f7c25f805507a62cd40b2924f09462f14073924d028103a69278055178a072421880e907a62cd2074c025014e0efc2518055178a029407383c7028203a433943c780aa490a053c0a705ee01545e28023017608d417f8bcc814f01545e280a501ce029c215844f0892110c5ef8bd917b6072403e924f0da612ac0a1c3cf17b9029e02a814319ea19a41e38b35079a2f340538bd1038a05941e18e6d17a907160638dc2814f2ccc0e282a90e6e3c0c0538bda879b0f1c59a814319ea19a43438d4d014a0d2c28b8bd1014607121e3c1430d121c2400983cd078e0f445e48bdb17aa2f742ad925f0aba2f440e2925d2435145e052816182c2019a1a5ce6b02c30014113414380aa2f140128161039206ec5ef8bc900262cd41df8055178a039c25184bf02ca050a0b0c055178a039c09f924900260f440b08bc8838b01545e28053014a039c012834b05560a9c5e98bcf038e01ec0e285171afd0e363428f82869701545e280a501ce007405e80db017e037c59a8bc902ba06ec09f8d6701d333d400080e8814f10b45f08bd9014e) (ReplayFast.packedGroup 6 0x2f3402d8bc500262cd46bb86f70cda493c0e8865d053e2f4c1b48f9f1b8507460dd81c703a10ca65eb82a900262cd45ed822b17b235dc37a8d4d0476256c5e6422b97b602bc6c58bcd17ae493c1548013166a08ac5f082ad017a007c1948bcf0b42174c136835924b22f4a194c42f00262cd492782990cb108ae1508013166a493c7d640af85522f5c05d80b900262cd4120823b17962f34018822b17c23e4c3568d5d0dee198c7f28bc924222f6c6f2844117be2f6439e8f2f015e2f12115c013166a00c400780db08a62f6c5ef924f1bbe3bfc17b822a85530ca41548bd686530d4c0f9c23b179a07cc2288be105420ca2160c455183e1d941be92110b72198c37383ea83e7017c0098b3504822f2c018823b179a07cc0078d6b179e01ec14c92110cc6357411387e505ee2f140ab84cd05822f7a154c23b179a0aa45ed8013166a09045e5803124ae48445ef86630cd2357434f8a5d181607421c0d23117910d3e2a88e3d24210ca6227844917be2f6403e82c1878a2f541e78bdd00262cd422e91628553036c5f0858724a108ae11580311a8508be9148bc4840700a41c0838917aa30445ec41d78552067a0b9d1fb17b1058606381d68027004c5e483d307c22f5c5ed86fd17b2480c90983ed07c6004c5e486fd17b210bc02b91ed249e2f742ad8173047a075c5e6869d0d32482c37c8be100f614b20a2c19f178d05065eb8bcd0526015c927842b001e0b045f0844d08a62f645ef807d06fe050433d86f91afe35343318d7d075e3bfc25482f7045e2f720a0c00f037e07245e48bc5002602bc59a87790dea1bdc6a6866d1b8605840ac814081f307240e5923481cf08ec1e7844f00a22ccc5e880e7077e128c2668203178a05940e286631b1219fc194823501f20bdc5e38145038e2f4c1e883cd24a90ca692782b5055e0adc5e98bcf17c2071c03d8ff281cf0e045ea803307122f64227924f00ce1d942ec8be1056e039a154c3271cdd0a767278bde853748745e741f584722f2c14d86630dda08e45e5829b0cc61b9c35780db17b610bc03080b5053a07d491f429d84722f2c14d86630d5e1de45ec823b179602d40598bd10ba23ffc90a429b8062094605f806683eb0adc26d805d001e128c25684a9178a2f7c0a884531ba206320bfc00f094612b45e2830b02ad051e14980c7001e36246c68dc3069605640b2814185ee053a07ecbd500660f443b28bd901eb19b426d8293018e32d41e284a317aa14bc5ef84cd178a03a45e983d11b7a07041e68bc681d32f140e38dd281cf19b438486630dce10b41e28bd51e320df43fc83eb095e2f8206ecbcf1e522f1a06dc0db17a2031c22383e107960f7c1eb8b3517ae2f745ea81751b8603a433186af0dda357406e80e101ea2f3407e8bcf201238cc0738bc501561f4207ec0e1088e1f9407dce33178903d602e87c1047217445e78bcb0b1e094206ec3e1166a036c22380fb179a03d406e40fb87be0f840c68bc901b62f4459a80c717ba05d46e186631aba1bb407483d717aa0f2c5eb837b088e003c07d8bc500b6053c0a882f7094635041d78bcf015605bc06380fd17aa00cc7f28e050cd21a7c90040fd852605bc06382f71c8e2f2c0fd8051001e012c8bd802917b20e0403e8bd7086a34fc33d826f0dc617541a7826481f70bfc39840f597a22f240b780b3018e08e42ea85d11796163c6db83870cc6336c36e82f7246e35c46e0923481d3031c15c82b3056e2f4c5e78bcd05f635046ae866307c22cd40ba8dc281cf016402d91ff166903765e880c700ba0adc3e0817e81b70f7c22384d700aa016402d805d166a2f140c481650bbe2f32057c00f094612a40a8817d17b9029e35780af014e2f3a057c43923ea080415a807d057a031c11c8cdb061646e45e286f903822f1c19b8efb04da02b62d8828c814f16448fa8251249502961bf84390dda0ec42c38bcd0ef2128c02b807d0de208e45e886671796031c5ed86f90e9e2f2422a8f110dce01740e58bdf088a1f0439f8bce80ab038c6c84053966a028c05580ad00aa014c1568de480ab0174907405397922cd45e88053085602f402a8bcd014a02bc6b88bc9166a014c05340af966a05748f740a788561752052c42b1c31015605180ab015a37b2029c2b705722f347e98bd2801f029c5eb80db178e003c21d8435078e2f7a007c00f01ba2f7c0578be101ea03f40a08055178a02940738053179206ec14e4053814e2f5c0578be101ba2f7c0098b3500aa2f1405280530282003c07e80f51baa071c70f8bd2815f003c06e8bdf014e2f5c0578bcd0b0e03f40a08055178a029400681bb07d22f22007c141015e2f3406e8bdf01b62f1c02a8bc5014a039c2868bd900fa03a40078be105722f4c0e38dce801f03a406d8bc701ba2f7c2868bd9028202bc5e680a717ae01545e280a50b0e003c79a8bd30b220ac45e740e98176050406e8bdf00aa2f14073809f249e031c5ed8bd101d20ab4153814717c22f3c34086fb01f505060578bcd01ba2f7c0538bd70282493c06380fd17b62f4405d80e9055a0a9c5f08bcf0b0e3e0c7e180fa8283029c5eb8055178a12b45ee84a3015e2f3406e8bdf014a05040dd81c717922f4c0098341166a3eb45f0414180aa2f140578bcd05fe0a6c5e980a717ae01545e284ad17ba128c06e8bdf014a039c0a081f517c2))) (q (q (ReplayFast.packedGroup 6 0x3c015814f0c3e0c2c1848bd3052a00cc5eb80670cc6485c713816f17be2f2421d80f91e2201c66ea80012421019e0198bd717a200ac36e8013166a003c0a7830b17a60a5417b8005017e014411c8bcb00ce2f746d68bdf087603e46688f2d06a22f3c5ec86311ffe2f82033c013166a00c417b800502ea07d46e08be1246e019c7888bc88067004c59a8bd1001e00ac0a7830b17a60c24005861f05ee001405f84c5099a2f745ef817501f2485c33186dd1b82492a015c00b029605640098b3517a2001405f823919b60a6c5e5400b800a02fc0098b35001e055c0a8815900562f5c0198bd100162f34185831106122f4c14a92170cc619ac36e8d8f0d860afc925826f052a056417b8005016a02cc0098b3504e237045e79237040209945e4832703d247dc1a6400b80662f440158bd7001e055c0a8807102b20bdc00280bf016a004c59a8051044a0a4c053858701b62f8407281e901ce076c6e181470cc635746c782270a92002c321861d1afe2f4c65981c30289029e0198bd10526004c59a802b17ae003c0ab815100e2001405f8658806700ac5eb800f02ae0544038815905ee001405f8013166a00cc5e9830b179a370c3318d5d1b1e331400280b50166161c79b8be080670014007815702a2056417b80bf00262cd411d8bcd053e391c0e8402b801e05440ac800500262cd401580e7078600cc0728753243d00ce1e4802b801e0544002801300563c440c6402b801e05440028013006600ac5e84033802611540078151000a0af40f380e48057037c0c6400580262cd400780af014e2f5c09c8bdb00660014227845117be2f840df81c917922f1401580c701ce2f742a88fa2805700cc0538bd7000a113c5ef81c9178a004c59a800f02b205d40a884c517b90016019813917b6029c5eb805f00562f340578013166a00145e281c703922f4c5ef8f07183a2f3c5f085d901d203ec3a840e9814e2f5c0158bcd006600145e281c717a6017c7838bcf01fa198c6ae87e4800b031c09c8bdb01d2029c5eb805f015e00ac5e6829300262cd4007815702a20bdc0ac80fd0cc635746a08227045a2f3c0028cb51c1602f45ec8bd505660b045f040fd80262cd40e280ae818f05cc5e9803302722f6c0538bd700262cd4057802b179a031c0ca8bc503922f7c25f8bdd02ca370c1e280fc832b128c09c8bdb014e2f5c0098b35098a13345ee8bdf02ea1c4a0b9c033014e2f5c0e381cb045d00ce09c8bdb01d2029c5eb805f015e00ac5e6829300262cd40638173179e06545ea803302861fa4331807d001635745ec822708923c1c17d8bd2832b029c1e28bd682e703a4057802b179a0a4c0098b35018e014403d8d7f00262cd4057802b179a04e45ed8d8902862f540538bd70786051a0a1c033242105060dd8bc88273029c92840e9814e2f5c1a9814317be02bc0158bcd0526031c0098b35027205040748bd3014e2f5c02f8433183a2f820a1c0af00562f3414980c700262cd409c814101d22f4c0538bd700be10c421f843717b62f845ec82b91add05060538bd702822f7c2188dfc8283029c5eb84bf1bfa029c9104139814e2f5c02f8013166a02bc0158bcd001e04e40a7815105ee13345ef8431087e10dc5ed8be117b235bc1598bcf1a8235743318e6d248104e60538bd700be004c59a80af00562f34063800f02b201c40ab84cd17be10c421f843717b62f845ec8d6f1b8636ac159866317a639045e740fb85ee003c0ac8139245d039e0be815081b7161c06740a7814e2f6c057802b179a0a4c0098b35018e3eb4067c0db17c1029e1d580af00562f341498013166a031c9038141085e2f840538bcf056602f402d8bc5019e039c03e8fff17b1039e02886f91afe1fa46ea86631b1a00146e1813d044d033e0e380e717a5029e0158bcd00262cd4057920717c20eac0a080a717a60ae406780fb01cf07240ca40cf80562f340fb807b085e004c59a80af0526031c028800f0df235fc6ea86631b1a128c6e1822702b204f406740a780562f340fb807b085e004c59a80af0526031c028800f014e1be46bf8dd50cc636342518dc3044e056418180cf82a22f12053c42f00262cd4057802b179a0a4c063800f038e2f1405382270d5a35743318e6b1b86001c0ac815109463922053c02b05f62f32033c01301ce2cd2015c0a7056e2f84057806717b6176421982af179e01ec15a8bd3051e01740638013166a033c5e581f902862f5c0528013166a014400781cb248a1be401587030405050e15e80130cce2cd2073cdbb242102960738bde80cf029c05782af179e01ec15a8bd3056e2f8414780c700262cd41e583d717ae2f5421e803300ce1fa433181cb038602940b98bde819f00c41388d54814f01740678bdb1ade2f640a180a717ad050e0678bdb00ba379a053c0cf17b601740538de317bd029e21a807d019e2f6c05780c700262cd406d8be1052e029c3f480312495029e0098b35001e03e40e581c917a62f14053814f0cc61daa067c14317ae02bc15e8013166a199c0678be0828702bc0638013166a08e40738bcb17be00c421881f317c217641a7814283e702bc0098b3504723f445e540af84562f6c5e881f3015d08ae5e883cb015f2f5c05780db17c208ec5e683d717aa0dec3df81d184822f2a057c0af17ae0aa45ed822b17b20ca45e78d6b1b16) (ReplayFast.packedGroup 6 0x3aaa0f9c54308f63ab20f8c5710c12176c3a187450e3e1c848ea41e9841e1c7c36390cb0afd076e02985f91d71075e286842483a31d1c31c41cb88ea0fe48ac849e829b47c47b1814d1e3d0726327837506e643bc32341c5975a102c5d5403797d231b201ac02d006a00dc5c64107820e0714082810910c90716451810313cd0276069809c837f16ec8aa417b82f60c4a0cad211085e3eaa0bfc24b220d05ce079903e82e308cc1ad910482db16547a0832a82d732942078bfe82cb034c020809882c316bc7dc415d8bd637da0adc02704ca09ac15985ce828f2a442bf41458b620974145414388ae176a0a0c3a7093d04fe6558e44807f011c01f818882770b546cd8e44827313e426840fd804a006c09540fb934e267c22b898281c33f7407084ed09de2ad207cc05d056e41a207ad1bf238503a622580bc81cf18a41b940e19fba038457940e388ca10a2070cfdd09d62afa06ec0dd182e05ac5b340dd82b6058c5a840db81b6230c45484dd116d036e06d88ad113d036e274900a819f223444884e91131031e67c8548817f17d42fe8316815f15c42ed8cad0af902b65b48b82815711d43038ed7093e136c054c39523c9029e1d084a0814b16c42d2407184964172035c51f13a5019e80e818280cb16c412e85aa80a70fe471c40339272148428e8aca806316bc2d98208805718a421084270027035c04b401181220e9c213400f8b664472006c5fb0be60c52005cb5302ce05d40b64007830a0c048b9400585f60d42001c5cd0baa11342d54001800a0b2c0098003000200145e880e5052e033a001c001000a037c5e8829517a60a445e7829717c20a4c5e680a9000e2f140098b3500062f5c00586632456128c0bf84b517ba0d045ef400b800a004c59a8007178a02fc09d400380020a545e98291179e0a4c5e680a9000e2f1400280bf016a004c59a800f1666336c182830d0716058c25192172456198a000c007178a001405f8013166a0004055800300163c42001c0010026003400280e500064942006c0010156001c5e28005017e004c59a80e317b6002e907800317ae004c59a84310149000e0038bc5000a004c217843d08762f6c7888be100a62f7a000c007178a004c59a8163000e2f1400180010281002605688a4800300140018007178a07045e3800100162f34008800917a202fc0098b35001e00345e7921d249500360f08f28800700040058bcd0022001c5e28005017e004c59a80511ac2000c0188d6717960bdc0064011800a003c599807b00f22f3c5e38201066e3ca477d88a50b620db474b400b80262cd40038bc502c600040038bc5000a02fc0098b350016198c33480110d3e2f240dd9201097500466ae867f000e2f14002800f03c21f9470b80dc801747f40024009800e2f1400280df179206ec05f8013166a01446dc4001800e2f1400280bf00262cd45e981c700022f4406f8bc902ba00247df8bcc8003001405f8013166a01440038bc517a6071c0008d7f1b1a1be43318009179a0c0c1a540098016004c59a800900622f2c006c1f9000a02cc11a4009800e2f145e981c700262cd40288005017e1a0c000c00b17a6001c5e280050162004c59a800f00f601f40008009179e2f640068bcb03f6201c5ea80110cc619fc0b18da88023001405f8013166a003c0a18db31e220e02006cbd300262cd40038bc502c6004c59a8009000e2f140e38005017e0bf432a400b97a6002c5e6800d00222f54007807b179e080403e8bd9000a02c44038bcb00f22f1c004800105ee001c5e281c7017e004c59a865502ca00ac331867f07862f5c3b0850d17bd00ae0098b3504a20012008c00d0012000417b8007178a071c00280bf00262cd40088bd101be2f240ae86528023003403c8bc700120bdc0038bc5038e00140098b35001e00447888bc902ba04fc6d2868703421b8c0eb401185ee001c5e28013166a004433f8163027d00460098b350cc6050a006c007178a071c0098b3505ee08ec32b8bd08017001c1128312800f00140098b35000e037c5e4816f00562f340068d5d00220bdc6a08bcf0016187c002800701be2f240718bdb0166004c59a8b33059200cc8bf8e1103e212f41138bdd015201aa019c02b179a004417b800d0dba001400380df17920c9c1aa8bd3037a12c2008c01100562f32008c00f029e001400380df0016004c008800d0dda001400380df1792038c5ed800b094602fc0098b35001e10bc1da877917c22f647ff8bcf053201940df829c805708ec0034011831a13145eb400d8cc6001400380df179202fc0098b3502de370a003c00b000e2f5c2668bdf098a2f740098b3517a200ac5e68005017e051c34e8707001a2f6c218855108b20f1478c8bd517b203d40a1400d8016001c5eb84cd17be13145ee8bd100262cd400280e1179205c40df855302c1001e5e8802b179a0a4c00584a3000e198c3768d5d001a036c11480110765003600584a3000e198c3768bd100562f341498013000a35740078bdb01ca10bc1d78011044e0bdc8fc400780262cd400280bf001e001c3b5814e800f004c59a8bd100562f3400584a3000a02fc17b800717be130c29840078526004c59a8005087600340df8bc91e2248441a580071c921ab2006c005017e004c59a8051001a036c0388bda80572f4400584a3000a02fc0098b3500a2)) (q (ReplayFast.packedGroup 6 0x185c169865b08de31f23bbc321063e1dfa3b5c01d002a19443b2876a8ee71e6c18f87988ed73d4c09647658ca2359239bcecb030243e2299c05b09fa1cdc0ee85328ec71e543c9879720761e3a3b0c6e90c49076602f805b1f99075602e805b1745027e0ec809f03a91d4628287508e63016c02c81dd0e611d6e3c98f970ea70c843f0473b80ba0164163873a8ea3016c02c81eb03151c4e389878909be1e1a3a7c2d70ce91d1e27a8fb28e7f2dac3cb43d587aa1612180c0950b660a32031c30100be016c03184fd1f4a1dda39ec5030242443a39dc21b048d1cde02d805909fa062a398c11903051c862af8f748e2b13d427f85848e2713b427387f68e07049c8bb849e8e03058c61b46ff80ba016c02c8b9505fe2d7a37ec05b00b230d45b0815f16f51b1602e80590eae1d7438f865f0d891bde2dc85da8de705842fc8eac8de3078484f46e98c1618343eb46e58896113481e46e3a336072236ec5030d5f04848878ee70bfa1b7435746e18b4a16ac1598e1082af0ac40ab41898a06062201dcefd00751abe1a6894b073a1aba36ec2d91dcd1b4e89b899509be261a004c00905091ae635c8c0c8d8f40f41b3445d8c161172361c4ff09411b0666e849e81c32d2487e40db81c2036a357ccdd128d1ab62ff86a989061204014403797d200dc5f6841318f5038e2d980e28d4f19347fd8569173e1592352ce4307c91a5e032844d1d1d1a5628d852323891a4e2d890148d230c8c5054689a1d22dbc0dd8b548d0f16c42bc825b0b4d070e0e181c10376071c64141c38d0e06e40e18c328d0f309461146858d0a30fc0dc8c2c8d0b07040dd8c8a8d0709746ba468184360bd233ec5f9099e4154287467b96122c3a28bc517124e147454e408787da39d40434335866a2d2a33cc0c11f5919d61ac83388ce73dc474291068cd70bfc637403d80b200f48d4466788f6134a32ec31f10b9195632a90608cb315dc20085ac8b3317e42cc85148caf147c49346558a42147c49446539066148c44644e18ca6138443f84df10e9138627084ed1499194e4398a3b09ce290a31cd0e312e118c657584eb1631177e4bd896f063a21522ebc64721de19222e9c39b22e10c161848304887710ec6ec87788a17142c09a849a8ba3109460c84208b8f03f473345c584b615e48c344bb88f212ea2cac3a1039515762db8160841715e410545558a063b7a2a9c4570bc113260a584c88aa3450401485791edd04ce012801b026514ce00a801d00b21f12084d141021114c610a821d0051042630f8d4923e504162398498820704248de8105020627b2084c8a910820424435452f94da1474489452d94fa147448c45178a36148c4a444f7a0fa24ea26ec51911e913362768a86898b2c542758ae6897f034448b810914e912f623d85431ffa186c72e84d28977024c09544b18476229414244af848e336c14243d586023ea21e0c3d507823f120abc5f70be217f406540f781ee055a24ed16901a111763068607149d114630391e4821f043c08f80288623371418844498c224222221c3f523d110fe0dd84ba887b07ac6bc443b886a3ed221bc40724750d36281834c886319448cc44158ca2472a1f6c42f1c490fa62d98eb087a300b47d043cd89ee437a1e4c05d0f810f1e3178f1c82cb06bc0b243c388e642e21dfc50114c50ede3038afa876b19447bb43b3825604bc0248edc875f35b46c692191ca50e1e2fa900486a311542f0431199c60822068c0d113fe0c444fb838714320ebc50e8a1b01a227fc18889f70a4e0d421d7ca1b01a227fc1d7847520e50ec67ac8370875f0ebc06889ff0f9614644f4850310ce0c8487b89b8875f03444ff851b0a32276468e89e887570b2c89a41c98c9e07221c6c18f0a290e2e2379027017d0e1e2718a1a87030b1c1b8435388ea3d3a1a6c11f074a12721a0c2bd22050c4606889ff0a3614644ec8e2913d1034650d834101a2219c1a681ed03ca0c4419089b90f96139c27689f713d214ec7a4847321ca0e7405e90b906b633fc8f9434d81a2219c328834d0682139c27689f713d215b41eb90e4869b136c1a0c341143a0c44292835114310346282831101a214d44fb41378ca23bcc75740d1869a27a40f580d1026e3d32068c65109be11c41a08a1d062214943b980d086a3337c2de8a10869f0e7424c434d8a021f2c531434b98d618921a0c53906210ca62d98e8c862319441a0832914320c4450e84db143644845084341a39623ec290856513d23b7420a8e9a83bf077c2b5432986523a4c4f443298652148447d432988aa352a188ca1b06223d0c4dc431186220c842828866862315a40f58f4310ce26e41908a1a852b0a5424c430d83da15b2185c57f1e960a42184c3091652170459643098b7616f4592430596562cc42dc8b2e80ef01dc02880c11f790bde05e85450a26143c8798e4a858302f415fc5450b9240f2154d13b07fe02f214ec3f922b2120c0968049008237aa14dc571206a303c7e742998b56169415985d4852f3d442ed40af8b7a02ba14ac56519da15a2149c4d501da40b2148c2d105d90a3e1238251856a08d2117ca4b1b5d08b6812871c83a316f40e8403b8076060a09dc35d027507260e4864884571474471422986aa0b7475a422782323b02101c359039243c2100c64f232d07e6169874c83ef149481a41f58a86) (ReplayFast.packedGroup 6 0x204031805f00b61e543c3878d0f1e1e0c3c085330162136c26a8712816315c47b887570e3e07e42448fc0806b02c426d8035030a090400a80630102007409882c700ba016c7cf8369062603747d887770f7a1f6c10787b681bb016c02e8185002a018c040801d02623e7c1b4831301861f8c19187bc818719ac65f8c42806b018c01a8794816300540318081003a04c40c282c7057a017c02d805907ca002c22a87930efa1e343bf878f0bc2083c6568eee81030004040870309163b72040c00100c6020424583d707aa020e3288d1a810306140008127039d00d63bb87811f2e1762000c063006a1dec295800109f214d47894035806a00040318185003a0054040812d0a5217dc12082f0806b005400e8063025600d425540818162016c02c800b1f3e13e40f740358002018c02f805d00b600d43bf87d91f2e0e1c30f85d909b6135201ac015003a018c095832300c6061402e805b0eee3e7c2c687bc800306141638081095a19e401a800106461eca01ac4ad00b601740c28015003a018c040812b0cf23e7c1b483130ea5000600a801d00c60204095867900b60164005848b095a016c02e8185002a00740318081025619e47cf836906260164005856301ba07342c284db0a9602c41638097057a3dcc00080c301060f441ec865b006a1d743af865f0cc2177421984591f1e1c1c5a78177169a363415086aa8107020c3b94679895a005400e8063010204ac02e805b09ca3e5c1c385d909b6126c38945d980ba016c189834300c61d8a272c7d90efd12b600a801d00c6020409584ab8f9e018c3ca818500ba016c7cf8369062613921e8c185058e005400f82228103061404081cf84820bd2040c081027b06141208e448103018c00e8015025a02c40c282c7012e02040e7877b0f0204f417f82fd07a2018c0c287930f021e2437482bd00be01742ee87450e821d6457887610c6a12ac25687971f3620443218cbc827b018c3c08789030a0b1c3be805f00b2176426d84e3005e3acc33c86af010604f43c246af80be017402d8bf519762fac5f384a91c3e2fca33cc185058e018c3be879300be017402d878f0b721e442d7878501063c2c5f245d980c606143c982bd0ec21d7432f83d10bb912d6150867887a3018c3c9851d005e148c3c286af0f2216e43c743998a7240f20e7c08100c6007400a812d06421e6c0e7805b00b202b428e84ff005d073e04083210fae139c0c282c70f6e1e6c031801d002a04b4058809700be01640f781cf02c613fc5da8b47096a020c5e187d30ac21ea20e7c05f00b6016427f8bf101061f4c09ec3a118b102060318185058e1e543dd87b110161f8c09e8063003a0054096848501620614163809700b601640e7816f02ea176438a80ad17c6125c04183d10dfe199435d808107311c5603181850162017402d836903de13fc63382fb189d1766058805f00b631d42ec8c368dff02c402d86fd18e2176627f81ee839f017402d805916b60bec37f8369015a2d5c27f81cf005d0e661bd83988b1b0da4189406380c61cf439887510e2906263288c52830b06240c245638162158c0f741898312016c02c858d0ca21d941bc81eb0ac617643b5800b0f0e14843bd45d98312163432883790ac6176232dc32123461f5a2c6c1890b1a0f7c2ecc3d71db9163632d802f00b20174123820d0a66176431287570e3e14642c645d9805e13bc27487870e621e8a2c6c7fb1dde1ff20c4c58d030a062432880b700ba016412387510eca14cc1b9820d0bb21dac69382f31d9617f472a8c7d06cd1abe2d78eb28bb319441b983430eca017c02c84ff1d220f9470f8395074217643f985230f59176629285830e3a1c8c578875d1a5618942ec875b104d1766357805b00b205d40b38b5d16da17645b346af8a721e5a2c6c1850312017c02e8059005e16341f28395048e0834299873b07421abc3a384ef09c61e4c3c687890f1e1e1422b8fb3015e1e5a3a3c6250eae1c7c2c1851b0fe51cee017873b0a321e1c3fd84ef0e7f430c2c145338c0a3e64299473b8e621c563d1802e8b1b0f6401781850312017402c858d0e6213f412387150a3a1e9238ac20d0e62136c30586250eae1c7c28e87ad1dde1eba2c6c58d005e061405880150e761c0c0f7809706f218a4214879e8b1b06140c48507075a16343ea83210f0d14ce30686090fb906160c4818500ba016c02c801d002a091c10687c70f923bbc30487230eba189426d80630efe002c277812b0eca00ba0c2c18900ba0164191878b048e083438a87d900c71d440c280630e8e14ca38ac05d00b60c4c8ce83430e2a1d443c9878d0e7e1e3a38ac00700c6136c3b1448b8a061c520c4c65b0f9e02e405b805d00b60164123820d104a207c4108eef0ae21c743938af10d9a1f043f181890fd6080441485d51e4e16f477683430f31062602d80590522420c18e810109161e540c487fe8f83017402d87c08cb7017402d8059048e0834412881f1042196c3f187c186263e5c1a18b6b1051196e410882500b20174123820d017202dc02d865b06860dcc32788290baa16f4776879986062fba32dc73b0f76196c017805d00b2091c1068eef0e3a1af45b588290c9e08043f582d30656092c28d88231d6216bc3fa465b80ba0164123820d1dde1c742b8801d0ca21d943d588291f2e08043f187eb033e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x217427389e08f23137c276885e8ec311d43b044dd8a4213723c7c39d00510c36150830d01791e3629089ea8f173d0c22988048f13146445346a789f201d40f58c448a7b14f435347878a6a41e23c2c11500511e0e16583708f031e043c1852113c91e0e290832311411e0647b832310711dfe1ce810e8efb0b848c646a78c9a1a9a3bdc2a1017a14dc71f46918d2223223bbc505026d1dce29b850f23c238fc1fd83ff20ad0d861b08f9481ff066407f476b88a6196a3b3c51915a51d8e457832313e51d8630090a31bfd1d7e08980008eb714744a7475987aa39123a9d1e30a42250a1a8c7690eba149432f83511c7d1d460f68d328e8f0b5c178821f1a0e3b2c39fc0ef02591cf613b85da816f02dc661429588e60a52082c4f302090a567a484f30529199e29a86668e770f9c7284737812a06ca398c34515e21af4691852519e6063c7f74721849606fa38ac6511b3d1c4e16387078ca23d4a380c5bb1a0910562dd8176826f079409b84148b8f171c89246b7840e09aa207c5730dae1b6438d86b70e5e1604663840f0b2d0e361f3838c8dff08cc15d46fd872a1cfa37ac2cb0dd30b1405e46e39eca191a360c6bf0d811a9e35386448d8b193423a8ed718fa14e482145d79dae14e481c83b2802b00541894141828210ba209c547017900de32783690bad001e01b8163000e2d14203841316850bde2c2876484ff0fe47a241e787ba091a01fc3590e6e00fc30d81c8807f0d6416b80dd0e9e400c1788efd040243e4765827f007e07ec15381e7021a00a4133840105ed1b06100867721f11afe29c80588003000436046bb8002332a35cc0010dc51ab600086ac8d53000435442038002080a353c0010d4d038600080e08aa300042a845d78002175a298c0010a61043e000810e8213000408442f780020bda154c001055104de00081368583000416041c980020722074c00101d105ce0008172829b00040a646af800235ba355c0011e01015600080548cf300046da466b80023df2330c00123bd196e0008e7284b3000412c45d9800243fa2cec0011dd109e600082788b1b000480445878002444a2c2c0011465159e000919a8ac7000479245338002159a295c00118a114a6000894a89cb000465844b9800244ea256c00122f512ae0008f6c8917000484b4459800244aa219c0012291097e000825e885f00048a04417800237321eac001153d0f4600090fa877f00046b543ad80023c1a1d4c001077d0e1e0008e7686f70004738436f8002307218dc0011bc902f600080bc854300046704029800200a2145c00119b909d629c8eac845f083c18541d98b6633ea0eac0011dee3edc4008eda839f15bc0b041cd86861f320e2c26d1b960ac4323416782ce3d1a0cac53f1c7d04ee30e813a830b16cc04a828a82ef197c40685dc82cf1ae4393413d80021b8c519913481bb000487b40c384ba430403240b988a637ba05bc7211dad02c61fc80531bc2144a043c0010d522edc01440818a7217e42f9850f0b3a0e62034c91f00c70004700405f821a01760008c0680b7000410b8a9f0aee1ab202cc81321e100e61ae8fe0806b14e43268568805f16c43164021873e126200fc0010246452a00ec0ed02a100568a78150800f07145a04001830a0904000801f002a020401083a900c6007400381311f8e061402d805905e202c42fe83d9015a06a471d84190a29001e01a8007005e007c0408001030a018c02e805b004200547cf87950efe0ea40db841f0fb238b41894035839e0612003c185039e00bc031800103ca16140c28369003e02040108015075238ec1ec8fa70636001a017c01f0002018c301802f03ca16141ec91b4805f180c0318f9f03aa13943ca401f806a007c0c2805d00b601640178241170e058c6204035806a061412080b0805f00e400f8185005e090402e805b00b2030c5ac836902de30ba017c035027a020400081850faa017c28c851f005e1f4c0f28eaf08ca08ba02fc185006a09046104039806a0bfc01c808100c61e543c08f97075a1c4c2ec403985fe007c01a816702c6061402f8059048239145c787dd0fc61f6c3f085711ee2161c362401f806a180c0408001030a0b1c03180b7003e083417a8c211c8a099405880dd07be0a840178507094602e41b48cfd0352021c01c82ff097100e602f805b02ee01a401c8c6118ae1afc614406980b6319403486bf185505de02d8c5f18aa1afc6134039885e016c02c803906f638940ca86f516be353452e408780be017402d817702c631346258be5188e021c624417780be017402c8b9d16762e5c5cc8b93010f09d404340b9806a0834178808101ba018c150850703b2128c1ef80b1003e02dc0c282c71842099437e8b810172017c02d81cd0ece05dc0b78700839b017402d81cd02de058c61840b980ba016405c8039070e0dec1b7819517410e1e02f805b00b231e40b18bb886df00e41bd842f1c4a065437a8d4d06dd02e60c280b909ae387c7ef436f830a02e402d805914ba0dbc5b68e3716bd0dbe17f815f1a822dda150c20d01ba0f7c01a8185184239140008eaf1c7e14e46d741cd80ba016c02c8b5b02be2dd20bbc05f00b601648f58b6281bb00d410682f10bfa02c402c800105ea180c040818500be016c1f280ad06de07940d4862d1fb2105c28a40b185e217dc2fe8e451842) (ReplayFast.packedGroup 6 0x22ca576cf210b560d9c0734acda0ce0d543d6452b87f602f2141c26704d602cc05d852a82cb0a0c6cb415781ce0de40b2815705092b2640f83708ff710cc3fd4ac387ee14a2560c48b1a1e19e42d64ab98006169a54fc2b304c9135e54d84d7000615dc0ff4a9b80c6169a024c0490fe52a3e547837495270bc416c828e8e7f1cfc17f82fb18cd1cfe7788cb6827f349c09f873f20cd2a4630182d70d592a3e17980f703050a3e1478372951b180c09682db01e6345c2ff404b8092012c17a40d58b6a035421147518ca21d4214bc5bb052d2a2e2fd83929513092c4c846a38b721a8a543c54914f702ec1b3404785e20bcc0238cf094eb2b645b58ae494e3424447147879dbe1e1a3f0c07508ca1f82536c025033d1bae480852113dd10e638f87331ed644e4682437d9cfe45541be84390dd5298e83587d321311f3e0b987ce8fc30f942d987e0927324e47b54a3fa12a28fa52ad08b135d285e50b851f0a322a6a528c10114a124f628f8980923b24f428d891c925f24bc4f084e313c529461ca8ecc94930d148114a479066137c41a4a458a3a148444f4a3d90ba13a44304a338bea3fea515cfb7095a003a512c51d14a528860898530943b16ec54b90231f7630542ed4a17951a146c56349478bee217c1dd8432927308341ca8a169003148449c47a38c36251a02fc2d700bd1b0601f86c08a7b186c29e43338bee2002183c6510f4500fe89e803e82af0ccc0ab40f7860e03da50dc2d51879001614f8004943311d46c347c18f823fc2299c4fb0a65285e0c2901b1db51f1e3e384e909c624b2508c6430391054e63b919f02a527fe2d9808d206120062fe880118f927de4c18eb693e301d40334071933a2c3c52a8b1700e229ea166d023059a2a5a4f4d15d1625266656b85191609262651f851914a125d64c48998874f0e9c1ea82f491bf237c28e897493cb01d408c806693b3110c48d49d38736246a4e7c5bb18e526e62b785fb22ae15fa4dac8ab0a42210a4d9c90b0a4229024b9c9730a42237a294c4330a5111e62da8eb080bb17f423c847700b9269e49290cc93070e941ce83a705163b3a4a1c505128525c6752820892df0c8c438487790ee0c8c4d948bf936a22fa4adc5bb089124fe576851d127d25364a691c680cf0774033494d8a3228224a5ca55121b147448645298a52008c02e49498a0a07ac03a9000928f13e429e494589fe3b7476f847518d2463c1ce840280bf017c765494383d6400249dc21f1e551e363c688fc9273147c41849378ca207ac17242598b6610a42108093011a0fc424582589207240c27484ef10e523ee49b88fb147924de27484e3147524ce4fe851d11f124c618f881091eb26cc27489ae91df23bc28c8521128923be562851d12651ef647a8b3f0f791f8e3f188f10a3e23ba3f1c521211d195e32b87e2925f13a426f89f09257294428e89089253469c1bb4927888a111c3634921924224dc28e8ac8924314642908948923f16ec58e4919831a03b40c548399072148c44947e38fc62a3a48bc3a1085112861d280470941043e145810f025600a41ce8000821f140c24d8503069e043a489ccdb050d241e27484e3157523ee26f8a468f931f24274910a9043208447d4785a0da1e12403c609100d240e43b84ed147923ee544893091eb2cfc49947b3a102279a265c4cb0f65234e19a813505e51c0e093870305e622c61d2839d086522b618f8895a25a01ae03589e290cf219c516851f14792236414821f042e209a434ca530a322902433c51b0a3228aa42fc5fd05b640b2422ca5909d22912414c2f105ea048c21948278866007c1794811902214742918a2c904b209449d851f1255209629085231525208e4398521105d1fde3fb8a3d0a3a2412410c5210a3e248240fc0b303dd204e53c84e711112046481851b120d203e407881110260c7c47848138a460c7c4e748118a42147c18f88ee901f203c51585231209203e290851f12051d4e8f187531585203627f8ede9017148c85b48078c16183452442958a6a0a52021c043050d1e9606982888b8f171c3d28ed6900314e419a8ffa8fff1ffc18f88688fff26ec191887c8077347c08d81dd036e00ec0d847fd81a225b44e480711441171e0ce85c68ff70e9c17945c788ea3fbc28a85370b8d195e29086568ff3148428c894c8fef148484247f583ca08223f9c0f10259137626e907f11e11fae28e8a008fd3148c44a47e589fe04da07fc149021603fa3f1c523126d1f8665a84208fbb0b1c3b247879ca241543c347db93fa14644f347d993d6146450047898f1223023ddc7bb1532147c56247d78fae2b2428d8a8e8faf146489847d5a3762b2427788a68fa7149468947d183d60632236c0b3017611b2345cf310d1611b23e7c4fd23991f2e53884e314e51f2656684e315811f1e828892e8087010c14447c5a23215223e0c7c11572139c45147c189da137c45847bd8a3e248a3ddc5190a362a2a3dbcd17225d1dfe2818ed70efe3b723d9c8bb09d222823d8c39d08b11ebe1d98ed68f5b32e418947a9942e0c8c469417982f20c4a3d2c79302551e8e28081eb0ad91e7e28181868f3711d48ac47998c0211d42ff479793be146c5024785908a2b0a1d3c1290f090e7e1d3849b09320e7c08743a788ee0a2c08783a709411e5604580bc8f27418c24d47918f22)) (q (ReplayFast.packedGroup 6 0xd3c3ac445780960bbc0a8831984720c621e9c3f71c710f2e24a811500b60a7402583cb02a20c4c11b885106e10f2e46980f0853b016c1e98a1b0c061edc14e891a8567230c46088c5207622f206ac4ed1189016e025821f042e035402d82b30d5245421d3c59b067d0ace02d804b042e035400f83cb05de087c30186a901e239341b88a870c420e3c28742218aee16b2094c577056501c638f8eee80b7012c10d821701aa007c10f817300b60824200900e80b7012c10f821b042e05cc06a801f0776049c08883cb041a053c02d8221150640b426886050a4a150403885cd060a09ac09487470c6218cc3b6871f1dde2c0c46584eb15a904a61dd84a319a6333c4d486330eda1ccc0948caf19ae0e6c21d851b224d04a61f383f5224e04a428d8d051549088610f821702e6049c00f82ef0c0608846df850f035a39342608379070a18a4213912884430fd4894412984422aba02dc0d50222053c025821f042e05cc00f83bb024e0f2c106805b1506134429281290faa03d448184ad0e3a0c845789035115613a446241298a8201c429283bb21ea1d5c38f81291b7e32bc726839507360dc42c1834316261da4854412987ea04a2038c401053236fc3148e4d06f1016e10f821b042e05cc0938111003e0bbc106860309b6016c0388dbf0a1e06b4726852509820dc41bc86ad070a0d0c3148427105101c626d90f50eba197c3ab86d514c23e1c1fa84c11dca39341b8834300e20e9c22b8a170b72247a22bc5db1a722a9c22b8b04874f1c7c8b38aa90a3e29d2038c0710ece146c8b38aac80b7087c10b860300b6130404343918a322c2a159c5a50b560acc57640f1a22a144206ac3cb00960bbc10b821f0c0603c406a812d01e603bc31086ad0722345c19f85a30a290596015841702ca108a1c8cafb0a9240e206ac04b042e017408a83a7073a126408a804b042e0e9c1ce805d01e20bbc10f862110be1e641c8850f1fd60354858485f81e2188426d81150096085c1d3839d00ba0f2c177821b043e1e641c8879b0a1e099c2928feb06860354414426786e23a24063881f010e099a428ce4d018e3fba3a3c8d115ba13ac58546318c62236a262c4c511b114ae1ff8e6081e30f4c02580f1043e04b4077821b0e8e085c0b98eb90a55055e0ab8aaa905343d43b487570e3e26e48548b128dcb2c0c28e895487a7012c10b83d281e3012c10f821702e6083430183d3025a0094077851520720f9c292891b053a15ec07886050dca00cc3ea890301ea12b438e832115e21c6481a8f5d11ad1b9601985478ea6459c868452b8096085c1e9891a89971f5446c44ad89963bbc07a43e187b610a21e9c115074e0e7487243cb8482012a15bc52b097109468b38eef119d07be1de80bc82af148c4ac404b8c060bd417885f70bf60b64722804b007a01cc2fe8c2103de055c32781c906be1ae41bc83b915f606bc75880cb1a1e2c5c2da823d87360fbc1c94157847a07bc17a82f11c8a012c03785fd18420f8c1ee894704a20c040ab9015035e06b4372837082af18a40ab4251893238aa11ec2510e060bc42fb82b701b6141c72281ef0c060bd42fd82d9009600f403780730bfa308411e83e107ba0f4c1c9840107f60fd435b85cd0136300c05e82bb068621441e5830501f633621e5c32110cd0ade1788e45009601bc1f1894684a30bc417a804b00de17f471588b107c61262110c51f15c507be122804a8247290c28c8a5680970bc42fb8e4505b217f417a804b048e094466d8a8f046a0dc407381c90e06048c05d82b7035206bc0f785490a2107be16d8a9b0bfa0f2c4a384db07b210a48948129a1ea1d5c3aa873315e22a8450b8a630f75012e16282cb009620a409483b9017904a6025870305e217dc09485071c8a054c16282f505b6308416c82c704ca20a409182cb0bf617f430181ef0c9e1ae458b822107260e6c23c422187061abc1f241ef81b6141c16282c7046a0b2c2fd85fd044207bc1c9839b0b6a12b471d80ac895b0af4716873f10f6220443f8a9710f907be1c181ee844309942fd85f70bfa07bc25685ad1422143a0f7c5fb0bfa0f9435783928253391416282f505e2012c4148123059617ec2fe83bb128e0f64295839280970b2c0f782c705ea431c61082f105b20b1413282cb1c8a17dc11d822102a6151c00d81290096141c056885f0d722c5c58e903d1c860c6c1f24b1da3b639941f24b178bf617dc2e4903d089616b242fc0db0a0e17f4411873f066a1b9654385108a8f0b2c17885fb0bee17f417a8e2b086622c42a386b907721b941c9454785e2391417a8e2b11620b1416582c7218e088461082d904ca17ec2fe854706ea0cd45438fee8a8f0b1415e86291572126426d83df0852269c28b90b1152e42b2110c2f10bee17f417a8e45044204a402583cb10be0dd46e489290d720ef42a384d890bf18a4214891a879717dc1ef83cb10bd088617882f51c8a251c27a8e2a81970a1414685b10195086641482190442209a589cb030ed22c12587c01b0bf617dc2fe8caf09b214341fa911e8ecf1d9c58041578b62055a508ca111de9035621084230c5216cc2d780d51b2d2bee67c837906e2193c53d4a8f84a22b2411a485190a22152494ce4518420d9a45cc119236522d60ee8119151d215e2b3892890a32144429902310ad22ce45c88b52046) (ReplayFast.packedGroup 6 0xc0e4835f043e086c327860305de0e3c09491448057000c025800b042e087c301802b005210cc23f8d17209100ae0018025077611f40a782f88017000c327800b127600fc69a852900b617dc77582f1014a009c01540a58c9e017a02dc577004e1ae402d85c907fa029202dc20303921ae4687805a80bb193c039823f15f6159c1b9400b8096086c10b80030016017444687ed0c9e0eac02f802b8c7e343c015856680bb012c10d80030c9e002c36085f3042e017402f863f1a1e3c1448d405f84820dca02ec04b0006087c00585f705e61b0410b87fb08021e6a005c04b0436085c001864f04060724687800b111a0eac35c805b8b9200ae1fe82208017000c02582030392234c10d82171a1e076c48d804b042e087c30187fb00ba0e742bb85ff05de127a001c00b00061c1c0c482c5048224a2001c00b0dba016c00189711d4a24ec02f8c211d96246c1fa839b025200ac1ab91c880b7002c02d8d290dba24ec4ec852880b7002c49d852900ea043445c844300b504fe2de8b0682332c1c2748ad8821b002c49d85290dba13f44f289d88007002c49d860300060b5c02f8c211d96009c2bb810d06aa03840bc410d8006002c02f8577004e24ec08c810c82530e6c0b241198006002c02f8577227a1b741dd840113a632ba086c6211521000e00580031a4e04347228217127600a408c80031c8a085c6938ea30252343c0bc41298016000c2bb86dd1a52099208cc00b0006349c0868e45042e0b546948ea31276180c7638171033e343c0708599027d000e00580750006077408c8ec100cd000e00586dd000616bc48d4003846a000c00586dd05ea1a0449d852902522b0c48d42358006002c36e82f51276099c2944003801624ec2948577004e1b7403a8003043608d469a826706e60de46878a7b03020f4c3458ac10712414a133c5771e46099211ac003046a0bbc10d800b127614a43018629048204a4310838e846b086c005893b0a52009401383bb09fa08d412080e71a1e099a11ac21b001624ec2948577004e01d414e812915860e0c11a429d804a009c1628f2309ad000e005807500060b1c2d882939226091a132c3d31235000e005893b0a52000c03a80c70aee009c8bf83d30016016e36e891a80070bc42fb85fd001624ec2948577004e01d430186290dc22b0c1c4838307fa000c02d823587ca11b41328ab880b7060402d40038c5215dc0138d0f0b4e0ae4001405b8dea0dc2023c8990a3e22a2005c00b0c06011c3408d2705ea0bcc765821f0866016c11a844315dd08d6023800b05ea087c6938ecb05e6016c21982db0bfa10048f340498dd20dca023c00b0ea2194411a80471d5e07941ad80bd054214dc2b54047846a0124177800b0ea2194414e8a1b008e03cc135835b017a4784024820d053a002c328823505de0a4a14ec00b0092085c07a4293808e07bc135c373046e0c4a11ac049001608d4120876484872104291889883df0d0c0f742358092087c005821701ea04b407980ef05de180c60486211d662a342cc85fe83df208432b87bd16d6209207ac98300ba3ada024c00b0ca2180c1788e45184217f42fb85fb05b227dc02d87f300de0124063ce451525012630182f10bf6002c2fe82d9184239144fb85f700b61fcc037801b00920b1406380f5058a194415083e51c86159207ace45184236bc07a41539082045629088a881eb002c61082f10bfa19441ba8e4d0abe1442063c2f10bee17f4722875109f207bc149405b9d5e36bc3b2400b80b60bcc025821b1a4e087c2198ecb042e03d40a980c70686343c53d8e0f022a196438180db0a0e0834121800b05660c5428c88a8822b016c17980c7066a3b2c69380f5150e17f428840c780b6349c07a815305e6012c10d821f08663b2c10b80c70e060904073829d04d6173408a80db0a0e08d418c873f10cd0a762008128818f016c07a82f305b6012c2fe8ecb04820dc40cf80c681eb016c17982db0096086c693821f08663b2c10b8947077603d40a783d9161d045611c82ba81eb17dc27a84db0bf617f410680f51a1e29ec7078659022903d627a84db041a03d408ac03314c2151a07ac111077603d2088c2c5159103d61328ab90c52039c1ba82cb19f237cc71984d880b7016c08a916f0096016c08a8111024e03d42838179053a0d6c3ac83192252012c10d811500b6049c283835b02221d6418c85b502a20d0c06d820d0c060c541b6824301590c661cd8417069e32d41dc879508450c561db86250eaa2bc43ab871f056622cc1288d9d11990a7610d82171a1e087c3ac82678cb2387c0434179848208e40bc837081eb0a740258217043e016c08a826706b60d0c30f812705de180c18c83150bf215ec1dd8385029a14941a78455082e0f2c07a84c50e8e18c4182860e81eb1f5407a90dd15410f2e894876915410d3e12183e4862b012c10b821f00b60bbc18a43198096085c10f805b022a0444177860300c6038214ec04b042e087c02d81150222187c177829d06310c5630180e0853b180c26184c700c6416472f426780b6187c02582ef04720c5209fc577153607fc2ea411580b6045409f8a1b01de03cc14e80f0818f031c288411580b60f2c02e834f00b60d5408a804b043e086c10b84f5159a08dc13343cb8796045402d829d0096087c10b84570bea1e3c24c434f822a))) (q (q (ReplayFast.packedGroup 6 0x20c2150c32311210a160018069214900261638247202a0a1400480e7066e419a14ad08713dd04ce48d806985660a54353806903d6391408fc0750a0a24640c68c1b026606241ad82a1087101a60f586512026180421885010a1601d40c5843d1232047c27b850900d238740c442b3852a391432882b31d060d5431f83230c76195e2ea89448c7f194434087e285670a547bc82b2802b005405e459b83da1e0a159c2b30646166c42185231135166e159832310720acc191865709ce083c31f859b0a46223c86788968b3720fc867883489cf20ac2918846895340d42548fce85670a5472282b313be148c48042b3852a391432e82951c8a195c4ea867b0b36139c27f82b28cf70a5472287e3064618ea32bc2951c8a042441082951c8a04243f188250ca2195c32c87bd0ca7083c3d5463b9002194a159cf670c421d5c0b9cedd0ae21c7c750401586ba187440285cb04660acc00a410989fe194430f810507863afc1ce812b004603b40b981090a760c32310c9d70a4623e214ac6510c4218ec0f5850100ea0a54800464186860af459c463b800619ec31d831f0c811a062ea84ff0b8d19ee001863b0cbb216c291882c8cb329c428f908c8a7b136c29e84e08b8f171c4a2464190e2148c417463f8fd220ea31dc321064623ac29189ac89c31e4418f84e08c63197443946218006203a30cc4f30f0d0ebe18183ae88ef18046e2402188ee0082207c20f081d12c611c84b0875f0a7c1d745c788ea171a307d065207916ae2d589da8c13092c4e2403589b6000c36280348bff1dcc05e45d58c02411a061c0c31faa11342c245ab8a3e27aa0cec19d0f5d13ee32884fb20dd169e6b982868b4714dc1ff8e9a8b37274429188f28b3307741bc457b89fe0eea2a3c4751d9a393407845438fae2a8481d87ba89b311d426c453385ba0d54864852f0be63dba297c2dd06aa3be468682d68a53145463f851089ef14048c744eb86aa35ca0bdc17b048d137e2a18f42856717cc2fd835d05661b8a0bdc17b06e1136650c80f089af3d9c7b887a889a7077462244d193de27ac4f0913313c505461b8831303d6067c6048150825b0f6409644c78c9e3a32260c98d0a32266a256c3431c2900d626d80350a7a07ac3c84499a1aa281224acfed137d11fe2de892288fb159c1b8406587f20584032829908a6468202fc3f902c20a6402f84470ba1035627480d488f32454297434b8c160d2a236c41708510e0e1c18996888b111c222864a88af143466444398d4a395a219c42307e202f216dc3f505b50fbe2e585c901790cc6169833087ab146c28c897e87a713bc44243cb89da22221c7c38f10250eee150856c87370fe475c85130bf218ec0b0438f89de138c44343898712293430a8a5e8713185c30c8af8870b41345634383870613bc271884a87072134273899486cb257428e8b10869f25443518952866b097c212433391ce14744cf43198d520fd428a850f035a3fac2124315889a191217cc04b00510bd61ca8eb685e717d476742f19d9a0f6476b42ef874a3b3216dc39b1db505ce014817301da134a16cc56f1d4104860908d2685af1eb419d404b8d52012a052c063014a00a216ac5f518090aee5b58c131dd90ace30e83651b410a76305860915ed0a0e2b7801a84ef1bdc69b904484cf15c42c5426588a60a6211fc7f909ed08f62ed823588aa10e2113c7cb09be13a453c422189ea12f2058c4ff0d89020629c808104ea02c4519421f909a147441541db8492063c0ed421ba13217048d7876c842f210428e88c2832b3dfc0b2c3f90531056e13b85dc829f14942db86f282730eec09c413f9136147c455413b91aa23642dd88da825b0f5c2b640e581ca02f2094c19b0902100428a410d80b6146433d8b09027e27a207acae3151229da02dc05b15b62b82079c2fb1dd9031e2fe8a8a816715dc052c15b07a5017e05980b50ba901762c18ce721e9016e574902f15c9012e2008392807f0e241dc8298803716bc71c8a9f0b49002e28c88328007000c327813b0006002c3a88027003600f603a85331285009e757835f0ace0a840ca401b8006002c00d8027043e0f5421982f301e603bc63e402b974e058c62e40278036000c360800b0ea2193c30182f505e217dc2fd82d903921ae401e828f06be249c29f80370ad5006e001800b004e009400d80f5025a0ccc179400b8006193c01580750016077411388b4801700ac001803f127614a43278d3500ea002c025821b012e01741cd805f0bee0bcc05280bb00b5029632785670091017e0e486b906be249c1f7842280bb01d4001864f1a6a24ec294804b043611e2025c0030c9e180c17880c70bfa17dc2fd82c70d720ee411e91448057000c0258217043e00ac2fb82f300ba00a407785f50c9e09041b986410a21017601580030c36193c02580a50e06141c02f805d06be0c62052c0030c9e012c10d800b042e0a0c3a786030c9e18b422185b480b70fbc094402b8096002c10b821f0c0600ac01487fb104e10cc1798d170fe500ae015800303920d7c327804b0436002c10b82830e9e016c38183ab0a0e1ae41dc8927069e0e6c02ec0030c9e012c10d800b08f1016e015800303920d7c327804b0436002c10b82830e9e017402d8507014a0e6c20b83e507120ee41208423070e0de2052c91b00b7012c005839d1d9a) (ReplayFast.packedGroup 6 0xa140328a590a3a244225ec2850fed0886142803d10ee088427784bd120508860328495050a00f43fb860103b200f43fb887700ca12542ca8d990442459c28e88df041e23aa110c2210a010a16032803d050a24dc35f84948a03182c4d8832310e90a4e49b853d09290a16032803d0a120a1428b8307092a175c26d8292860f1404183904b231d0a4e01e847523c2019424a8539076a167430280a90525145e2858823064623ac29089ae8a1724dc01e4509807a02047698949092912f62718e2910e911a652084e914a5105632885af19de3a0c3a885ed066f29ec33c83ad1e09019601e83370cba0cdc001803d0c5e019421c8415063e034423a8049064e11a43f588fc882b00f4032833708ea01243178439064e19740018607097a10548b38469121a2e2a024c6510ea24784245804888d33d9c3ae865f0eae1ccc30391670b762a5c39e81be866f000c19b850b007a000c30386510a120c7c06885170b0e273c23485bb0e6607ac682873b09c1161e49b87fe8a2f0b343c64509807a142c001850909b615b428b4509800600f428489b30b661c4c83b87fe8a1700f431780650006034c19bc63f0fed034e2d78cef033a17b402f4065807a000c19b8065063e0c8428580d3007a0cdc032831f0642142c3178173007a0cdc032831f0642142c00184dc8a17000c32887130652115e42e85211059019619b803d00ca115c3fb865d082b00f42d98f670eba12f420a894a88af00f419b80650c5e05cc3fb4065800618bc328871300ca0ca474187ff0b0e0d0c81189b2866f000c01e850b066e0c7c22b80d381a218fc23a80ab22b20f9c32e80d288af00f41fc84570c7f0c7c26e4337800600f431f87f7066e197626d8ede866f3d9c3ab833711bd18fe01e83f908ae1fda285c003007a1944285831f0cba0d0431f40d39ece1d5c3aa87330e02034a31fc67b09b615b431f467b81a218bc7b387570c121b5452487fc8cbb000c285831f007a0fe422b8ed30c120d140a7863f926e1e42304c8ed0a42270a285c003007a142c2c38f670eae1d743aa865f15e2142419b897712f21ee43da8a1c866f1ccc38f83371376034439089aa8a133d9c3ab8607136625cc8b38509041e26ba2c3c4db0ada3b7c28b456d8a6a3b0a285c03d07f2115c01e8ed30006145c28589728a2f24dc270450b800600f47b3814f0eae0d0c3598509135e2414191820f03d2208c0d38f551671142638f852111d613de7d7849103d1137e80c8932897b289448544afa1d603420a7cd39029e1da222bd18f0396136c82d44399dbe13fc0b9438d84c6161a1a0c46507423a4427f8eb70d8615b42848d3b08450b661c68e7e856718244b442a191da092c46e429388ea3b3409a8c7c8507138c71489f8833b16cc67785f10bda0672032c5b319de17b403241cb88ea0fe40e591e7072a008c141857c850b1f7c533427380ea0b1c149419d84ba3a2c34b86b1091505ce1fc85af1c520e843e28e9a81a71cc44e4403d800605cc18f881102e6034c034820d079a0c7c0f58a31146a3bbc38e8af102ea00f451c41759e4e0d043d34173a14a034c4d6832110b60ea43f140d38a46034a079ceef0e3a1c8c578875d1ece23d42d580f31e4d04464db83210e262192069c0d3063e0c8c407882f07522042069c8eb064220b4069851f11e1041648c8ff881a70ea4852409d846234ba038c10505b23dba034c06900e242ba04cc323112501c6034800301a601c404e82c70c9e467404c817302220a120b9c4db0c9e0d647f18377103e1b8c2fb861b1a06067406d411189b6434c25e84e309de473a06cc31f10dd027603884db01a601a406c84e3013a18741018172813b0a1404e80d300e2036427184e909b601a408881738a3a12f448e41118c9e08041018d35058a17dc30d80bd1a06115c18f85451d3628ea06cc06901a610e406e8069217601a4159409d800601a404e81732149027603482a100d2034c03884af0c3a080c1ae81111e86000c880886112d201ac209860108e60b2c3c18e1102ea027406c8272895f000c21e843908ff146c1e6443da1a644221e6c31f12dd01c603880d3233a01a4498828481330b1c03a828f00320262038c0d300d201c4142891b0a3614742188757063e1894408860b09be2472038c28500d201c454c8f710eae10c448d4071850a01a440585231ee223943ab820f00e10ace291907485430a842918323106d05ce28d82b28267218c27789fa81a701a485780d300d242b204cc2c7048e12bc66d8099050e18a469a40d381a604cc3038069087a11fa099c28500d20f34163860701a6136c09984f700ea091c1128695153a2a642b885bd0b1605cc39544f78d2a0a821e6c06901a60f3421e860708ff145c684851d08fd0f3614280d309b604cc18f8069087a2a744c082a1145a083c1e68a95219e2a621e6c1711d520f340a58479889e34c405e41f18b7a07c221ec0690d2910e600190a481a701a48568285026601a47b387570eba1d5436a865f15e21a5428b843104de0b1c21c851d0f421e7423a8a1d124a3f8c2d8869308f20a1c12482571d0e38540c783430a2214541b880d301d110e6163826f00d2145c7b3875515e21d7432f87ef0fe228744d385b105420a1c12d877e88631c7c218851d066e2382218c71f13020cde0f48a511f5d0ace150851d0646)) (q (ReplayFast.packedGroup 6 0xd402e813709b61d9415e8eaf06860a8405287ff092a0d447b340a5926e017601a805d03ba078405280b7071a02e419a41b19ece1d7432f87290eae1c7c30385711dde3f0486c903b0b7a162c2c48a5d1af60fb2088c1e1016e16bc688833706e502de2d7864f1a223a6428486b8814b00d402e81dd0ffe133425780a5092a02a67b382cd0b761d5c3ae86290cbe08f2052c03500ba07742578209099a078432780a506e60d7c2b38f7f228e06ac40380a909d1029601b86f50bea161a02ec05d026202dc1ca80a5092a1ffc2668f670eae1c7c2be810d8ade031e7b3875d0cbe053c0b083430b6e0ec2052c03500ba04c41e080a5018e018c05c40c7832e042c0d840a5806a017405b83bf078201d4233810b00c60294029826105520f64800405d816e0e54063805d092a12bc266845080bb031c05b839500ba0dc408c845d09c24794068831f10d1017601a8209018e02dc0888daf08ce00d41048a7b07ae0e54141805d084a04341f38ed901a20c7c234405d872a0d9c15a8075048e083402e4283883606b48c141118c521072063c64f06f2031c67585870de9031e01a864f06f20af41ba8343041202dc1ca841f083206cc401818f09c21bd42a2850f100e17d431291e5207a1d5c3ae80d10b6e1b5432f831f0f9a177451340b7822204c405b84950c0e1334312875d0cbe1ffc0638371057a178422a8d0a818f02dc0888131092a0d0c266814e816f00d4088813107820a0c05b81b1032e018c1e582b320e102de1418035078204442d781310216018c1e582b3060e02dc1fb8427035a0cec01f80c6860f00d41ab80bd011611b2159c5af07e6111c2104283806a119c01a83c1022204c4085806305060dc41ba85af23020efc18382b2850700d41e08111026200d40858063050504c62d7864f06ea34446758516822300d41048131022206dc03f849d092a1ffc25785bb097a0f967b383e5204512f61cb8221074e092c8a9449d806a0444233cec113e104460988111092a1ffc26686071ece1d5457884af1dc616ec1f2c34308cd04667bf86f48223040424e8131006a08241f2837106860d9c15a84ed0c4601d4123820d021a046438e8af10c6a044418f84bc82333bbc7a3811889db01d41238a6121ea08343ab916701a207a426043e589fa01d416286f5082e0f92270c8fb063e24ba24ec035041201d41da813108ba400426d86250eae1d5438f8af1083a18a4270837106860d9c15a8247041a459c777849d160e367459344e1858a0f4a20ecd5b06e904c601a864f06ea0d7c20b81311d3210846968567089a112c3224131806a193c1ba8379083a04c4048811709da1bd220ec0350c9e0de415e81b703621074280880309c2166419190d30a3218c2098c64f06f2167409886f501de451a2cec0350412193c1bc83750dea0d7c8a383f10a0213a22ccc0d1100e18943ae865f0fb217742dc87da832b16bc0ca449f888a0fc421181af093d0c560748314876b01cc1da4595883e43122c6c4750b0f15148d2453d8236426c20f8ecc83af16cc3278d1119ca02540d9851703ae0dda28bc1610c863ab2171c64f06b20b8c878876b0c8d00f67ad803d0601143616385988a1703bc6604501835a200c4f844ed86b20d7c0db81b301de3304274c54507e2108c28785f5124d075e74c86490c8e0ab418d81d689cb07841638f5b04ae02f41f9845f001d030e0618682899b240c18f83a689330f641ef8fb6891339f47ad44678eae1c7c7b583950eba197c3998d050bb617741f38455057a1084314837687cb0ef41f243d3817a105c88b43cb8b9e3c1413180288783045c8a643bf87f216bc0458e9c876b022c1658466874f28f427684ef13c502e61fc81611aa6066c05c438d8bf216bc1fc8ead1d7206ac8be8deb084a0f047f543358b5e0fe40b0805300361aec2c6801905323a542898f891ec105962d78164860f3bd40b042b38b5e0fe40b08ead0552014c2898d3d077e01547b0901708410a8601a827584ea0a4e29c81e50ca238fc1da846110ad09d632885af19d609d2142c1e5012a06cc2d986610a1a3d6c38a82b106690a0e1b382b105723c12067c4cd019d08861e983cb14e507161f78fd4816f0e342724065816e066c0948f45024a0f441d3405988ea17fa01ec1fb038900d60018065007a088418f8059006a0a14141850104050a0e24a83a905050a1608882030526186c497403580b2088418f8065007a0a1415080350aaa38a48804035863e00d2150c03d05420a0e1418498850b0164110831f00ca00f414984dc822312544f784e9126e126202cc221063e01940888059092a240414283a90a3a1262150c50b09290446110831f0c1a00f40888601060e076424486250eae1c7c3998475039603448f283951d9a45641f38e7f0542147415944898222203401e43078222088418f8065007a1254480851d060e1262088c221063e1374110831f0a2e0344306803d0a7a18948f2875d072a197c24485b304ee0442244c221063e145c24480d08a7b161c01e44898ae6183431291e50eae1e34304873303f212244b2817f13cd145e110831f09ba0a14040803c850b088418f80650dd50886110828500b3080410190f901be17dc33a83bf0a8a0162284c5af07de474a280c4db1e7512f652c884509c638a45274221897a00f42aa8220850b) (ReplayFast.packedGroup 6 0x261a03fc1b303ba00e41a9800103de0f0403f81ff140208f406880b3018e10bc07f806283ff3d9c3aa8af103e3146426889e683df22541078f850f7501fe7b3875515e21d5c359871f0c0e077410781e91f5e459c2bf8101092215bc0db807f04f609f412482bd00a6207455d8ee1158d06ce1a981dd007206cc26487c8836700041a9803902fa07bc10781b283df268428c8992836700e40d98f85161906ce28c8f8515bd03861e18f490256008c11180e0835f1c7c0f490b51f5d06068b3824b04220df20bed15b1409027616f809c824338a468f81210c3e1d84034414d8b5e0fe4685845f053217e47f58eac82831c7c7e087da817302e40f1413f9b3a149c1a191230695043e31287570e3e47947d780d081ef092c20791ac81cb180467740e19c5201a205fc371030205f405f8141062d033e18c853080d702f42c28c5a80131894814860b23a100060018001001201ac30f82c7233a1d9403780cf06023d6c10a821d0472017486d8d7321ae0034515853107ae0fd489f40cf8006033c26b87570eaa2bc444a871f01c9033e00180cf074e0c8c28d910c80df01d427e84d280d70024000800301c20b1c8ce8765076e036c26b87570e3e01ac180820d00ba459c068832304a101ae00180db09ae1d5457887570e3e03dc14a85ab00d6146c03789d681ef036c072c323027e1e2419187bb1f8201bc890841111210386004800100ea0b1c8ce87650a1a20740ee862901c212641808f5b076a3bdc1e08919042a0eb418c81fe81c30d0c2a1807509b62af43e4818b049e0c3c07b8247041a0aec3dd404d8e561db425440098002000c02680e500120074005c4dd064629140058836803b0b1c2d987510ca213e400e409393d6279c0d889ee803b119474183790aca0d6c29d80e0801313240048239003900260b8919502960b1c03a861f0012091c049838704621f3a072c0e5009a000408787510ca23a0c67291e106b602f20a4d1e10179043e8ce83b7058e16cc06d86250eae1d7438f865f124223bc7e08eef072a083413b89ff050e434412b83d281cb46740268937058e01d41db800101ca18943ab871f0b6623bc7e08eef072a08344ff824704660f4a072d19d009a24dc1638075076e16cc202800100061f1c55e892f0f9223bc290851d0ae216f40f88ab508aa433c2e9820d04260ba480a89ff050e091c04983c9044a08cc1188029085617a41e981491f1e129c25283c516c503860748387084901be89981b0809b0004026404f89f202f4335853b077a053426785fd01c101368ce8069041a246c32881ef1d05007630f8003232a1df47fc4001821e01340d98353058e01bc1e783d907c60f7c27a801d048e08c4163828b0002044c014804f01ca0de41b8862906aa169a072c1af0352419c258404f858e16c4031869323260a1c1c981af07fa0eb41b8401d847208548ce82c703920a2c000817906b60d5400e804f072603c41fd8547035a0392037c10f058e01bc30f90e508e634541ee83c5073a044c26a85310012091c0d7824e80df043c1638353009a01bc139823104f20b54123406f821e013410a8272809b023c10e806f074a0494026427980460b7c118917484e71ec413c410f8366000c8ce810f0b6638a41d08edf08ea0f7c214809304e64102087d19d0366000c0348215043a08e408782e104e6187c8c8427388ea0bc407780f08367000c27f81370e26175432885c709fe000c71483a11a3a029c07187e1097504a604a8ef70a1606ca045c5af084a169471c808b0d7502ce09480b284cb07ec11141d584ca16920e4c215043a1d7c298411b823602e675d85f9017104c630085af08ea09fc1fc8e9f1d723ab40cc806302c218f4370411b8b5e046c6758eba8237066c1cd411180060082079c9070709021e84e808681ab19441f440b781aa446a02ec0950b5e0b1c80a8f5b04ae00ec1d08edb03aa0fdc510403b812a16bc80a84e51e1100de2d7864f1d3204c410180370221008601a803b0fba02dc150803b016e0b1c01a80951eb60c040fd820d043a03cc24a805d0236136c01084588237181c31291670eae12bc38f8583072a37aa02ec0b7006a00ec07984950c0e0b1c180820d099a01748b384e5095d03ce16383011eb607ec32782011d060de42728d72816f00d40ee80b70236347c0e48d20816f0acc141803b006a0774163850d06e218a41a180b7052a0ad4139820d01e61eca15ac5ab2076275c28f851b13c502de14180b6856700d401d864f0a190a0e01d803500b3077402c805d812a06cc1638489070101660ee864f19ca0de42c38584807700d4159813709fe017401d82b3050600d4757876505561d4419183cd0a3e016431842a1854210f2159c03b087a0174150c47f0a36216c19089ac8507295419086310a3e216a01dc0350eee00ea117c5f50ee500ee01a805d0076017444a80b7863e219a02ec03500ba02dc3288eaf026e0ea423b834309b61ffc257902304ea12520e4cefd0f3d02de05b81c9087201720e4c0b7039212543ff805d006a082425785730152136c71480a7071e0e0c8808101045d08d62dd8ee3052e08d43b6423d8b760f920e4c05d21c200d205bc05d006a193c11e80b706e6072437a85f50742127a05bc0350c9e01741d580b6847b00d4327805d07560dd405bc58d0acd029629e84c680bb)))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c39987e30dd6182402f809301a1027646e852112c9024e390878c80bf3de40a785af0686017c8c485f919723ae203fcf79136a01c422b8f670eae1c7c10781e91dde041a038c82b0a422122036cf670eae181c10781e922ce20f2022c00b003719443b283ab058a1dea004c0130016000400484db026e19441a080e109b601a42508223004609e409582f2802b04dc23a8ed70f2601b2004c013001600043f280e10012180432882dd19de0d5429982d701ce371411b80688013004c0058601002a000400483230fca038400d8601002a038481487570e661c7c022820d1e8e3bbc06884390c410116300801500d210e406880ab0f360f9c80c89c71cfd006e004832320521d5c3998013000227e431c89010c16148c4ef810508722734068810f0ae6092c1ca85971d9a0f9c3cd4009801618043288013000200247b387570e3e006c16e8cef06aa419c29980711d5e32e42d7826b00d1006e0048013001600047b387570e3e194400d87e509ce072c4a2401b8fca3d9c3ab87330e3e11d40d78859105a148c42d81cb01a215cc055824b1e2e1e6a004c0130016180400480158ca23dec1ae878b0b360052004c00b0026000431c886d0fca0384004875708ea06ba005c00301ba006c0098001008a0e9c1cb80b70646002c107807f113e12342478faf0e4e1b34148916f044101fe28c85570a9a132c86e88a2808b011400d817d112a01fc04984a30fb606c450040939ece1d5c0a083951402053405480d080ff011400d817d1ece1d54578851903e2128c04940458036004c1918001008a212428c884c808b0c8c1078045113e23147b387570e3e13da022c51911563d9c3ab871f1dde228a00dc0dd08ea011426d87931dae004c000801b00db0ecc01182231dbe01a200dc0450026000432e807f22de011426d8ed702023b741ca80130002006c0369101024203447b5871d0e32027427789c50e42280204ec8610a36216a036c323041e3ebc39386cd0522222428d8882808b004c000804500da04140638f670eae1c7c0e5813f043e0c8c04e413f9ece1d5c23a81af01a202ac8ac83e709bd031e000806d0026011431c8e29018d041621c8532818f00243ab8475035e031a036c0451c520114009800100da3d9c3aa8af1020a04fc191896712d225b4899896a827f3d9c3aa8af1109a212c4299133109d04167b387570e66181c8b7840508ea12140d78173021e03448b380a904222724125837c80db45bc009800100121d5c31c8733080a11d424281af139a27e43058173021e06040684045802600040228069041a1d8485186050446008c09586fd1d99011600d8f670eaa2bc43ab87330daa1c7c303800122de11d4009807f035e01b408280450242043c0688a63049639fc20689d68243044c092861f22de11d4300852b0aa2018c37a84011b7e1b840d48e0c808b187c3b08ebf01563b340688395008a14ac2be818f0dea179c196834306e2078405e83db0466091a03fc07f064625a428d896280ff213428d884680db006c7b3875515e21d5c38f8475000206bc036820d214615fc77782230bca27f44fa8231027d01b6000916f1ece1d5c36a847501e2063c0098cb9035e041408e82f1035201b403f411d849233a43f3832e820b271428d89c080ff034403f837101e708ec189407f8686284a036c12508ea03c40cc806300da08c413980870052125c037c5490772012a036c31306861da4292918b010d006e00987970646231428d889a8027000c036807f075207ac328801309b615a476a85370dea2ce41ad825f0f86006603481050fa1004e03f8f79000201b41d480f3002624dc3f140138752004c49b865880273d9c3ab86d50e3e19440f590130c0e0ea410781e91f5e459c2bf8eef072a12442b787bd002612fc49a81a5034e1f34320806e80270fe46858deb0036006400940f380fe01b41d489371049027646e851d12d101fe036800100fe027426d80bf01e5042e2a080bc81e703cc369892f041e1f1c28e8521156a2af486788ee81e703cc06e87c881e7136c05fc14b02e211ec387847923e1027603f806d017e3d9c3ab871f0c0e00040798229013a1374085820f02420474290898682431464115410b9236459c2bf90d10ade0fe400d40f3800223bc7b387570e3e3bbc2b8860709ba248407982e9041e06c43a68471130d03ce48d8f670eaa2bc43ab871f0c0e146428e892d11c6112410785b722ce15fc0e790d0817f01fc03680dd047d01fe000806d00fe136c09080bf0aaa1dfc03481fb1df2136203fc07f00da03cc085410da1460992085c555214903ce0008f670eae18bc34a8555086101fe000806d024202fc03f80c7940a147448040bf8c3a080c1ae878b0ec201a437a8443017e05ec118839e80ff01fc474851d134101fe23a81af0eae189430589410a3a2bd2036c77700d901be107827d028e1ad42f1900c80db06cc1a981dd000201bc26d807f029602740b884d3030e34c4036810b056e00a203fc4db03ba1b4c4978075031a040455e820f03d21db40ba820f22de089c148830b0d9615bc2b9872301e63ebc2468ac50c0e146c2718d090aba2a12037c06f03663d9c3aa860703ba0d4c000916f00fe031c0f78969133a261c4ca897d047a11c4260810d034507be7b3875515e214644c2898f2266262a063c3d5127a) (ReplayFast.packedGroup 6 0x16c56b83530a3a255a02dc51d017e138c2938cdf00b60d4c1a740c79416283c4f99007140d02e600080b9215615544cc40b980020a7428e85190a3602fc05c8acf06a6253a05fc93f06a62ada05cc00109c6149c312876919be1d541a185bd0e1a0e2c4a98ad315460d3401f40af8012000404888bf0c0e18943aa8af1015e282c4f99133140d02be0008323119222bc89988c6801300040048b02815b146c552400981ba0004004851b0a322a942aa8ad48013000428e851b12aa2a9428c800915a902460488a0e81573d9c78a85bd207617741a182bd1039026604c8aa4812323341918b22811f063c0e6408b95c61464588407f8aaa42c2037c06f16e6058c617406f82be05bc5ac405f8aee065c0318531011e0512025c52111fd00e607a8aeb15ce06fc571402ba0be3bba006c3250d9e357a004ce291da2031c015400785120a340fd84ea8003001c00480010072003402584f900bd012e01c8001001a006c0378651009601b403f835b0ea202f203fc6511d06166c001806d017a1bd411980e706e20c4c7ed81511cba008c00b8511012e088c2b081e7085101b629b83f123410036894803322de037403f82c71eb60c044528215043a13ac3548e8306260034313806d05b612aa03fc03301ba45bc894807f0c3e11ec7bf811901160d6c05e81e10769022e06e837306e2173431381e10d6e1bfc05e408796321464575407f806645bc00180ab0a32280c5888a7d1632267c57982d1078e2b42036ccb901e10026003806d001101c6001810680db00e43f286510c322514025c3551d0614ba004c0dd000e002401c8003000238a41d080c71da20c1401590b301fa012c163806d1df2096412a841680db16cc1b2857308ea14b48ac82d107ce164c39a90bf041a0a1c12488a50fce05b2025c3650a6601b4199402b874238a423a916f017e08c4189835b082e03c42a381ad076a10ca004c60100020024858804b021200ac25184f521ca0e541ce84ab002619f40708525015e3d7c14d8409087500ae000804b216245bc23a800900260f1c2e0802b04de0b1c07080f1019e01c43148177235e086c3b887430a9e3b8c2ee881714fa206c1a38349103101c61bc8e4d05e100ae0008475216203c4004804b002617041e38039018e45bc07085b50b9a3a3406791d901f601c40158edd1dae06a41ee80ac805717041f183d90056151c1b8834316d609c4810407186d603ca025cb110a362aba003c0dd007200040038071009501ce2d780b507e611842e840718ca201bc2d7807107f211940698d0b234210941d1853700e602340354073a12604b2038c5af0ca21d9468882c50dea097c1f9808b1c7d01be00d8654809744a4019800b007e17d423d82790d5100fe08280ff0091002e1d180911bd5001e00380390fca194400184750b4613fc76783b301da0c341ad907a800f000401c80070016180430f8473007e13d403f403f85be08c40fe82070415004e585851b1555001e003800b82e642c2003c00b0872000c0048475018e45bc1e38109000e126c13982df046215e4038831306b603c40c78e4d002601cc05640078212031c23a80070b6203c40cc806300de08c4014839d007e012a037c10900c616c418983d906b62ae412d8029007e02e2003c10908ea03c40cc8063000e08c40148087073a01ba003d16f018e0c4c1ad800680270d0c05e83ff1d3614941b786370b5a1db436a811d0026146c53740078686042423a80f10332018c07080c70012000c1f183df07b20bc42a38f81000e18a41b58ab9021a091a003c3ab06f202f415e83ff1d36001c29281d11555042609282ee81c32c5428d8ab0801703848eb88a90ca2147c44c85af1a2233ac005410789e604dc0844105832a03fe75c819900c5038600188d910d6234446d80e10ca21754329885481c3230c28d81731131033e2b890370fa62022063ccb9008902fe76684751d3e044c01483f506323a6c28a85951fd6108a05ccecd024a044c03182f8815308b47e0407f8f2609ca026d1dd140500e601c86a700fe00e40f580030eee047a01cc07f009a00e40008032809b01fc05b800100060134894803301520b8407f40b789fa02fa026c0010156000489480330a3202e45018b15133e2c2c53e804d041e15c4248830a81572bac56e8ae7157e27b456589910ae244cc1078d830afd02a62d982c7006607741e08095060206dc10a80ce813b360c7e0404d800200cc28c8a03161615c47e0871d0e4a1c7c578870b013a2bcc23886151aa2068c1758a7d09260d840268b18813b2c2c0fa8eab03ee2c6203fc3a900fd024e5bc8bf9191a325c25a8c9c80ff15541a98001216101c610a85c480db15cc107847522b214b41f382d1049642fc81540499d5a058402991430d75011623a80f0802729f43e68a02801716bc75683f903a9002658c851b15650006001804509b60024005801300be1e441918009008a004c00580010091017e09b86510c3e14d4604847b0cce3a046348e5d1c6608cc86d404981ba136c09b863b136a01c422b820f0ada291c290889d114e433c3e04045808a0024005801300023de402f847b00da0c8c37587e3013a3d9c76980490eae03443048733012501b631d89b500e2115c769806c80bf002c7bc80450012004c000807f06461f8c02f80d30a5d017e04e8f792052)) (q (ReplayFast.packedGroup 6 0x2d8c5da84c30019008622780cd00ea0d4c000815900061a743888061001a130c2518281176a156c2788021141228fa030c699089e114c5dc81a121da2d8c0dd80b91cf22dc40cd82a314f62ea2016c005018600b403a8bb100a3113c37a402d80a20014061815903420b2c162807509fa104c5dd8bbd1dea156c5df809f005a1a72028c00100ea003400280c302b2068403a8bbb16ca03340dd81d30d3a00b400e8bbe805b482c11d8b9a800b030c002806105960b1400084b90019007622986f4801b388c033400580c2030c0ee81a1058e0b2c0c18117000a028c06280c1019202fc6528bff035a026c37a8c89080a113c2298ca319520dfc00686ef0d1e1bec0c883eb064e163c2c89185192900366e3823b192100160ee80610316060c061815903420b2c6e186650cde00140068051035a1bd41b7801d089e00b46528bfd0e920f6464f402d80ee00b4787808502d60f64650407797f6349411d8bf680a33cfc006800502b2370c331868d03ba030c0d082cb0dea0dbc215844f00a2321c61c81c1016d0146163806103ba060c08b82cb013610141b5834302b2370c33687090cc61b9c346867f0dda36240d082c5057a0144049837f1b0a1de403b83eb096e12cc3428c8b0aea02746af8e17032209340fc82a48127321470b823b191d01de202837f1b0a0fac2c785b90b22116c64a82e50131014661d8c37187e116c1bf8d850b720faa006c1591b8619a434f81a103a610fc04f81b9001a1564615400d82b2370c334869f034210fc00286650cde0774030818b0306030c16581ad0dea0dbc227800d18f62fb43a483d918d900360068bf517d6349411d8be4801b00b404283d917d100160ac8dc30cd21a7c332866f00c207740c180c303420b2c16280bd089e114c00281c3035a003421f81bd17ce318c7878c64801b00340e38c3918763c3c5f1400d80c208ec0494005858a0b2c0ee80bd08a6113c21581591b8619a434f86650cde198c37386ed00c2060c02880c30342074c00281ad003a003464c8c9719362fe473c837f1b0a102c2e183ea803b329c600802d1e1a32a2006c051054601dc73c8bfc800b05640d082c50596077405e8453089e01840c584db01861494002823b0039001606380a1018a02ac06480bf06060ebc6448ca30dbe001400688151c35031e6e186630cd2362433f869f03a6031c14f8fd71872027461b40c79866385c64140c388961bd200ec01d018a0324648401d80a2370c3348d890d3e074c6468c911902007464940bf818a032461d40b98d361a3c05bc0eb032502be02a84530ad502b62de861315e21c5c79382fb04cd02ae06480c51935027602b807d086a35fa04cc20904d101b60008110808b0d640614031808a29ac04180310526295a018c04514d6000c4de808303c628a41688a6512f6092c2b9864f012214645218475006201b485f82bd0dae12b41bb4045810629a44bd81e3008a28a2041c099121e020c13a8099121e020c1fc85af19de407c2f685370531020e0418a570a320e8452140838132243c52d83f91db625ec0488ebd023628a400189bd05a2020c0f9813114be0e245268a4308e23602041cebd14ae05cc0554079813a40d2022ca65008a28dc52d872101221cd428d871b0106295a022c04514ae01e4055c519148501e60228a5714ca38a452d8a4d0e42351c4ad4045808a290c03c8099121d011653285bb04de147c2908a37121e011480f40998a421474521880d14ad024610780031379020e7fb8f1b14860e545d240458b1e25ec29c8a6b008a1db404181e31451020e399824b22aa296a03fc5291d6d011629285350e0a18ca018c0311a763b42018ced10062131c03c81a91c520112018c079006216bc2d98a5b145229944bd8573000626f4107807b036a0404185407b841e0b442b9818f08ea46b485f86d680db11d4036407988ca13fc041407188ca245a036c60105a2371452d8a65041e15cc60690bf0d6901ae42a824b111501a600090e680bb01741b18f8c80bb10b4203874a809f01ec7ab40438abe067c288401d80f23fca00ad1c110a90006001800080130814148400786d21e940214001802a00243ee80070012005432882c70ea20dcc1ad8001003a01a410a821d009d007600a801d000d00060038009002a1c4c0388001016e255200cc0ad1605001e00380150e2602aa003c007002a000432882c71d061d443b2835500d6006441086510cad00663288e8306aa0b1c3b2806c800f006400a800101ba001c03f800100b901fe4fd88bb06462c0a02ec0ad0132031a003c2c70b66025402e8301000e08e40bc8313197206d200cc019000242ba00cc0010ea600542d980dd00020e84048904f0dca1a4445f876309ae1d54578817300321d6c57e4019a26602bc57f40158012005403f83a903d61ddc49b850500ea006200ac0090036000403f878100fe002427f8014816f148456a407f8012000403f801b12a901fe290852315aa2034552405b80fe00ca004c05b001200044fd8323117602dc055c05b000200244fd832311762c0406e800115fa2c1405c80ab06a61e1205cc0b9215d016e06e805a817315543a940af8c4a1d7432f827680b70024000805b016e024400080af141604cc50385bd2242153c66f40af864614644508e290133146c04c405b8012000405780b90a32) (ReplayFast.packedGroup 6 0xc7452d401d803a27b2020c001217a277201fc03f063a0c8400188fe807f00044878323000623aa01ec6c70bea17fa01ccdc503c500ce02080ef035a04aa014c53907320ae47fd4021830a0c042d98edb1f6e464c15386ae803f03540f280950b6624dc038812901c5003e1fc85af068a00842db86f30b5214941248d231b4e4172005c24b0015002600480010222016c4c440098012000c0264009801245b2005c5bb065605b436d85e30eea3b8a004c033001209bc0079129006a002c00f864f005218b200fc0510012022c125808700721ce436d905d003d00e6043808b00a20024137872100c200e2014c033001209bc894803500a2002c04586270025007e0008122801700cc004826f001e44a4059803f077e002c031802900a60984154801f0bde17ac1608048803f00cc894800904de00fc01a800b00c605842db80510c5a193c04380210002020a009c2d1041e3d1c12581670e3a0af435e911106e5003e004820f04de00cc89480350b5e01440458f470496059c38e82bd0d7a12b407340098002015c02785b3006600241fc811b001e007c0098447007a17b414c403d87f2003c08d801f0026111c04a8deb007e05942fd85f30af2167c3558184802702546f5803f07f216cc0b086870b5217e42fd85ed0be6095c00986ab0195007e0eb81d903c217b41f781608013015c02780330012076432785ef0be217ac2c382e30b0a00f2004c00913320444043400980be04440458009003e0142030c5191629002602780570066066c39b86f10012077406d8f7f0b0a428405e401f8066015c027801f0222048c30985b3068a365411a818f0e6e00240ee84c4803f15cc36b86d90e361cbc49c8f468013048c0198057009e025439b86f1036a07740808d5900c2019c05d82c31bde3d6c129830107ea092412a820d003e0144026800920b9019e074837b001d017e02f898880c300cc0f08057009e16cc28885131dca17bc1f885071c760db405e873f055e3d6a02fd16d00b7000c4a6404f809e0004088897480af44a40008867000622b2028ca770a3229f2027c9910a32267a01fc19909063ae201ac11b041100ce0008753006a00ca010c613068a18d43b686d520ba076c6ca4013801e0c6c28740118022256403a8013000628540008a5f063a06244684011802600445408021007e0954161833d009e06ac59e404f8026008401f82c306e100fe0098eaf007e004c0088a810042193c32d80b5038a1fb4371403f80260044540802122f2066c2fe86f101e2042c753401396360044540835906ae008401f85b104ba2ae42fd85ed067e017c009403f9652004454083591656000452f861306ae0d0c0018a15059e008459283090ae63b8c810876d04921c7c399874d1a0a11bc1f382c7007e2aac6fd8417041a16041ca8df4807f0f9c0088a810a46403c4ac402d9dc61dc432f90212356056c14b4013809e2562008c02100ae014456e85d5161600b4010805115ba015c2d88e8d0c9e11d42ea801307f2004401f405180c2008402b85b100b60144595864f1d320afc09e405180b60b9c02b800114be184c1a280670db601446ca81012362063c6d140678eea18d431b851f0b6e14943798aaa80a3015c0008a5f05a60144010405b8a422562028c6cd0db60bb4028905c80af2c6c592806715ba000c50a857300ae0f9c03b8b2b0c9e000452f8021063a2344286871300b501de5948b250002297c16980210c260d14771876d0a42146428f874d12b22c2c555846f050a143a02bc06715ba2c6c1c88b250002194403e807708e22be4728853509f2302427d856522fa15b402b407d8ca22c9436b87351a0a16dc18280030a722854307808f0c9501de2b98a5f05a61cb430983890f462caa033c0211636019c3278329064e02c40094067964a15cc0008a5f05a62cac1828613068a18d43b686d50e661d34682846f07ce14540c78d94804300844ac806700eb1474585406780ce000452f8003142a0c7449b88d080cf00840ab40578272415a010c02100c10016162800504be077a010c0570002297c3bb802080af015c00940618006285202bcb0b0a322b740308057024e3b42030c4751d3e04c401f40579616146456e800114be2c941048a81163626941258a15059e11d42b98dd7217e1b5c39a82d906610146124820d058e3772027c51d19de2c2a016c51d12b1008618e88d0803b000418e8a42801b020429c85b30c9a17bc2f585110732192415c814904be02348088a4b01be0a22002c005058a0c6a002c0c303ba0014006807500a22dfc5be837f003a2e14120823b16e61efc5ba401d9dea387c7f0400d803a07740008075004200b4033869d1afa1de4251900100c200140ac800d09b61a746be8d850d421c2434d86fb0da21a64066843500ae01f411d83d900ee06ec37c8085175e2e84608843705fe013c3398324810b1a746be8d850d421c2490585bf18222e5a03bcb6d24162d6a033c061004201d4000800503ba05640d08d450376019c27e800d03061a245b681ad166e01dc905823b16b501de3388e1307b22d82033c0750186077416582c509724002030c02d00420dfc03a80050dea114c5e0824104762e443df8b9c804301d4028800517660b2c0108fe10a8a159a010c0cd00ea0004016800502b2068437a844f0042074c04f81bb0ab6))) (q (q (ReplayFast.packedGroup 6 0x98c19c4017802e004a00fc003000e008200ec53509f500561a9800880270054461804b003a2354465857311b2004c46d801f002a230c001802d1c52008468e88b708de256c000876f22be21fa009c003005a007c30081d910aa193c00a801d11aa232c01183110025008e00a8216803f002400ac015113200c400f88cb03ca005444c8651003a2354001802d08ea3a343b98025031e066c01180f700522152012c01f08ea005400e807e803f011c00ac651003a2354001802d002a007c42a802b119500563288841009e007446a88cb005e000c0168855002a0092017c0030079009601c86cb0e460092015c1e30027004c011401d9196000443f8011000600b41678033005e0054015810102060074121402f805e236c2d884c702a600ce0008003005a00cc01182d1005e236c01d8015006e2264008802b0a3e040445480211dad00ee01788db0c9e16c474688a90006147c01d88988067000c46c802f11b600040198015007e1d141ac8201006e3abc15e88990aa6230a01fc71b1dde0042019c359008a3f5404483ee805f00cc420802f113218bc2908439115100f6080801d020500ce01788990c5e10e42d780090ca233ac68883f90ee60a62017c02f0063148c420402f805e18a431780310002079428f88a900ca1072018c51b118500be28d851f11860394454401d8042029a00bc003000f005c18e8321000d005e0178323003a00c400b401d82b200bc1918001006600fc09b81e50eca1f741f184f902aa090400e806e8067000401783230a42290c27f85231dbe28da017c15900a2001a014c5851c19009e0008a5a804b3d1c001820f0059008e4458003005a000406c400b868a002a00bc069000d003629c864d0d7e0034013802903ca158c0f691a1017a3fec32580f90b960ab400185f518fa067c0118017004a025c201802f0aca088c07383e1048d00be01385390052079435f91a10c9a158c32581ed017a172c7fd85f518fa067c0128465080500a601385390c9a292c014864b08d6159a014ca4b08d600a4013847c8053015452540278a723d0c35f864d017602d40138a4b08821114223803d2341009e32680b50176003429c8f430d7e07948d08441089a0c542b2864b000617d4021836907c6008c14780170046088a006c5390d7e1934019802700820034287802908820ffc525800303d625140288654805314e432686bf0066009c020850f001a013401785eb0c9200a41cc82c10ac616841648a4b01ae35d2013c5391e861afc71f802706be0bdc1178926809b14e435f80330082143c53684028083120c0cf40338a72193463e85130c1e17bc2408ce5089a00bc20140278c9a1c542228584803b00744bd402189fe140c01988c3009600cc28188cb0a0613d427f80410742000c0108033116e230c300802711aa01340ec8209005a222c168857308ea2154035801500f642fc28a873522c9013646a857311b2236c09d861112b63da43b683e70e663d1476d806b037d008602080330a06236427f88c30a4a330c7f78e9b031e0f9c02688d50a3622641d08ed1020200847ae80108043000c016888b0e6a1ce436486db00723a1c106802100d5013623a8ead0097146c44c40418066140c27f821680730bb400082cf10fd00ce2818052805b014443540279bd611d476680331d7100760488a5a800f000c5068003143e001c0208001003a288c4de80110b7a02b438e87411f8210442ed4007800600b40138007006a42ca016c0270002000c003801d144626f43288751143e00b40f28eaf0eca00e40f1848b0c5617b41f980af0b4900b60ac87510ca2152c1938613000600040258373048a08ec16280bd04be01cc0688d190ae600b42dd89cf22fa0bf417d871f0e6631345ad857d00ba164a025c3270686122c016807301a1009e0018007139600040ac85df003a288c4de8a1f00220d142de84871e4e02b43b687410daa1774138905c800f000400189bd003a288c30982c7141a009c32887dd1e7a3a0c01f83430096287c026800701a246ac291820d1bf60102003c6511d063cf43ee8001082a16c4003404d86860c9c01680d10b620674003402d8b7600b2025c6511d060d0c0018a0d1446000412482b106ce097402580d0804f000c01390b28097000400189bd0c2640842dd8a1e804f000c5018a0d058e00745118001137a287c00880ad0b7a121c3a0820d02860c04020401d8006009c3278e8300961f743a8803f009a148400e404b800642cc0018a0302b2009c16382010c9e3a0c1af805a804f0564013800301a200042ef89bd0022287c031806121f2272a013c0030c9e019c02b805f1ac6009c3b2837106be15ec025402782b2193c0018001048a0b14165802702aa15ec097816880bf193c2e48e090596159c1ba40578006280c0008057006e017a02bc0030002015c4de406780ce000c859800302b2012c27f85d68097012c00e4067800600040f2803700be280a031c0010bbe26f40688061139608043fa86bf0ced018612582d30c2e15d42dc817f214e05b202dc05b00bf146c020405b858e000c19483011eb600ec10a826c80af0c8418e90b280a7000c028c001022221e2018c0090a3a146c000803f146e296c01885b3012a396c80a83a10391013e1948114801b05740ec8203001901363008cfb0ace14fc2318ccc8093) (ReplayFast.packedGroup 4 0x1c7678eb7072a01e429281351fdd003617a80a88017003c29180128007001c00680030a46002a00cc019002b005c49b80078012007c00a4005800e0012008c007002100660038654802b001c8584013800e2ac2007c00712bd002e0038ab28007001c4b040018002000c009800f0016001c1b2400f801e000c00a8012801f000c00780d0802f005c003c003003a06840038023063e01b44ea400780460c7c003802d126e0062011c001003a0684036892b000201b4029801d126e148c517401d80020074011806d1211008e0118052803b0074003831f005a008e3bb8014803b0c7c03688f68033007c004400f85ce00aa002c029000a0b9c000800b0025001600286e4801700744a440058006001400c8b030026002c59180a522d5002e0138005004a006401a8a7f141a0b444d18b210016003c58f40058ca2000c0178023000900be00c802b8eee004a012c0250056004c000805880570b6c10c40258fba0062002c0030ca2009401580050e0d00ae50688cb00020122012c7dd0b6a0092014c0031419008e0118dc4804b008c677401f803e3b7a010c0210bb1008e012860100461c1c0044025805e00a4011802b004900be014862705560dd2015c6270a0a0eea014c0230c0207ac00440258c020022011c6030027001c02880128043)) (q (ReplayFast.packedGroup 1 0xc00c80070016003c23a800d068613fc75b8793072a0e741e88fc100f21c7429287191d360f9c7ae80210001003e00a800b000a006423a80030022) (ReplayFast.packedGroup 0 0x5c00183530001000e000801b001100060088005002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28967 : (runProg 6 (evenMask 217) (s28967,get4 s28967 0) p28967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h94 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28967 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4586,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z5400 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u109 Z1914 109),Z6945,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z264,Z4812,Z264,Z264⟩,⟨Z1105,(R (R Z5579 u115 115) u124 124),Z1105,Z1105⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7294,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3424⟩,⟨⟨Z440,Z4951,Z440,Z440⟩,⟨Z1355,(R (R Z5840 u114 114) u120 120),Z1355,Z1355⟩,Z2281,Z3670⟩,⟨⟨Z585,Z5261,Z585,Z585⟩,⟨(R u65 Z1689 65),Z6788,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2585 u54 54) u58 58),Z3990⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4702 u115 115) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R Z5416 u120 120),Z907,Z907⟩,⟨(R Z1971 u110 110),Z7167,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z3069 u115 115) u124 124)⟩,⟨⟨(R u7 Z305 7),(R Z4862 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z5737,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u110 110),Z7463,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3475⟩,⟨⟨Z482,(R Z5006 u114 114),Z482,Z482⟩,⟨(R u28 Z1404 28),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u62 (R u46 Z2367 46) 62),Z3778⟩,⟨⟨Z652,Z5297,Z652,Z652⟩,⟨(R u100 Z1749 100),Z6817,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2761,Z4079⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4749 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5469,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2007 71),Z7202,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3256⟩,⟨⟨(R u7 Z335 7),(R Z4886 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5760,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2221,Z7639,Z2221,Z2221⟩,Z3547⟩,⟨⟨Z515,Z5028,Z515,Z515⟩,⟨(R Z1499 u125 125),Z6723,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u109 Z2438 109),Z3826⟩,⟨⟨(R u7 Z716 7),Z5329,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1845 100),Z6877,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2836,Z4274⟩⟩,⟨⟨⟨Z141,Z4792,Z141,Z141⟩,⟨Z1062,(R Z5502 u115 115),Z1062,Z1062⟩,⟨Z2058,Z7258,Z2058,Z2058⟩,Z3337⟩,⟨⟨(R u71 Z369 71),Z4926,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R Z5783 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2246,Z3610⟩,⟨⟨Z553,(R Z5056 u124 124),Z553,Z553⟩,⟨Z1592,Z6756,Z1592,Z1592⟩,Z2489,Z3864⟩,⟨⟨(R u96 Z798 96),Z5373,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6900,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4358 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4610 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5404 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u46 Z1926 46),Z6978,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u57 Z3020 57)⟩,⟨⟨Z287,Z4819,Z287,Z287⟩,⟨(R Z1126 u94 94),(R Z5711 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u46 Z2141 46),Z7302,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3430⟩,⟨⟨Z459,(R Z4960 u114 114),Z459,Z459⟩,⟨Z1381,(R (R Z5844 u115 115) u120 120),Z1381,Z1381⟩,(R u109 Z2332 109),Z3696⟩,⟨⟨(R Z596 u92 92),(R Z5271 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1698 65),Z6794,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2634 u52 52),Z4014⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4730 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z940 u20 20),(R Z5429 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1976 u110 110),Z7181,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z314 7),(R Z4866 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z5743 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,Z7482,Z2194,Z2194⟩,Z3503⟩,⟨⟨Z486,(R Z5010 u124 124),Z486,Z486⟩,⟨Z1461,(R (R (R Z5866 u115 115) u120 120) u124 124),Z1461,Z1461⟩,Z2418,Z3784⟩,⟨⟨Z679,(R Z5312 u124 124),Z679,Z679⟩,⟨(R Z1763 u114 114),Z6849,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R Z2769 u125 125),Z4094⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5476 u115 115),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z7219,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z341 7),(R (R Z4891 u114 114) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1222 96),(R Z5771 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2226,Z7678,Z2226,Z2226⟩,Z3566⟩,⟨⟨Z522,(R Z5039 u120 120),Z522,Z522⟩,⟨Z1569,Z6731,Z1569,Z1569⟩,(R Z2452 u79 79),Z3830⟩,⟨⟨(R u7 Z723 7),(R Z5337 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1849 100),Z6886,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2865,(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4796 u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1073 u69 69),(R (R Z5506 u120 120) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2071,Z7262,Z2071,Z2071⟩,Z3355⟩,⟨⟨(R u1 Z389 1),Z4936,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1290 28),(R Z5787 u120 120),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2254,Z3633⟩,⟨⟨(R u28 Z558 28),Z5201,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 Z1640 96),Z6760,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R Z2503 u110 110),Z3880⟩,⟨⟨Z802,Z5378,Z802,Z802⟩,⟨(R Z1893 u45 45),Z6909,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4650 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z883,(R Z5408 u115 115),Z883,Z883⟩,⟨(R u46 Z1935 46),Z7038,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u57 Z3030 57)⟩,⟨⟨Z291,Z4852,Z291,Z291⟩,⟨(R u7 Z1132 7),(R Z5715 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2154 46),Z7418,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3445⟩,⟨⟨Z472,Z4965,Z472,Z472⟩,⟨Z1387,(R Z5848 u124 124),Z1387,Z1387⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3727⟩,⟨⟨Z620,(R Z5275 u124 124),Z620,Z620⟩,⟨(R u65 Z1704 65),Z6801,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2735,Z4034⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4740,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),(R Z5459 u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),Z7189,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3231⟩,⟨⟨(R u71 Z319 71),(R Z4871 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R Z5750 u120 120) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,Z7518,Z2202,Z2202⟩,Z3519⟩,⟨⟨Z490,(R Z5015 u114 114),Z490,Z490⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5872 u120 120) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2425 u45 45),Z3801⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5318,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1788 u36 36),Z6863,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z2807 126),(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5488 u114 114),Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z7224,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z4896 u115 115) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5775 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,Z7827,Z2237,Z2237⟩,Z3583⟩,⟨⟨(R Z541 u79 79),(R Z5043 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1578 u32 32),Z6743,(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2459,Z3839⟩,⟨⟨Z773,Z5364,Z773,Z773⟩,⟨(R u100 Z1853 100),Z6890,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z2874 u115 115) u120 120),Z4310⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4802,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1077,Z5542,Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z7268,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3375⟩,⟨⟨(R u65 Z421 65),Z4942,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5799 u120 120),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2267 u36 36),Z3645⟩,⟨⟨Z564,Z5207,Z564,Z564⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6772,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R u57 Z2509 57),Z3884⟩,⟨⟨Z811,Z5383,Z811,Z811⟩,⟨(R u109 Z1899 109),Z6913,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u121 Z2953 121),Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4666 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R Z5412 u120 120),Z895,Z895⟩,⟨Z1956,Z7049,Z1956,Z1956⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z295 u69 69),(R Z4857 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1141 7),(R Z5733 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2183 u110 110),Z7455,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3469⟩,⟨⟨Z478,(R Z4977 u124 124),Z478,Z478⟩,⟨(R Z1391 u92 92),(R Z5852 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u62 (R u46 Z2360 46) 62),Z3757⟩,⟨⟨(R u109 Z632 109),(R Z5292 u114 114),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1734 u36 36),Z6811,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2751,Z4058⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4745 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5463,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1993 7),Z7196,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z329 71),Z4875,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5756 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,Z7614,Z2212,Z2212⟩,Z3534⟩,⟨⟨Z499,(R Z5019 u124 124),Z499,Z499⟩,⟨(R (R Z1495 u94 94) u125 125),Z6717,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u109 Z2430 109),Z3809⟩,⟨⟨(R u7 Z707 7),Z5323,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1792 100),Z6868,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2826,Z4195⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4785,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,Z5493,Z1054,Z1054⟩,⟨(R Z2052 u36 36),Z7233,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3326⟩,⟨⟨(R u71 Z365 71),(R (R Z4901 u120 120) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),(R Z5779 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z7845,Z2241,Z2241⟩,Z3594⟩,⟨⟨Z546,(R (R Z5049 u115 115) u124 124),Z546,Z546⟩,⟨(R u96 Z1583 96),Z6750,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u46 Z2469 46),Z3860⟩,⟨⟨(R Z784 u32 32),Z5369,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6895,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z2888,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4807 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5552,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z7277,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3386⟩,⟨⟨(R u65 Z428 65),(R Z4947 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1343 28),(R (R Z5809 u115 115) u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u100 Z2273 100),Z3661⟩,⟨⟨Z573,(R Z5219 u120 120),Z573,Z573⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z6784,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,(R u121 Z2551 121),Z3947⟩,⟨⟨(R u65 Z840 65),Z5389,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u109 Z1905 109),Z6937,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u121 Z2961 121),Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4594,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5401 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1920 u69 69),Z6955,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z267,Z4815,Z267,Z267⟩,⟨Z1114,(R Z5586 u124 124),Z1114,Z1114⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7298,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3425⟩,⟨⟨Z452,Z4955,Z452,Z452⟩,⟨Z1358,(R (R Z5841 u114 114) u124 124),Z1358,Z1358⟩,(R u100 Z2283 100),Z3689⟩,⟨⟨(R Z593 u92 92),(R Z5266 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1692 65),Z6789,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3994⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4714 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u114 114),(R Z5417 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1972 u110 110),Z7173,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u7 Z306 7),(R Z4863 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R (R Z5740 u114 114) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,Z7469,Z2189,Z2189⟩,Z3498⟩,⟨⟨Z483,(R Z5007 u115 115),Z483,Z483⟩,⟨(R u28 Z1410 28),(R (R Z5862 u114 114) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u62 (R u46 Z2368 46) 62),Z3780⟩,⟨⟨Z657,(R (R Z5301 u114 114) u124 124),Z657,Z657⟩,⟨(R u100 Z1751 100),Z6818,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2764,Z4082⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4750,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5471 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2010 71),Z7206,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3257⟩,⟨⟨(R u7 Z338 7),(R Z4887 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1210 96),(R Z5768 u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2222,Z7655,Z2222,Z2222⟩,Z3550⟩,⟨⟨Z517,(R Z5036 u114 114),Z517,Z517⟩,⟨Z1553,Z6725,Z1553,Z1553⟩,(R u109 Z2439 109),Z3827⟩,⟨⟨(R u7 Z719 7),Z5330,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1846 100),Z6878,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2838,Z4278⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4793 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1067,(R Z5503 u120 120),Z1067,Z1067⟩,⟨(R u100 Z2061 100),Z7259,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3351⟩,⟨⟨(R u71 Z370 71),Z4927,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z5784 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2248,Z3611⟩,⟨⟨(R u28 Z554 28),Z5197,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1594,Z6757,Z1594,Z1594⟩,Z2498,Z3866⟩,⟨⟨Z799,Z5375,Z799,Z799⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6902,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u57 Z2939 57),(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4614 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R (R Z5405 u114 114) u120 120),Z859,Z859⟩,⟨Z1928,Z6987,Z1928,Z1928⟩,(R u57 Z3021 57)⟩,⟨⟨Z288,(R Z4824 u124 124),Z288,Z288⟩,⟨(R Z1127 u94 94),(R Z5712 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u46 Z2143 46),Z7306,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3437⟩,⟨⟨Z467,Z4962,Z467,Z467⟩,⟨Z1384,(R (R Z5845 u115 115) u124 124),Z1384,Z1384⟩,(R u109 Z2334 109),Z3713⟩,⟨⟨(R Z597 u92 92),(R Z5272 u115 115),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1700 65),Z6795,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2635 u52 52),Z4022⟩⟩,⟨⟨⟨Z35,Z4734,Z35,Z35⟩,⟨(R Z941 u20 20),Z5454,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,Z7183,Z1977,Z1977⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z315 7),Z4867,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R (R Z5745 u115 115) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,Z7483,Z2196,Z2196⟩,Z3505⟩,⟨⟨Z487,Z5011,Z487,Z487⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5868 u115 115) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2420,Z3786⟩,⟨⟨Z680,Z5313,Z680,Z680⟩,⟨Z1765,Z6857,Z1765,Z1765⟩,(R Z2770 u125 125),Z4095⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z5477,Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z7220,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z342 7),(R (R Z4892 u114 114) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5772 u124 124),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2232,Z7679,Z2232,Z2232⟩,Z3568⟩,⟨⟨Z529,(R Z5040 u124 124),Z529,Z529⟩,⟨(R Z1574 u32 32),Z6733,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2454,Z3833⟩,⟨⟨(R u7 Z725 7),(R Z5338 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6887,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2866,Z4298⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4797 u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1074 u69 69),(R Z5508 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z2074 100),Z7264,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3357⟩,⟨⟨(R u1 Z398 1),Z4937,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1291 28),(R Z5788 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2255,Z3635⟩,⟨⟨(R u28 Z560 28),(R Z5203 u115 115),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1641 96),Z6761,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R Z2504 u110 110),Z3881⟩,⟨⟨(R u96 Z803 96),(R Z5379 u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1894,Z6910,Z1894,Z1894⟩,(R u121 Z2949 121),(R Z4414 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4654 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R (R Z5409 u115 115) u120 120),Z884,Z884⟩,⟨Z1937,Z7040,Z1937,Z1937⟩,(R u57 Z3031 57)⟩,⟨⟨Z292,(R Z4853 u114 114),Z292,Z292⟩,⟨(R u7 Z1135 7),Z5716,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2160 u58 58),Z7422,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3446⟩,⟨⟨Z473,Z4968,Z473,Z473⟩,⟨(R Z1388 u92 92),Z5849,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3750⟩,⟨⟨(R Z621 u45 45),Z5276,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1706,Z6806,Z1706,Z1706⟩,(R (R Z2740 u54 54) u61 61),(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4741,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),Z5460,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1987 7),Z7193,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4872,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5752 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,Z7573,Z2204,Z2204⟩,Z3528⟩,⟨⟨Z491,(R Z5016 u115 115),Z491,Z491⟩,⟨Z1484,Z6030,Z1484,Z1484⟩,(R Z2427 u45 45),Z3803⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5320,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1789 u36 36),Z6864,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u126 Z2818 126),Z4190⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4781 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1050,Z5490,Z1050,Z1050⟩,⟨(R u71 Z2023 71),Z7226,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3318⟩,⟨⟨(R u71 Z362 71),(R Z4897 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R (R Z5776 u114 114) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z7829,Z2238,Z2238⟩,Z3589⟩,⟨⟨Z543,(R (R Z5044 u114 114) u120 120),Z543,Z543⟩,⟨Z1579,Z6744,Z1579,Z1579⟩,Z2461,Z3854⟩,⟨⟨(R Z779 u32 32),Z5366,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6892,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R Z2875 u120 120),Z4326⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4803,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1079,Z5544,Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z7273,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3382⟩,⟨⟨(R u65 Z422 65),Z4943,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5800 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2269,Z3647⟩,⟨⟨(R u28 Z565 28),Z5212,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6779,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R u57 Z2512 57),Z3885⟩,⟨⟨(R u1 Z814 1),(R Z5384 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1900,Z6914,Z1900,Z1900⟩,(R u121 Z2955 121),(R Z4530 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4667 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R Z5413 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1957,Z7050,Z1957,Z1957⟩,(R u121 Z3056 121)⟩,⟨⟨(R Z296 u69 69),Z4858,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1143 7),Z5734,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2185 u110 110),Z7456,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3470⟩,⟨⟨Z479,Z5002,Z479,Z479⟩,⟨(R Z1392 u92 92),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u62 (R u46 Z2362 46) 62),Z3763⟩,⟨⟨(R u109 Z635 109),Z5294,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u100 Z1739 100),Z6812,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2755,Z4062⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4746 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5464,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1995 7),Z7197,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3245⟩,⟨⟨(R u71 Z332 71),(R Z4883 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,Z5757,Z1177,Z1177⟩,⟨Z2213,Z7615,Z2213,Z2213⟩,Z3538⟩,⟨⟨Z500,Z5020,Z500,Z500⟩,⟨(R (R Z1496 u94 94) u125 125),Z6718,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2432,Z3822⟩,⟨⟨(R u7 Z710 7),(R Z5324 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1793 100),Z6869,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2827,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4788,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,(R (R Z5497 u114 114) u124 124),Z1056,Z1056⟩,⟨(R Z2053 u36 36),Z7241,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3327⟩,⟨⟨(R u71 Z366 71),(R Z4903 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R (R Z5780 u115 115) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2242,Z3596⟩,⟨⟨(R u28 Z549 28),(R Z5050 u115 115),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1584 96),Z6751,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2472,Z3861⟩,⟨⟨Z795,(R Z5370 u120 120),Z795,Z795⟩,⟨(R u100 Z1859 100),Z6896,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4809,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5569 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7278,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3388⟩,⟨⟨(R u65 Z430 65),Z4948,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1346 28),(R Z5810 u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2275,Z3663⟩,⟨⟨Z577,(R Z5220 u124 124),Z577,Z577⟩,⟨(R u1 Z1663 1),Z6785,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2556 u114 114) u115 115),Z3974⟩,⟨⟨(R u65 Z843 65),(R Z5397 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u109 Z1908 109),Z6939,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u121 Z2962 121),(R Z4566 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4598 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z5402,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,Z6968,Z1924,Z1924⟩,Z3018⟩,⟨⟨Z269,Z4816,Z269,Z269⟩,⟨(R Z1123 u94 94),Z5708,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z7300,Z2136,Z2136⟩,Z3427⟩,⟨⟨Z453,Z4956,Z453,Z453⟩,⟨Z1378,(R Z5842 u114 114),Z1378,Z1378⟩,(R u100 Z2286 100),Z3690⟩,⟨⟨Z594,Z5268,Z594,Z594⟩,⟨(R u65 Z1694 65),Z6792,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2629,Z4006⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4722 u120 120) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z5427,Z917,Z917⟩,⟨(R Z1974 u110 110),Z7179,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z309 7),Z4864,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1151,(R (R Z5741 u114 114) u124 124),Z1151,Z1151⟩,⟨Z2191,Z7474,Z2191,Z2191⟩,Z3500⟩,⟨⟨Z484,Z5008,Z484,Z484⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5864 u115 115) u124 124),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,Z2401,Z3782⟩,⟨⟨(R u46 Z659 46),(R (R Z5305 u115 115) u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u100 Z1753 100),Z6824,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2766 u125 125),Z4086⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5472,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2012 71),Z7208,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z339 7),Z4888,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5769 u115 115),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2224,Z7662,Z2224,Z2224⟩,Z3563⟩,⟨⟨Z518,(R Z5037 u115 115),Z518,Z518⟩,⟨Z1566,Z6726,Z1566,Z1566⟩,(R u109 Z2441 109),Z3828⟩,⟨⟨(R u7 Z720 7),Z5333,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6884,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z2839,Z4286⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4794 u115 115),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1070 u69 69),(R Z5504 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z2067 100),Z7260,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3352⟩,⟨⟨Z386,Z4930,Z386,Z386⟩,⟨(R u121 Z1280 121),Z5785,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2249,Z3613⟩,⟨⟨Z555,Z5198,Z555,Z555⟩,⟨Z1597,Z6758,Z1597,Z1597⟩,(R Z2501 u110 110),Z3868⟩,⟨⟨(R u96 Z800 96),(R Z5376 u114 114),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1866 100),Z6904,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u57 Z2945 57),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4618,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5406 u114 114) u124 124),Z864,Z864⟩,⟨(R u46 Z1929 46),Z6988,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u57 Z3022 57)⟩,⟨⟨Z289,Z4849,Z289,Z289⟩,⟨(R Z1128 u94 94),Z5713,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u46 Z2147 46),Z7414,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3441⟩,⟨⟨Z469,(R Z4963 u120 120),Z469,Z469⟩,⟨Z1385,(R Z5846 u115 115),Z1385,Z1385⟩,(R u109 Z2336 109),Z3716⟩,⟨⟨(R Z598 u92 92),Z5273,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1701 65),Z6798,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2637 u52 52),(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z5457,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),Z7187,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u7 Z316 7),Z4869,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5747 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,Z7492,Z2198,Z2198⟩,Z3506⟩,⟨⟨Z488,Z5012,Z488,Z488⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5869 u120 120) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2422 u45 45),Z3787⟩,⟨⟨Z683,Z5316,Z683,Z683⟩,⟨Z1782,Z6858,Z1782,Z1782⟩,(R Z2771 u125 125),(R Z4098 u114 114)⟩⟩,⟨⟨⟨Z87,Z4777,Z87,Z87⟩,⟨Z1038,(R Z5479 u124 124),Z1038,Z1038⟩,⟨(R u71 Z2019 71),Z7222,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z343 7),(R Z4893 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,Z5773,Z1235,Z1235⟩,⟨Z2233,Z7681,Z2233,Z2233⟩,Z3570⟩,⟨⟨Z535,Z5041,Z535,Z535⟩,⟨(R Z1575 u32 32),Z6734,(R Z1575 u32 32),(R Z1575 u32 32)⟩,(R u46 Z2455 46),Z3835⟩,⟨⟨Z758,Z5339,Z758,Z758⟩,⟨(R u100 Z1851 100),Z6888,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2872 u115 115) u120 120),(R Z4302 u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4798,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1075 u69 69),Z5535,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2080 u120 120),Z7266,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3359⟩,⟨⟨(R u65 Z415 65),Z4938,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5796 u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2258,Z3642⟩,⟨⟨(R u28 Z562 28),(R Z5205 u120 120),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 Z1642 96),Z6763,(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R Z2506 u110 110),Z3882⟩,⟨⟨(R u96 Z804 96),(R Z5380 u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1897 u45 45),Z6911,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u121 Z2951 121),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4662 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),(R (R Z5410 u115 115) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1951,Z7046,Z1951,Z1951⟩,(R u57 Z3032 57)⟩,⟨⟨Z293,(R Z4854 u115 115),Z293,Z293⟩,⟨(R u7 Z1137 7),Z5718,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,Z7429,Z2166,Z2166⟩,Z3447⟩,⟨⟨Z476,Z4972,Z476,Z476⟩,⟨(R Z1389 u92 92),(R (R Z5850 u120 120) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3754⟩,⟨⟨(R Z625 u45 45),Z5278,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1712,Z6809,Z1712,Z1712⟩,(R (R Z2741 u54 54) u61 61),(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4742,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u115 115),(R Z5461 u120 120),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1990 7),Z7194,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4873 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5754,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z7598,Z2207,Z2207⟩,Z3530⟩,⟨⟨Z492,Z5017,Z492,Z492⟩,⟨Z1485,Z6713,Z1485,Z1485⟩,(R u109 Z2428 109),Z3805⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5321 u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1790 u36 36),Z6865,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2821 u114 114) u120 120),Z4193⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4782 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z5491 u120 120),Z1051,Z1051⟩,⟨Z2030,Z7230,Z2030,Z2030⟩,Z3321⟩,⟨⟨(R u71 Z363 71),(R Z4899 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),(R (R Z5777 u114 114) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,Z7831,Z2239,Z2239⟩,Z3591⟩,⟨⟨(R Z544 u79 79),(R (R Z5045 u114 114) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1580 96),Z6748,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2463,Z3858⟩,⟨⟨(R Z781 u32 32),(R Z5367 u114 114),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u100 Z1855 100),Z6893,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R Z2876 u115 115) u120 120),Z4330⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4804,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1082,Z5547,Z1082,Z1082⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7274,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3384⟩,⟨⟨(R u65 Z424 65),Z4945,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5801,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u100 Z2270 100),Z3649⟩,⟨⟨(R u28 Z566 28),Z5215,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6780,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,(R u57 Z2518 57),Z3886⟩,⟨⟨(R u1 Z817 1),(R Z5385 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u109 Z1902 109),Z6916,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u121 Z2956 121),(R Z4546 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),Z5414,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1960,Z7155,Z1960,Z1960⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z297 u69 69),Z4859,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1145 7),(R Z5735 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,Z7460,Z2186,Z2186⟩,Z3471⟩,⟨⟨Z480,Z5003,Z480,Z480⟩,⟨(R u28 Z1397 28),(R (R Z5856 u114 114) u115 115),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u62 (R u46 Z2364 46) 62),Z3775⟩,⟨⟨(R u109 Z644 109),(R Z5295 u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u100 Z1740 100),Z6813,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2757,Z4077⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4747,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5466,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1996 7),Z7198,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3254⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4884 u115 115),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1182,(R Z5758 u120 120),Z1182,Z1182⟩,⟨Z2219,Z7617,Z2219,Z2219⟩,Z3545⟩,⟨⟨Z503,Z5022,Z503,Z503⟩,⟨(R (R Z1497 u94 94) u125 125),Z6719,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2433,Z3823⟩,⟨⟨(R u7 Z713 7),(R Z5325 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1796 100),Z6870,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2830,Z4254⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R Z5499 u115 115),Z1058,Z1058⟩,⟨(R Z2055 u36 36),Z7247,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3328⟩,⟨⟨(R u71 Z367 71),Z4921,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R (R Z5781 u115 115) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2243,Z3606⟩,⟨⟨Z551,(R Z5052 u124 124),Z551,Z551⟩,⟨(R u96 Z1586 96),Z6753,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2485,Z3862⟩,⟨⟨(R u96 Z796 96),(R Z5371 u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6897,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4810 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5570 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z7287,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3390⟩,⟨⟨(R u65 Z431 65),(R Z4949 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1347 28),(R (R Z5838 u114 114) u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u100 Z2277 100),Z3665⟩,⟨⟨Z579,Z5228,Z579,Z579⟩,⟨(R u1 Z1666 1),Z6786,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3982⟩,⟨⟨(R u65 Z845 65),(R Z5398 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1909,Z6940,Z1909,Z1909⟩,(R u121 Z2963 121),(R Z4570 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4602 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z5403 u114 114) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z6977,Z1925,Z1925⟩,(R u57 Z3019 57)⟩,⟨⟨Z270,Z4817,Z270,Z270⟩,⟨(R Z1124 u94 94),Z5710,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2138,Z7301,Z2138,Z2138⟩,Z3428⟩,⟨⟨Z456,Z4959,Z456,Z456⟩,⟨Z1379,(R Z5843 u115 115),Z1379,Z1379⟩,(R Z2291 u124 124),Z3691⟩,⟨⟨(R Z595 u92 92),Z5270,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1695 65),Z6793,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2632,Z4010⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4726 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z5428 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1975 u110 110),Z7180,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z312 7),(R Z4865 u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R Z5742 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2193,Z7478,Z2193,Z2193⟩,Z3501⟩,⟨⟨Z485,(R Z5009 u120 120),Z485,Z485⟩,⟨Z1447,(R Z5865 u115 115),Z1447,Z1447⟩,Z2407,Z3783⟩,⟨⟨(R u46 Z670 46),(R (R Z5310 u120 120) u124 124),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1756,Z6838,Z1756,Z1756⟩,(R Z2767 u125 125),Z4093⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5474,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2013 71),Z7215,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z340 7),(R (R Z4889 u114 114) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5770,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2225,Z7668,Z2225,Z2225⟩,Z3564⟩,⟨⟨Z519,Z5038,Z519,Z519⟩,⟨Z1568,Z6727,Z1568,Z1568⟩,Z2444,Z3829⟩,⟨⟨(R u7 Z722 7),(R Z5335 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1848 100),Z6885,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2851,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4795,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1072 u69 69),Z5505,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u100 Z2069 100),Z7261,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3353⟩,⟨⟨Z387,(R Z4935 u124 124),Z387,Z387⟩,⟨Z1288,(R (R Z5786 u120 120) u124 124),Z1288,Z1288⟩,Z2252,Z3620⟩,⟨⟨(R u28 Z556 28),Z5199,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1605 u79 79),Z6759,(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R Z2502 u110 110),Z3875⟩,⟨⟨(R u96 Z801 96),(R Z5377 u115 115),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1871,Z6908,Z1871,Z1871⟩,(R u57 Z2946 57),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R Z5407 u114 114),Z882,Z882⟩,⟨Z1931,Z7031,Z1931,Z1931⟩,(R u57 Z3029 57)⟩,⟨⟨Z290,Z4850,Z290,Z290⟩,⟨Z1129,(R Z5714 u120 120),Z1129,Z1129⟩,⟨(R u46 Z2149 46),Z7416,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3443⟩,⟨⟨Z470,(R Z4964 u124 124),Z470,Z470⟩,⟨Z1386,(R Z5847 u120 120),Z1386,Z1386⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3722⟩,⟨⟨Z599,(R Z5274 u120 120),Z599,Z599⟩,⟨(R u65 Z1703 65),Z6799,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2719,(R Z4030 u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4736,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5458 u114 114),Z943,Z943⟩,⟨(R u7 Z1984 7),Z7188,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3211⟩,⟨⟨(R u7 Z317 7),(R Z4870 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5748 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,Z7508,Z2200,Z2200⟩,Z3517⟩,⟨⟨Z489,Z5014,Z489,Z489⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5871 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R Z2423 u45 45),Z3789⟩,⟨⟨Z689,Z5317,Z689,Z689⟩,⟨(R Z1787 u36 36),Z6862,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 Z2806 126),(R Z4102 u115 115)⟩⟩,⟨⟨⟨Z88,(R Z4779 u115 115),Z88,Z88⟩,⟨Z1044,Z5480,Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z7223,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨(R u7 Z344 7),(R Z4894 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R (R Z5774 u114 114) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,Z7684,Z2236,Z2236⟩,Z3581⟩,⟨⟨(R Z540 u79 79),(R (R Z5042 u114 114) u115 115),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1576 u32 32),Z6735,(R Z1576 u32 32),(R Z1576 u32 32)⟩,(R u46 Z2456 46),Z3837⟩,⟨⟨Z771,Z5363,Z771,Z771⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6889,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R (R Z2873 u115 115) u120 120),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4799,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1076,(R Z5540 u124 124),Z1076,Z1076⟩,⟨Z2083,Z7267,Z2083,Z2083⟩,Z3373⟩,⟨⟨(R u65 Z418 65),Z4941,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5798,Z1322,Z1322⟩,Z2261,Z3644⟩,⟨⟨(R u28 Z563 28),(R Z5206 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 Z1652 96),Z6764,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2507,Z3883⟩,⟨⟨(R Z806 u79 79),Z5381,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1898,Z6912,Z1898,Z1898⟩,(R u121 Z2952 121),Z4525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4665 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z5411 u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1953,Z7048,Z1953,Z1953⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z294 u69 69),(R Z4856 u120 120),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1139 7),(R Z5732 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z7454,Z2177,Z2177⟩,Z3449⟩,⟨⟨Z477,Z4975,Z477,Z477⟩,⟨(R Z1390 u92 92),(R Z5851 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R u109 Z2347 109) u125 125),Z3756⟩,⟨⟨Z631,(R Z5283 u124 124),Z631,Z631⟩,⟨Z1729,Z6810,Z1729,Z1729⟩,(R (R Z2744 u54 54) u61 61),Z4046⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4744,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R Z5462 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z7195,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4874 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5755 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,Z7601,Z2209,Z2209⟩,Z3531⟩,⟨⟨Z493,(R Z5018 u120 120),Z493,Z493⟩,⟨Z1487,Z6714,Z1487,Z1487⟩,(R u109 Z2429 109),Z3806⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5322 u115 115),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1791,Z6866,Z1791,Z1791⟩,Z2825,Z4194⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R Z5492 u124 124),Z1053,Z1053⟩,⟨Z2044,Z7231,Z2044,Z2044⟩,Z3322⟩,⟨⟨(R u71 Z364 71),Z4900,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),(R Z5778 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,Z7839,Z2240,Z2240⟩,Z3593⟩,⟨⟨(R Z545 u79 79),(R Z5046 u114 114),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 Z1581 96),Z6749,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u46 Z2465 46),Z3859⟩,⟨⟨(R Z783 u32 32),(R Z5368 u115 115),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6894,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R Z2877 u115 115),Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4806,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5549 u124 124),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z7275,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3385⟩,⟨⟨(R u65 Z427 65),(R Z4946 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R Z5802 u114 114) u115 115),Z1341,Z1341⟩,Z2272,Z3651⟩,⟨⟨Z568,Z5218,Z568,Z568⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6781,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R u121 Z2550 121),Z3939⟩,⟨⟨(R u1 Z823 1),Z5386,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,Z6933,Z1903,Z1903⟩,(R u121 Z2957 121),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4686 u114 114) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),(R (R Z5415 u120 120) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1969,Z7158,Z1969,Z1969⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z304 7),Z4861,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z5736 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2187 u110 110),Z7462,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3472⟩,⟨⟨Z481,Z5005,Z481,Z481⟩,⟨(R u28 Z1398 28),(R (R Z5858 u114 114) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u62 (R u46 Z2365 46) 62),Z3776⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5296 u124 124),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1743,Z6815,Z1743,Z1743⟩,Z2758,Z4078⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4748 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R Z5467 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1997 7),Z7201,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3255⟩,⟨⟨Z334,Z4885,Z334,Z334⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5759 u124 124),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2220,Z7627,Z2220,Z2220⟩,Z3546⟩,⟨⟨Z514,(R Z5023 u114 114),Z514,Z514⟩,⟨(R (R Z1498 u94 94) u125 125),Z6720,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2435,Z3824⟩,⟨⟨(R u7 Z714 7),Z5326,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u115 115),Z6873,(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z2832,Z4270⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4790,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,(R (R Z5501 u115 115) u124 124),Z1060,Z1060⟩,⟨(R u100 Z2057 100),Z7257,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3335⟩,⟨⟨(R u71 Z368 71),Z4922,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R Z5782 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2245,Z3609⟩,⟨⟨(R u28 Z552 28),(R (R Z5054 u120 120) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1588 96),Z6755,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2487,Z3863⟩,⟨⟨Z797,Z5372,Z797,Z797⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6898,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R (R Z2903 u52 52) u64 64),Z4354⟩⟩,⟨⟨⟨Z247,(R Z4811 u124 124),Z247,Z247⟩,⟨Z1103,(R (R Z5575 u114 114) u124 124),Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z7291,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3422⟩,⟨⟨Z436,(R Z4950 u124 124),Z436,Z436⟩,⟨(R u28 Z1349 28),(R Z5839 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u100 Z2279 100),Z3666⟩,⟨⟨Z581,Z5258,Z581,Z581⟩,⟨(R u1 Z1672 1),Z6787,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3986⟩,⟨⟨(R u65 Z847 65),Z5399,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u109 Z1911 109),Z6941,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R (R u121 Z2964 121) u125 125),(R Z4582 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28967 ok28967)
