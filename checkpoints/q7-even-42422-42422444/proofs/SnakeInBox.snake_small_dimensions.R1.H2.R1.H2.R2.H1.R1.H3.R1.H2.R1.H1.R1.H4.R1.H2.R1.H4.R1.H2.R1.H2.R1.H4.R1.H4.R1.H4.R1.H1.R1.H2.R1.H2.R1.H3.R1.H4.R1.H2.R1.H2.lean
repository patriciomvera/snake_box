import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s27591 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053944576715079738) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 14362001480) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 7305766419586253045782) (lf 1630279) (lf 1630279)) (lf 130857655943338)) (node (node (lf 1138699) (lf 8264898035527627112476) (lf 1138699) (lf 1138699)) (node (lf 11342766217) (lf 1080992560946430024) (lf 11342766217) (lf 11342766217)) (node (lf 7449731143) (lf 8781532974780047196196) (lf 7449731143) (lf 7449731143)) (lf 2023641)) (node (node (lf 11879456905) (lf 8412526037910170271784) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 7305604282303086018568) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12618104419557713690646) (lf 3522861)) (node (node (lf 118757994430600) (lf 9371765743541136310324) (lf 118757994430600) (lf 118757994430600)) (node (lf 12550824091) (lf 7969687071156861091852) (lf 12550824091) (lf 12550824091)) (lf 15101272225) (lf 3441003))) (node (node (node (lf 1204359) (lf 15435874311) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 126458065109076) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453701) (lf 7969714100451206758426) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735783)) (node (node (lf 112711552868493) (lf 8264979100320919928860) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167022243) (lf 8486466160781729382484) (lf 129205167022243) (lf 129205167022243)) (node (lf 62127843418185) (lf 7305793449980110340134) (lf 62127843418185) (lf 62127843418185)) (lf 3350935)) (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 7231871349203642138632) (lf 3959873587) (lf 3959873587)) (lf 48934106603593) (lf 3391803)) (node (node (lf 18143888236557) (lf 7822338320538517733428) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 7969759128750899150860) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 195719848542276) (lf 3252619))) (node (node (node (lf 2483134469) (lf 128652189450312) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 126458870415456) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 7969885237237047148570) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 202317723713584)) (node (node (lf 81605370723245044590002182) (lf 8486421093999130017820) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234469) (lf 8855491114249139077204) (lf 11611234469) (lf 11611234469)) (node (lf 1008921229322190992) (lf 7969849220534656024624) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293455)) (node (node (lf 14295670933) (lf 8486511172588747358248) (lf 14295670933) (lf 14295670933)) (node (lf 99517816152213) (lf 7674728314962298044424) (lf 99517816152213) (lf 99517816152213)) (lf 14698569931) (lf 3342663)) (node (node (lf 4228112407) (lf 116560447045686) (lf 4228112407) (lf 4228112407)) (node (lf 9371806279240076607646) (lf 6125012668180596998164) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15504007335) (lf 819747500218302504))) (node (node (node (lf 188423) (lf 1008926172627337306) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 981901273039798344) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 7969741127546529169444) (lf 44535388872717) (lf 44535388872717)) (lf 8523800679)) (node (node (lf 1187857) (lf 8634085118581622439964) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 5460866824533992112136) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8781541996272953114686) (lf 1744981) (lf 1744981)) (lf 3293473)) (node (node (lf 100615985488019) (lf 126455380754476) (lf 100615985488019) (lf 100615985488019)) (node (lf 855784546461073558) (lf 7010429357724455305228) (lf 855784546461073558) (lf 855784546461073558)) (lf 17114603739) (lf 3277145)) (node (node (lf 15100813471) (lf 9371900852629469298742) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021443) (lf 7969885233938512265236) (lf 55531042021443) (lf 55531042021443)) (lf 1974503) (lf 12214919222)))) (node (node (node (node (lf 155659) (lf 14228185172) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 15435874376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 7305793441184017317910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856929895)) (node (node (lf 614411) (lf 6715425576528734748700) (lf 614411) (lf 614411)) (node (lf 11879653513) (lf 8043735291414593568844) (lf 11879653513) (lf 11879653513)) (node (lf 16040730831) (lf 8781623046772594769956) (lf 16040730831) (lf 16040730831)) (lf 1720444884563640382)) (node (node (lf 14027202705) (lf 8486322021404397453352) (lf 14027202705) (lf 14027202705)) (node (lf 97318390276241) (lf 7305631303900850290696) (lf 97318390276241) (lf 97318390276241)) (lf 135804250415303) (lf 3260721)) (node (node (lf 85232590831888008332066826) (lf 116560312827956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855786745484361882) (lf 6272613637970259607564) (lf 855786745484361882) (lf 855786745484361882)) (lf 6913040483) (lf 3309935))) (node (node (node (lf 1335435) (lf 16107233392) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 119861129461846) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453641) (lf 7969741122048971030554) (lf 44535120453641) (lf 44535120453641)) (lf 140203773485287)) (node (node (lf 7526974222789667537028) (lf 119857237147676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913990596238000266) (lf 8486484175180238897236) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101553310987325458780586000) (lf 7674737338654227218470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211529)) (node (node (lf 46732801187861) (lf 918826688061177896) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 7969759126551875895304) (lf 12148170899) (lf 12148170899)) (lf 123709622509781) (lf 3162431)) (node (node (lf 10537361549) (lf 8855355988668131672116) (lf 10537361549) (lf 10537361549)) (node (lf 96114251522628260181950494) (lf 7969786150348663422988) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15369789637) (lf 3416479))) (node (node (node (lf 9463472261) (lf 981896878281670732) (lf 9463472261) (lf 9463472261)) (node (lf 127004935774371) (lf 126459138850916) (lf 127004935774371) (lf 127004935774371)) (node (lf 120410282221763) (lf 7231979448788838760480) (lf 120410282221763) (lf 120410282221763)) (lf 16174948529)) (node (node (lf 1433745) (lf 8043735265026314502172) (lf 1433745) (lf 1433745)) (node (lf 11611185293) (lf 8634112177562782056544) (lf 11611185293) (lf 11611185293)) (node (lf 1728595) (lf 7969876242132420296752) (lf 1728595) (lf 1728595)) (lf 3211543)) (node (node (lf 47830836371475) (lf 8855491090059883266088) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309031) (lf 7674737322161552801800) (lf 4228309031) (lf 4228309031)) (lf 794715) (lf 3195211)) (node (node (lf 1319071) (lf 125356540198966) (lf 1319071) (lf 1319071)) (node (lf 5033746499) (lf 7969687075554907602964) (lf 5033746499) (lf 5033746499)) (lf 16577781959) (lf 954855489039663144))) (node (node (node (lf 1237127) (lf 1035951068658057312) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 1053958868151468104) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 7010555471708161441828) (lf 114912724033677) (lf 114912724033677)) (lf 7986798647)) (node (node (lf 5435957261) (lf 9371999917527620468764) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 7674476113383164837896) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 7969885260326791331908) (lf 48933972254741) (lf 48933972254741)) (lf 3211559)) (node (node (lf 10134659209) (lf 954857684640268332) (lf 10134659209) (lf 10134659209)) (node (lf 1107989974220062870) (lf 7674512144379207122956) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 17114554575) (lf 3391845)) (node (node (lf 15100813457) (lf 9371981917422762115126) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 6125057705276382412822) (lf 55531042086981) (lf 55531042086981)) (lf 1974441) (lf 954863185621057590)))) (node (node (node (node (lf 548883) (lf 14362001419) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 117661435084876) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 8781541974282720559126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826438324327)) (node (node (lf 1663115) (lf 8486313007608072929308) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 8855392030659290234956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695943) (lf 7674638259462424887334) (lf 1695943) (lf 1695943)) (lf 17114783935)) (node (node (lf 1812111379) (lf 8633913988392851816488) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328744) (lf 6493992579054663139336) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 118211661586583) (lf 3522869)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482925) (lf 6272631652368769122316) (lf 1482925) (lf 1482925)) (lf 15369789603) (lf 3441009))) (node (node (node (lf 1597603) (lf 112159246352456) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 131955757547606) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 48933166948361) (lf 7674611231267590848538) (lf 48933166948361) (lf 48933166948361)) (lf 9372026984762366017710)) (node (node (lf 253969) (lf 139648446742556) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 8855446078252865290324) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 7010555475006696325162) (lf 123709085573325) (lf 123709085573325)) (lf 3326217)) (node (node (lf 12147925139) (lf 1053934678895558696) (lf 12147925139) (lf 12147925139)) (node (lf 12550824099) (lf 7969786148149640167432) (lf 12550824099) (lf 12550824099)) (lf 15101272279) (lf 3350935)) (node (node (lf 10537312397) (lf 8412724202890844700724) (lf 10537312397) (lf 10537312397)) (node (lf 140200551866543) (lf 8781505939988143390732) (lf 140200551866543) (lf 140200551866543)) (lf 1892455) (lf 3441023))) (node (node (node (lf 10000375941) (lf 1008922873824018516) (lf 10000375941) (lf 10000375941)) (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (node (lf 8043708269824413548682) (lf 7674728328156437577760) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023651)) (node (node (lf 1695883) (lf 8634031075386093895708) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 9371999954911015813216) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 7969930285327948841008) (lf 14698586323) (lf 14698586323)) (lf 3326231)) (node (node (lf 10256777044239291965446) (lf 8264952087519248678956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93696104730988573316399126) (lf 7969930263337716285448) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 794709) (lf 3211601)) (node (node (lf 12819095703) (lf 139650191573046) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 7305631310497920057364) (lf 15235326147) (lf 15235326147)) (lf 131407143526567) (lf 1035920282332479528))) (node (node (node (lf 9740061023700435124228) (lf 1080990363466727526) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 1008926169741606984) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713499443340) (lf 7969786163542802956324) (lf 112713499443340) (lf 112713499443340)) (lf 2023639)) (node (node (lf 3288604689) (lf 7895981175048344272936) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 6051207670890045292552) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 8781623064364780814404) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326247)) (node (node (lf 14563860617) (lf 8265060173910305767468) (lf 14563860617) (lf 14563860617)) (node (lf 34638576050203) (lf 6272568601973985820684) (lf 34638576050203) (lf 34638576050203)) (lf 1144037465285902494) (lf 3539301)) (node (node (lf 2885984291) (lf 119859250413626) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 6494001593950499291158) (lf 125908377247941) (lf 125908377247941)) (lf 1630363545429098570) (lf 1035927978913873974)))) (node (node (node (node (lf 1138821) (lf 15033171979) (lf 1138821) (lf 1138821)) (node (lf 99517145063587) (lf 117661971955796) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035941177349128326) (lf 6125039693076896153626) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192090855)) (node (node (lf 81000833945388945089052676) (lf 8855256896282189807644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 8855446073854818779212) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412361) (lf 7305766428382346068006) (lf 53331750412361) (lf 53331750412361)) (lf 3187075)) (node (node (lf 12013707411) (lf 117659019165736) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 7969732104954111623176) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 135804116066455) (lf 3211577)) (node (node (lf 8043618171440365453450) (lf 139650057355316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 7010510422517748121612) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 3391859))) (node (node (node (lf 1409359877) (lf 123154362794056) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 126458467762266) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 7231979445490303877146) (lf 58829979623499) (lf 58829979623499)) (lf 9372022478413690945710)) (node (node (lf 385035) (lf 1008892084880998428) (lf 385035) (lf 385035)) (node (lf 1351104630041640972) (lf 9371972926716181774420) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085556881) (lf 8781505956480817807402) (lf 123709085556881) (lf 123709085556881)) (lf 3162383)) (node (node (lf 12147990677) (lf 8412670153098246389800) (lf 12147990677) (lf 12147990677)) (node (lf 3557072917) (lf 7674701293364533772296) (lf 3557072917) (lf 3557072917)) (lf 1777877) (lf 3211591)) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (node (lf 1144019321196298414) (lf 7969930265536739541004) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 13208400242012121219110) (lf 9060286475))) (node (node (node (lf 13221666949) (lf 1053958870097805396) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 954875276826345544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 6494001601647080685604) (lf 1679437) (lf 1679437)) (lf 1859763)) (node (node (lf 1433759) (lf 8265123215508996046876) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 9371981942711529554020) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 7969876249829001691198) (lf 14430134467) (lf 14430134467)) (lf 3178785)) (node (node (lf 14429642899) (lf 116559775957036) (lf 14429642899) (lf 14429642899)) (node (lf 105015642742935) (lf 6051198665889813790732) (lf 105015642742935) (lf 105015642742935)) (lf 696349) (lf 3408215)) (node (node (lf 1297054836638056464) (lf 8855355989767643299894) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161633475) (lf 7010510426915794632724) (lf 14161633475) (lf 14161633475)) (lf 131407143297191) (lf 94567328710700))) (node (node (node (lf 9740205152083120300038) (lf 92369446043676) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 92919941079177) (lf 1144037459110920264) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465223) (lf 8781505953182282924068) (lf 5436465223) (lf 5436465223)) (lf 17114783927)) (node (node (lf 10805715085) (lf 810740296735686696) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 7674521149379438624776) (lf 1450033) (lf 1450033)) (node (lf 48934106587159) (lf 8781623065464292442182) (lf 48934106587159) (lf 48934106587159)) (lf 3260715)) (node (node (lf 87970997764232) (lf 8412724198492798189612) (lf 87970997764232) (lf 87970997764232)) (node (lf 12819325107) (lf 6272586616372495335436) (lf 12819325107) (lf 12819325107)) (lf 1843297) (lf 3457383)) (node (node (lf 11476967587) (lf 131953878499386) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 8781397859094644441110) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407411765419) (lf 102263910105146))))) (node (node (node (node (node (lf 155653) (lf 1105992) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 14630469704) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 7674701301061115166742) (lf 47833655337027) (lf 47833655337027)) (lf 129207784521898)) (node (node (lf 106507) (lf 8412471988117571960860) (lf 106507) (lf 106507)) (node (lf 97318121808009) (lf 1144042956669141064) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448523) (lf 7674737337554715590692) (lf 14027448523) (lf 14027448523)) (lf 2015448)) (node (node (lf 14026940553) (lf 100066832859176) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 7674539163777948139528) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 119311441748167) (lf 3178801)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (node (lf 12550758555) (lf 8781343810401557757964) (lf 12550758555) (lf 12550758555)) (lf 15101206689) (lf 3162479))) (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 128657088397396) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166964805) (lf 7453223280784909303834) (lf 48933166964805) (lf 48933166964805)) (lf 132507192058031)) (node (node (lf 112710479093893) (lf 10469572636) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 9371909876321398472788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192781) (lf 7674728331454972461094) (lf 62128917192781) (lf 62128917192781)) (lf 3482023)) (node (node (lf 14161240211) (lf 128654135607336) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 7305658325498614562824) (lf 12282405043) (lf 12282405043)) (lf 53332287348809) (lf 3440955)) (node (node (lf 15944730714125) (lf 8265060178308352278580) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719070832541742) (lf 7010555458514021908492) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 195719848542244) (lf 3449251))) (node (node (node (lf 2483200005) (lf 131950455947336) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 128657893703776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 7969930273233320935450) (lf 113813212455107) (lf 113813212455107)) (lf 202317723467824)) (node (node (lf 1187979) (lf 8855355975473992138780) (lf 1187979) (lf 1187979)) (node (lf 11879686309) (lf 9371999948313946046548) (lf 11879686309) (lf 11879686309)) (node (lf 1080978823360118928) (lf 8781505959779352690736) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326223)) (node (node (lf 117110136283269) (lf 8855446054063609479208) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148056213) (lf 7969876220142187741192) (lf 12148056213) (lf 12148056213)) (lf 14698569883) (lf 3457353)) (node (node (lf 10805829787) (lf 117659958689846) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 6272586620770541846548) (lf 1597507) (lf 1597507)) (lf 16577847527) (lf 11274616843))) (node (node (node (lf 319495) (lf 1026940571136852058) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 1008922871206674504) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 7010528450110397169700) (lf 114912724082885) (lf 114912724082885)) (lf 8523800663)) (node (node (lf 1140957193) (lf 8855446047466539712540) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 5682227753418909384712) (lf 11879702699) (lf 11879702699)) (node (lf 5704933445) (lf 7969930293024530235454) (lf 5704933445) (lf 5704933445)) (lf 3195173)) (node (node (lf 118209782145171) (lf 128654404042796) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 7231790286609372577804) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101288607) (lf 3318163)) (node (node (lf 10805813393) (lf 8486466144289054965814) (lf 10805813393) (lf 10805813393)) (node (lf 46734412161093) (lf 7674755343157132083220) (lf 46734412161093) (lf 46734412161093)) (lf 1892521) (lf 12214255627)))) (node (node (node (node (lf 286731) (lf 14227767307) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 16107044936) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 7674728322658879438870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826572574827)) (node (node (lf 1155211) (lf 98966515908636) (lf 1155211) (lf 1155211)) (node (lf 792726454291169416) (lf 8265096220299510841420) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893198023) (lf 7010555472807673069606) (lf 13893198023) (lf 13893198023)) (lf 210015244697662)) (node (node (lf 7674638256168252833928) (lf 8633895973994342301736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 7674566185375712411656) (lf 132503030833297) (lf 132503030833297)) (lf 119311441649815) (lf 3309873)) (node (node (lf 85232590957989897410068490) (lf 117659824472116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532085) (lf 7231844329804901122060) (lf 1532085) (lf 1532085)) (lf 7181475939) (lf 3342703))) (node (node (node (lf 1597579) (lf 16107044875) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 123159664394326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964745) (lf 7231889373497756303386) (lf 48933166964745) (lf 48933166964745)) (lf 131407411994799)) (node (node (lf 7527046280383705464964) (lf 123155772080156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 8412724220483030745172) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553901283135817486237712) (lf 7969885243834116915238) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3227913)) (node (node (lf 10182836931262867980292) (lf 954855485617012776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 7231916385199915925512) (lf 12550856883) (lf 12550856883)) (lf 14564384981) (lf 3244351)) (node (node (lf 88521223348365) (lf 7896161325630509187124) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 7231979437793722482700) (lf 105015911309487) (lf 105015911309487)) (lf 15369789605) (lf 3359103))) (node (node (node (lf 10000343173) (lf 1008918476045942860) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 131956697071716) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206375243971) (lf 7305766425083811184672) (lf 129206375243971) (lf 129206375243971)) (lf 132507124760752)) (node (node (lf 1695889) (lf 8265096193911231774748) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 8855473106447699329120) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 7674737344151785357360) (lf 5839167571) (lf 5839167571)) (lf 3227927)) (node (node (lf 10256632915856606773254) (lf 9372026945722454507560) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309015) (lf 7969885227341442498568) (lf 4228309015) (lf 4228309015)) (lf 745557) (lf 3244363)) (node (node (lf 10671579287) (lf 126456051843126) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 6051252713483388846100) (lf 13356277955) (lf 13356277955)) (lf 16577781927) (lf 963862688294420520))) (node (node (node (lf 1368199) (lf 1080987064931844192) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 1080980466318344264) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968260804) (lf 7231916400593078714404) (lf 114362968260804) (lf 114362968260804)) (lf 7986667575)) (node (node (lf 2214731785) (lf 94569274638376) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 7969624018563054534664) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 8781541999571487998020) (lf 119311307415701) (lf 119311307415701)) (lf 3227943)) (node (node (lf 14563860629) (lf 963864884029227052) (lf 14563860629) (lf 14563860629)) (node (lf 3691421737) (lf 7969660049559096819724) (lf 3691421737) (lf 3691421737)) (lf 17114554527) (lf 3424613)) (node (node (lf 1008894837821505680) (lf 12482838586) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 6272631657866327261206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131956832239784) (lf 963870384875814966)))) (node (node (node (node (lf 548899) (lf 14630469643) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 123158993305676) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 7969930271034297679894) (lf 118211393151171) (lf 118211393151171)) (lf 69826438324303)) (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 9371900864724097204300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 7969786164642314584102) (lf 16040714439) (lf 16040714439)) (lf 17114718399)) (node (node (lf 1812127763) (lf 11274879016) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 7231862342004387381256) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16577650887) (lf 3424567)) (node (node (lf 6862900449933387776138) (lf 126455917625396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1482909) (lf 7010501415318493364236) (lf 1482909) (lf 1482909)) (lf 15772475619) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 112159514787912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 7969759136447480545306) (lf 48933703852041) (lf 48933703852041)) (lf 8855513644349823500462)) (node (node (lf 385041) (lf 918820090991411228) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 9371954912317672259668) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 7305703380186586021930) (lf 132505178595533) (lf 132505178595533)) (lf 3178765)) (node (node (lf 14295408787) (lf 7822338313941447966760) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 8781442887394336833544) (lf 12550824083) (lf 12550824083)) (lf 1777879) (lf 3547567)) (node (node (lf 720662262378037388) (lf 8486511179185817124916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551833775) (lf 7305793435686459179020) (lf 140200551833775) (lf 140200551833775)) (lf 61029808365607) (lf 3473791))) (node (node (node (lf 11074117765) (lf 1008922874092453972) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 139653412798566) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634004080183119200394) (lf 7969876233336327274528) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023635)) (node (node (lf 1302663) (lf 8855392004271011168284) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 9372026976508780085344) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 8781623053369664536624) (lf 14295916739) (lf 14295916739)) (lf 3195163)) (node (node (lf 84023517546408279781031942) (lf 100067101294636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 5534689831825006821388) (lf 105015642841255) (lf 105015642841255)) (lf 794701) (lf 3244369)) (node (node (lf 1302679) (lf 954863182198407222) (lf 1302679) (lf 1302679)) (node (lf 13624729795) (lf 7969714097152671875092) (lf 13624729795) (lf 13624729795)) (lf 127008828350631) (lf 1035920282600914984))) (node (node (node (lf 9740205138888510980100) (lf 6346436651858344083484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2751766537) (lf 1035951066443415624) (lf 2751766537) (lf 2751766537)) (node (lf 114362968211596) (lf 7231979450987862016036) (lf 114362968211596) (lf 114362968211596)) (lf 2023607)) (node (node (lf 5436088337) (lf 8264916056523206393896) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 6124994647185017716744) (lf 16040452263) (lf 16040452263)) (node (lf 117112082825364) (lf 7969903275824812474438) (lf 117112082825364) (lf 117112082825364)) (lf 3162411)) (node (node (lf 10805747849) (lf 7896161321232462676012) (lf 10805747849) (lf 10805747849)) (node (lf 1414164371814629418) (lf 6493929530858903093260) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1144037465285836958) (lf 3359079)) (node (node (lf 2886000675) (lf 123157785346106) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 7305658333195195957270) (lf 117111747289221) (lf 117111747289221)) (lf 1630363545429098538) (lf 1080963975187660854)))) (node (node (node (node (lf 1204357) (lf 15033524320) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 119860995244116) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575395639430) (lf 6272613645666841002010) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140203907735787)) (node (node (lf 81000834017446539126980612) (lf 9371765730346996776988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 9371954907919625748556) (lf 102816082649251) (lf 102816082649251)) (node (lf 62127843434569) (lf 7674701309857208188966) (lf 62127843434569) (lf 62127843434569)) (lf 3195139)) (node (node (lf 10403111059) (lf 119858042454056) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8781388844198808289288) (lf 1466419) (lf 1466419)) (lf 9076770979996205891734) (lf 3277113)) (node (node (lf 8043618172539877081226) (lf 954862082686779444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148511) (lf 7969741114352389636108) (lf 34638576148511) (lf 34638576148511)) (lf 15772442787) (lf 3424627))) (node (node (node (lf 2483101701) (lf 125353386082376) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 131956025983066) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 7305766421785276301338) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1974385)) (node (node (lf 385055) (lf 7822338307344378200092) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 8634112170965712289876) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 7969885246033140170794) (lf 132505178579089) (lf 132505178579089)) (lf 3211535)) (node (node (lf 14295474325) (lf 8855392010868080934952) (lf 14295474325) (lf 14295474325)) (node (lf 1387137825643986964) (lf 7969849198544423469064) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1843417) (lf 3227975)) (node (node (lf 4228128799) (lf 8633913996089433210934) (lf 4228128799) (lf 4228128799)) (node (lf 1144019321196298398) (lf 8781623033578455236620) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 13208400238163494748198) (lf 10469212171))) (node (node (node (lf 13221798021) (lf 1080980467862077524) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 1008918473160097864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388921925) (lf 7010510435711887654948) (lf 44535388921925) (lf 44535388921925)) (lf 1728691)) (node (node (lf 1695903) (lf 8412697168098940895260) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 8855491123045232099428) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 8781532989073698357310) (lf 14430134419) (lf 14430134419)) (lf 3211553)) (node (node (lf 12282224791) (lf 119858310889516) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 6124985642184786214924) (lf 135802505322663) (lf 135802505322663)) (lf 630813) (lf 3424599)) (node (node (lf 10625756950164884652048) (lf 9371864823832450269238) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 7969849205141493235732) (lf 15235375299) (lf 15235375299)) (lf 135805189808295) (lf 963864887586111532))) (node (node (node (lf 11342520453) (lf 756690504137375772) (lf 11342520453) (lf 11342520453)) (node (lf 11342766245) (lf 1053968763756265544) (lf 11342766245) (lf 11342766245)) (node (lf 7449747535) (lf 7305793448880598712356) (lf 7449747535) (lf 7449747535)) (lf 16577781975)) (node (node (lf 11879456909) (lf 7527082322370501181480) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 7969669054559328321544) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 8781623070961850581072) (lf 48934106488855) (lf 48934106488855)) (lf 3309867)) (node (node (lf 118757994446996) (lf 8486511174787770613804) (lf 118757994446996) (lf 118757994446996)) (node (lf 12819325099) (lf 7231817308207136849932) (lf 12819325099) (lf 12819325099)) (lf 6510223393) (lf 3539303)) (node (node (lf 12013838499) (lf 954865381221662778) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 6494019608349008805910) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 129207851638955) (lf 954865381221548043))))) (node (node (node (node (node (lf 286725) (lf 589835) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 15033172040) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 7969849206241004863510) (lf 56630151028807) (lf 56630151028807)) (lf 1071985919098699946)) (node (node (lf 221195) (lf 94568469331996) (lf 221195) (lf 221195)) (node (lf 11879653541) (lf 1144046255204073544) (lf 11879653541) (lf 11879653541)) (node (lf 14027448519) (lf 7969885242734605287460) (lf 14027448519) (lf 14027448519)) (lf 2089087)) (node (node (lf 11879587985) (lf 819747495990444072) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 7969687068957837836296) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 14564384967) (lf 3211569)) (node (node (lf 50031738724379) (lf 12080185396) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 6051252709085342334988) (lf 105015911276699) (lf 105015911276699)) (lf 123709622460577) (lf 3244399))) (node (node (node (lf 1597575) (lf 15435874315) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 131955623329876) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 6272640667264605274138) (lf 40136939708425) (lf 40136939708425)) (lf 140203907735759)) (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633859947400709554314) (lf 8265123246295321624660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192777) (lf 7969876236634862157862) (lf 62128917192777) (lf 62128917192777)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 131952670539816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 7674593206973476683784) (lf 12550840499) (lf 12550840499)) (lf 53332287332425) (lf 3473723)) (node (node (lf 18143888187405) (lf 8412634130898297126964) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732696719070832541726) (lf 7305703363693911605260) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 1603336999258325028) (lf 3187075))) (node (node (node (lf 4630683653) (lf 954875280248963148) (lf 4630683653) (lf 4630683653)) (node (lf 96218610196643) (lf 131956428636256) (lf 96218610196643) (lf 96218610196643)) (node (lf 120410416455883) (lf 7010510433512864399392) (lf 120410416455883) (lf 120410416455883)) (lf 16175194321)) (node (node (lf 1187975) (lf 9371864809538799108124) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 9372026969911710318676) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670224) (lf 7305793455477668479024) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3195157)) (node (node (lf 7822230220957683957892) (lf 8634112146776456478760) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517749035156) (lf 8781532959386884407304) (lf 99517749035156) (lf 99517749035156)) (lf 14698504347) (lf 3490121)) (node (node (lf 10805829783) (lf 119858981978166) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 7231817312605183361044) (lf 4765294659) (lf 4765294659)) (lf 16040911047) (lf 92368037019688))) (node (node (node (lf 581639) (lf 1026943869403299936) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 1026937269984591944) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 7305676355290286866468) (lf 114912724082829) (lf 114912724082829)) (lf 8523800631)) (node (node (lf 2214731789) (lf 8634112140179386712092) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 5903588682303826657288) (lf 11879702695) (lf 11879702695)) (node (lf 5704933397) (lf 8781623061066245931070) (lf 5704933397) (lf 5704933397)) (lf 3227941)) (node (node (lf 7896026205551422750854) (lf 131952938975276) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974220161174) (lf 7305577262904345001996) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 17114554583) (lf 3514795)) (node (node (lf 15100813469) (lf 9371909859828724056118) (lf 15100813469) (lf 15100813469)) (node (lf 55530505183301) (lf 7969930269934786052116) (lf 55530505183301) (lf 55530505183301)) (lf 1974501) (lf 12214951990)))) (node (node (node (node (lf 548875) (lf 14228217940) (lf 548875) (lf 548875)) (node (lf 29140078370853) (lf 17046683720) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 7674737329858134196246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 69826572574823)) (node (node (lf 1269899) (lf 7527082315773431414812) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8412670172889455689804) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 7231916401692590342182) (lf 1695947) (lf 1695947)) (lf 17114783983)) (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 7969714090555602108424) (lf 132503030800529) (lf 132503030800529)) (lf 14430134471) (lf 3391797)) (node (node (lf 120407060603027) (lf 119858847760436) (lf 120407060603027) (lf 120407060603027)) (node (lf 1532077) (lf 7305631306099873546252) (lf 1532077) (lf 1532077)) (lf 7181492323) (lf 3375473))) (node (node (node (lf 1335443) (lf 17046683659) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 125358687682646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 7305676349792728727578) (lf 48933703852101) (lf 48933703852101)) (lf 140203773485231)) (node (node (lf 7527046286980976582794) (lf 126454307012636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 8486511196778003169364) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298487312) (lf 7969930279830390702118) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3260681)) (node (node (lf 10182981046450943836164) (lf 1008898681950765096) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 7305703361494888349704) (lf 12282388643) (lf 12282388643)) (lf 14564384981) (lf 3277119)) (node (node (lf 10805813397) (lf 8265096207105371308084) (lf 10805813397) (lf 10805813397)) (node (lf 105015911309471) (lf 7305766414088694906892) (lf 105015911309471) (lf 105015911309471)) (lf 15369543845) (lf 3383707))) (node (node (node (lf 11074084997) (lf 1026932874287022156) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 139653278580836) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314784459) (lf 7969849211738563002400) (lf 129207314784459) (lf 129207314784459)) (lf 811059)) (node (node (lf 1302667) (lf 8412670146501176623132) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 9371981940512506298464) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 7969885249331675054128) (lf 6107619411) (lf 6107619411)) (lf 3277079)) (node (node (lf 10256777031044682629126) (lf 98967589650476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3691307031) (lf 8781541966586139164680) (lf 3691307031) (lf 3691307031)) (lf 745549) (lf 3342667)) (node (node (lf 12819095707) (lf 128655075131446) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 6125039689778361270292) (lf 13624713411) (lf 13624713411)) (lf 15503777959) (lf 1008898684568207400))) (node (node (node (lf 1630343) (lf 1035953267681312868) (lf 1630343) (lf 1630343)) (node (lf 2751782921) (lf 1144030862041055304) (lf 2751782921) (lf 2751782921)) (node (lf 936861435992506508) (lf 7305703376888051138596) (lf 936861435992506508) (lf 936861435992506508)) (lf 2089207)) (node (node (lf 3288473609) (lf 774711499716657192) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 5682263782215928414216) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708356) (lf 7969930296323065118788) (lf 118761551708356) (lf 118761551708356)) (lf 3260711)) (node (node (lf 10805764233) (lf 1008900880974020652) (lf 10805764233) (lf 10805764233)) (node (lf 20938407976) (lf 8781316788803793485836) (lf 20938407976) (lf 20938407976)) (lf 1144037465285902542) (lf 3457381)) (node (node (lf 1335331) (lf 116560715481146) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 6493992586751244533782) (lf 117111747289283) (lf 117111747289283)) (lf 1925227) (lf 1008906381149601846)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630871130) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 126457528238156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 8781587010278994346006) (lf 127008023044291) (lf 127008023044291)) (lf 110620845065368920025317422)) (node (node (lf 42334217805837) (lf 7896026204447548293148) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 8265123241897275113548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958095) (lf 8781442903887011250214) (lf 1958095) (lf 1958095)) (lf 140204243271870)) (node (node (lf 10134659219) (lf 112161460944936) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 7305649318299359805448) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14430036119) (lf 3522871)) (node (node (lf 8043492070650799079562) (lf 128654940913716) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1417373) (lf 7305649320498383061004) (lf 1417373) (lf 1417373)) (lf 15504007363) (lf 3482023))) (node (node (node (lf 1089541) (lf 116557292929096) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 123159932829786) (lf 56628003282983) (lf 56628003282983)) (node (lf 12101460473106039095364) (lf 8781415875692177211418) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 9372026984762365821102)) (node (node (lf 647185) (lf 954848888547246108) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 8486529211176512684116) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 7969786166841337839658) (lf 132506252353743) (lf 132506252353743)) (lf 3195149)) (node (node (lf 117110136283283) (lf 8412634124301227360296) (lf 117110136283283) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 7231979435594699227144) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101272277) (lf 3227973)) (node (node (lf 1302559) (lf 8486529193584326639668) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 7674737324360576057356) (lf 140200551833759) (lf 140200551833759)) (lf 61029808136231) (lf 3506559))) (node (node (node (lf 13221601413) (lf 1026937272333533268) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 139653681234026) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456714) (lf 7674737335355692335136) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023603)) (node (node (lf 1433735) (lf 9371900838335818137628) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 8634112179761805312100) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 7305793463174249873470) (lf 14295916691) (lf 14295916691)) (lf 3277083)) (node (node (lf 10671546515) (lf 102266124582956) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 5682263784414951669772) (lf 105015642841239) (lf 105015642841239)) (lf 794653) (lf 3342673)) (node (node (lf 1564831) (lf 8412634131997808754742) (lf 1564831) (lf 1564831)) (node (lf 14161600707) (lf 7305649324896429572116) (lf 14161600707) (lf 14161600707)) (lf 135805726941383) (lf 1053934681110429736))) (node (node (node (lf 79791760605864921497911300) (lf 6641584557038233780252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670217) (lf 1053965465221333064) (lf 3288670217) (lf 3288670217)) (node (lf 1695823) (lf 7305766427282834440228) (lf 1695823) (lf 1695823)) (lf 17114783975)) (node (node (lf 5436219409) (lf 8633850937998068514856) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 6493929528659879837704) (lf 16040583343) (lf 16040583343)) (node (lf 118761551593620) (lf 7969930297422576746566) (lf 118761551593620) (lf 118761551593620)) (lf 3195179)) (node (node (lf 14563844233) (lf 8265096202707324796972) (lf 14563844233) (lf 14563844233)) (node (lf 1414164371814629402) (lf 6051225687487578062860) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1144037465017401502) (lf 3408231)) (node (node (lf 6644129827) (lf 125356808634426) (lf 6644129827) (lf 6644129827)) (node (lf 125907840311429) (lf 7674593214670058078230) (lf 125907840311429) (lf 125907840311429)) (lf 131407411962059) (lf 12482723851)))) (node (node (node (node (lf 1335429) (lf 15301927012) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 123159530176596) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575865442438) (lf 7231844337501482516506) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507192090831)) (node (node (lf 112709673787525) (lf 102265050841116) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204361715875) (lf 8486529206778466173004) (lf 129204361715875) (lf 129204361715875)) (node (lf 62128917192783) (lf 7969849215037097885734) (lf 62128917192783) (lf 62128917192783)) (lf 3252619)) (node (node (lf 12013723795) (lf 123156577386536) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 6494001586253917896712) (lf 3691421747) (lf 3691421747)) (lf 1777753) (lf 3309881)) (node (node (lf 1286173) (lf 963869282075738164) (lf 1286173) (lf 1286173)) (node (lf 69823216705591) (lf 7305676342096147333132) (lf 69823216705591) (lf 69823216705591)) (lf 8634112179769926238370) (lf 3473779))) (node (node (node (lf 4630585349) (lf 126452897726536) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 139652607492186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 7969849208440028119066) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856716849)) (node (node (lf 647199) (lf 8265060165114212745244) (lf 647199) (lf 647199)) (node (lf 11879686315) (lf 8855473099850629562452) (lf 11879686315) (lf 11879686315)) (node (lf 132506252353681) (lf 7969930282029413957674) (lf 132506252353681) (lf 132506252353681)) (lf 3244303)) (node (node (lf 12147925125) (lf 8265105207707556298792) (lf 12147925125) (lf 12147925125)) (node (lf 12148170917) (lf 8781505937789120135176) (lf 12148170917) (lf 12148170917)) (lf 1794139) (lf 3260743)) (node (node (lf 2080595991) (lf 12214403126) (lf 2080595991) (lf 2080595991)) (node (lf 1144019321196232862) (lf 6051207677487115059220) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 16040911075) (lf 10470121500))) (node (node (node (lf 7231862348606289805445) (lf 1008923973335646294) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707362447494) (lf 1035940071326974024) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388921869) (lf 7305658340891777351716) (lf 44535388921869) (lf 44535388921869)) (lf 135255098540210)) (node (node (lf 1695919) (lf 8412724189696705167388) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 9371999957110039068772) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 7674737351848366751806) (lf 14698569923) (lf 14698569923)) (lf 3244321)) (node (node (lf 14429708439) (lf 123156845821996) (lf 14429708439) (lf 14429708439)) (node (lf 135802505322647) (lf 6272559594774731063308) (lf 135802505322647) (lf 135802505322647)) (lf 15101288663) (lf 3473751)) (node (node (lf 1297089471455674384) (lf 7896161326730020814902) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8338874188302428700867) (lf 8781505944386189901844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870067985174806694) (lf 12080701492))) (node (node (node (lf 11342585993) (lf 7822176177757792567324) (lf 11342585993) (lf 11342585993)) (node (lf 97318121824393) (lf 1080990361923141704) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302214727) (lf 7674728330355460833316) (lf 5302214727) (lf 5302214727)) (lf 16577781943)) (node (node (lf 14026940557) (lf 7822230227550390878248) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 8781325793804024987656) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12618104419557713788998) (lf 3326251)) (node (node (lf 118757323341960) (lf 100067638165556) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819325083) (lf 7305604284502109274124) (lf 12819325083) (lf 12819325083)) (lf 53332287299617) (lf 3359083)) (node (node (lf 15235063971) (lf 8265096210403906191418) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 7010555464011580047382) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 130857656139978) (lf 963872580610506763))))) (node (node (node (node (node (lf 548869) (lf 13690830859) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 15301640264) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 8781505945485701529622) (lf 56630687899719) (lf 56630687899719)) (lf 1957999)) (node (node (lf 352267) (lf 8486276978811053899804) (lf 352267) (lf 352267)) (node (lf 11342749833) (lf 7896161338824648720460) (lf 11342749833) (lf 11342749833)) (node (lf 1712335) (lf 7969930278730879074340) (lf 1712335) (lf 1712335)) (lf 210015244697710)) (node (node (lf 14027071633) (lf 8412535045109425029160) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 7231844327605877866504) (lf 132503030849709) (lf 132503030849709)) (lf 14564384919) (lf 3244337)) (node (node (lf 50031738740763) (lf 112162266251316) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 6125039685380314759180) (lf 105015911211163) (lf 105015911211163)) (lf 123709555343520) (lf 3285391))) (node (node (node (lf 1204363) (lf 16107044871) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 139652204838996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852103) (lf 7453232287984164061210) (lf 48933703852103) (lf 48933703852103)) (lf 140203907735727)) (node (node (lf 6346382602072256233604) (lf 117658213859356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695816810634) (lf 8412697198885266473044) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843385361) (lf 8781532975879558823974) (lf 62127843385361) (lf 62127843385361)) (lf 3178761)) (node (node (lf 1220629) (lf 139649252048936) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 7969741112153366380552) (lf 12148170915) (lf 12148170915)) (lf 1549291054346960968) (lf 3522875)) (node (node (lf 10805813403) (lf 8486421107193269551156) (lf 10805813403) (lf 10805813403)) (node (lf 11732696719070564040734) (lf 7674638245168773726220) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 195719848296484) (lf 3219847))) (node (node (node (lf 4630814725) (lf 954875280517398604) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707747) (lf 139653010145376) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206509478091) (lf 7969741125347505913888) (lf 129206509478091) (lf 129206509478091)) (lf 16175194289)) (node (node (lf 1302673) (lf 7896161312436369653788) (lf 1302673) (lf 1302673)) (node (lf 11879686285) (lf 9371972933313251541088) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069898653840) (lf 7674728336952530599984) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3162391)) (node (node (lf 1237015) (lf 8855473075661373751336) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 7453376393276635529224) (lf 1499191) (lf 1499191)) (lf 120410617757850) (lf 3162443)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 7305604288900155785236) (lf 5033730115) (lf 5033730115)) (lf 16040911015) (lf 92368305455144))) (node (node (node (lf 1122439) (lf 1026943869671735392) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 1035944469373550664) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 7969759141945038684196) (lf 112713566560397) (lf 112713566560397)) (lf 7986798679)) (node (node (lf 3288473613) (lf 8855491083462813499420) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 7305541231908302716936) (lf 12819243183) (lf 12819243183)) (node (lf 5973385285) (lf 7674737355146901635140) (lf 5973385285) (lf 5973385285)) (lf 3162407)) (node (node (lf 10805764245) (lf 139649520484396) (lf 10805764245) (lf 10805764245)) (node (lf 1107986125593821334) (lf 7453151215494289850380) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14698602655) (lf 3375461)) (node (node (lf 123705863938193) (lf 8486529194683838267446) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 7010483406417541988374) (lf 55531042054213) (lf 55531042054213)) (lf 1876137) (lf 100064618414134)))) (node (node (node (node (lf 286739) (lf 14362402902) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 116561923440716) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 7969885235038023893014) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 69826572574767)) (node (node (lf 1400971) (lf 8264952078723155656732) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 8486457149184428113996) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 7305703377987562766374) (lf 16040714443) (lf 16040714443)) (lf 140204310388927)) (node (node (lf 1543675923) (lf 8264979106917989695528) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 6125057697579801018376) (lf 797232803100295312) (lf 797232803100295312)) (lf 14430134423) (lf 3473717)) (node (node (lf 120409073901723) (lf 123157382692916) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532061) (lf 7969714092754625363980) (lf 1532061) (lf 1532061)) (lf 15772459235) (lf 3408241))) (node (node (node (lf 1597587) (lf 112155286896647) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 7453250302382673575962) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017742)) (node (node (lf 7527046286980775231620) (lf 131951865233436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 8634085149367948017748) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298454544) (lf 8781587019075087368230) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293449)) (node (node (lf 10182981059645083369476) (lf 1026913080728682536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388627) (lf 7674638242969750470664) (lf 12282388627) (lf 12282388627)) (lf 15101272279) (lf 3309887)) (node (node (lf 10805813389) (lf 8486457135990288580660) (lf 10805813389) (lf 10805813389)) (node (lf 140200551866551) (lf 7969849200743446724620) (lf 140200551866551) (lf 140200551866551)) (lf 125909249589412) (lf 3408255))) (node (node (node (lf 13221568645) (lf 963886877550231636) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 128658296356966) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768067) (lf 7305793446681575456800) (lf 129207314768067) (lf 129207314768067)) (lf 1666396739890462770)) (node (node (lf 1433739) (lf 8486457122796149047324) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 8855491120846208843872) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 8781541988576371720240) (lf 14430150867) (lf 14430150867)) (lf 3293463)) (node (node (lf 10256777044238822162438) (lf 7822230229749414133804) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307581975) (lf 7969903241739952013320) (lf 34638307581975) (lf 34638307581975)) (lf 745501) (lf 3178833)) (node (node (lf 1302683) (lf 131953610063926) (lf 1302683) (lf 1302683)) (node (lf 14161584323) (lf 7231844334202947633172) (lf 14161584323) (lf 14161584323)) (lf 131407143526599) (lf 1026913083077722152))) (node (node (node (lf 1122313) (lf 1080989263955099748) (lf 1122313) (lf 1122313)) (node (lf 3288670245) (lf 1008923970718318664) (lf 3288670245) (lf 3288670245)) (node (lf 114362968260748) (lf 7674638258362913259556) (lf 114362968260748) (lf 114362968260748)) (lf 2023655)) (node (node (lf 5435957257) (lf 7822194198753371848744) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 5903624711100845686792) (lf 16040452267) (lf 16040452267)) (node (lf 118761551708308) (lf 8781587035567761784900) (lf 118761551708308) (lf 118761551708308)) (lf 3309863)) (node (node (lf 14563942551) (lf 7822338316140471222316) (lf 14563942551) (lf 14563942551)) (node (lf 1531963) (lf 6051207673089068548108) (lf 1531963) (lf 1531963)) (lf 1008926177661403294) (lf 3506533)) (node (node (lf 2617548835) (lf 117660227125306) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 7010501420816051503126) (lf 125907840311491) (lf 125907840311491)) (lf 61030076604459) (lf 1026920779659116598)))) (node (node (node (node (lf 1106053) (lf 15033491552) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 139651667968076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 963883583311200390) (lf 6051252716781923729434) (lf 963883583311200390) (lf 963883583311200390)) (lf 110621361578709332299202606)) (node (node (lf 80999653353768227677749252) (lf 8486322014807327686684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 8486511192379956658252) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 7231979452087373643814) (lf 1712209) (lf 1712209)) (lf 3162371)) (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 7674584199774221926408) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 16577650839) (lf 3178809)) (node (node (lf 8043618172539944263818) (lf 131953475846196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102266662387868) (lf 7969732107153134878732) (lf 102266662387868) (lf 102266662387868)) (lf 15504007331) (lf 3359091))) (node (node (node (lf 872488965) (lf 119856096297032) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 125358956118106) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 7453277323980437848090) (lf 1663051) (lf 1663051)) (lf 9372026984762097385646)) (node (node (lf 253963) (lf 981870486714122268) (lf 253963) (lf 253963)) (node (lf 1351106279510458404) (lf 8855464092651374805076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353741) (lf 7969849217236121141290) (lf 132506252353741) (lf 132506252353741)) (lf 3244301)) (node (node (lf 10537312389) (lf 8265096200508301541416) (lf 10537312389) (lf 10537312389)) (node (lf 1482805) (lf 7305766411889671651336) (lf 1482805) (lf 1482805)) (lf 15101272277) (lf 3162439)) (node (node (lf 2214846491) (lf 8855473082258443518004) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 7969885229540465754124) (lf 860289795624386718) (lf 860289795624386718)) (lf 13208400242012121219142) (lf 3539327))) (node (node (node (lf 11074183301) (lf 1035944471588290644) (lf 11074183301) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 139654083887216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058124478159274122) (lf 7969885240535582031904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1859795)) (node (node (lf 1695879) (lf 8265105201110486532124) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 8855473108646722584676) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 7674728344649111994430) (lf 14698602707) (lf 14698602707)) (lf 3293467)) (node (node (lf 12282159251) (lf 11543314476) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 5903624713299868942348) (lf 100617327796375) (lf 100617327796375)) (lf 696397) (lf 3359063)) (node (node (lf 1318945) (lf 8486421108292781178934) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 7969732111551181389844) (lf 15235342531) (lf 15235342531)) (lf 135805726941351) (lf 11543085067))) (node (node (node (lf 9740205152082650513412) (lf 6715371533333206204444) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318121824421) (lf 1080987063388209224) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465227) (lf 7969849213937586257956) (lf 5436465227) (lf 5436465227)) (lf 17114783959)) (node (node (lf 9731940489) (lf 98967321215016) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 7305586267904576503816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 8781587036667273412678) (lf 1761367) (lf 1761367)) (lf 3244331)) (node (node (lf 14563942537) (lf 8486457131592242069548) (lf 14563942537) (lf 14563942537)) (node (lf 1414162721943142426) (lf 6125012663782550487052) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1144034166482518174) (lf 3424615)) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 7969741119849947774998) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 131407411962027) (lf 102259413696523)))) (node (node (node (node (lf 1597573) (lf 15301640203) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 125358553464916) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 7305631313796454940698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192090799)) (node (node (lf 112710479126669) (lf 7822257242551085383708) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167055019) (lf 8412679184486756958292) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750395977) (lf 8781505954281794551846) (lf 53331750395977) (lf 53331750395977)) (lf 3318163)) (node (node (lf 14161207443) (lf 125355600674856) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 7010510420318724866056) (lf 3959857203) (lf 3959857203)) (lf 53332287348821) (lf 3359035)) (node (node (lf 18143888236565) (lf 1008905279020531764) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216672799) (lf 7453250294686092181516) (lf 69823216672799) (lf 69823216672799)) (lf 1876069) (lf 3506547))) (node (node (node (lf 1409392645) (lf 128651921014856) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 125359358771296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385855918090) (lf 7674737332057157451802) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 202317723713616)) (node (node (lf 647215) (lf 8412634117704157593628) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 9371981933915436531796) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670284) (lf 7305766433879904206896) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3260687)) (node (node (lf 14295408773) (lf 8412724196293774934056) (lf 14295408773) (lf 14295408773)) (node (lf 12148170901) (lf 7305793433487435923464) (lf 12148170901) (lf 12148170901)) (lf 6107521051) (lf 3293511)) (node (node (lf 4228112411) (lf 112162400469046) (lf 4228112411) (lf 4228112411)) (node (lf 1144019320927797406) (lf 6051225691885624573972) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15504007367) (lf 85771235688476))) (node (node (node (lf 73735) (lf 1080981567373705302) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 1080976068271767624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 7674593222366639472676) (lf 42336231399437) (lf 42336231399437)) (lf 2023543)) (node (node (lf 7600842271574581133446) (lf 8486511165991677591580) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 9372026978707803340900) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 7969885257028256448574) (lf 14698569875) (lf 14698569875)) (lf 3277089)) (node (node (lf 14429905047) (lf 125355869110316) (lf 14429905047) (lf 14429905047)) (node (lf 135801968320663) (lf 6493920523659648335884) (lf 135801968320663) (lf 135801968320663)) (lf 15101288655) (lf 3490135)) (node (node (lf 10805829789) (lf 8486457137089800208438) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 7969876226739257507860) (lf 1613893) (lf 1613893)) (lf 1892581) (lf 12080021515))) (node (node (node (lf 756683911430455428) (lf 7895963154052764991516) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879653543) (lf 1144040757645852744) (lf 11879653543) (lf 11879653543)) (node (lf 7449731147) (lf 7969876235535350530084) (lf 7449731147) (lf 7449731147)) (lf 16577650871)) (node (node (lf 10805715081) (lf 8264952085320225423400) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126824) (lf 5903651732698609958920) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 12618104419557713788950) (lf 3457325)) (node (node (lf 118757994446984) (lf 8412535051706494795828) (lf 118757994446984) (lf 118757994446984)) (node (lf 12550824107) (lf 7453178237092054122508) (lf 12550824107) (lf 12550824107)) (lf 15101272273) (lf 3391851)) (node (node (lf 11476983971) (lf 14227767368) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 8781442895090918227990) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 130857656139946) (lf 1026922976333217803))))))
set_option maxRecDepth 524288 in
private def p27591 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc20c46d5810a1b5220fc06d083d35de1358d768dab062c36a82949bef15cc2ba8dd989ae151a36acdd90da9370608384c28e5f1d8c3974d7781da1bba375c2dd00c606fc6fb86eb1aed363e1a686ee8dd71bac3d0872a8e9b1cc43a646b981e202246e0857d1b1e1ae271bc08d039e38a271ac02f00360ff203fc06700fd0a0e02682829c67125470a4e3183ee08aa6c8cd91052934360478d0c9b3f0bbc31c46bf80c6367a060c6bf0181370623b8dc09c5f0404011801d0d9538b60848e2b890a037a714c1091c4b121c06f46cb851201fa35ec05f0182017c35c86bd0f4a1e8435386cb00e238940a54e278c7a12aa712c261068e095a711c0871b89388639b86a68d3f017c044869f1c0d36b60358dac9bb7376c0ee4dff879237fa70fc05f04da01c4002823a8dcf1b9c0604e1d85ae35da70dc1091c2d386639c87498f4e1d2270bc08f05c6037a22ac09108a9367e1a48242929709b402f80c10d721e943538075000a1ea2185c30b01bd25260608d9f02991cee06086b90d7a1e943d086a70e7601cc003840888af024422b4947928e2524308894a9c2b01ac17280de9c2715e42574e11869e1bba707c34f1b8938363048a829c17032c18b4e0788ee017c1e48e069c13017c703c4290815380e70180c09c0b1d3c2554e038d7a1aac03a46c38d860302700c05f029937fe2f784409bfb1ae406047a99af208f23ccc7a90f32193a6fdc649062d37e602f8267007601c26fbc371074137d635587069be703ac13582d10ddd361e31d83168ddf017c69087630dde08ec00780051b0d348602f86af0d9e3482373c6e704811cb63c3872c9be319241894d89818236240ee4def855a0c3a37dc7630df537b60e883628e6b1e8439a47418e621d026f5c647062d1aee35d80c08d8b1b140954de99b8e07626f3c0c7061d3796089814a85230dc41484d3d80d634f26f1c2e70779378604382909bbf1ebc390c7a90e41377602f80eb037207640a58ddb9b461b726ecc7870df136b62e6841c858b022c07d82c51b5935ae17282569a7b0b946b546c18d8203023dac75f0eca1ed2379c6f31a7a0bf26ebc4b70c953756331868a86eb0c841ce8374835703e40d546c58d8a1e9c3544dd38912037a6e8c4950ae51a8607b86a09b2303046c886f49b9f1e943794dcd8afe146a6e5c1f30b6a090a6e4c7a10dd5371e36e86ab8f421aaa6ddc06304d636ea6e2c0610182367c0a94dc38e060c126e0c0f501811c7e3d6871e9b7f036c1e04dbd8dea1c141804dbb807201c26dccd73060136de68387669b6b168c6bec64f1afa1d9a6d6c053014d3676043806303e636b414986e91adf1e9c37a46e79b3a1baa359c0631b5902660db81a10182026435c87a50d651a860458049014d1a7e3a080c10d421b0a34cc6e70dde1a6434f86a70e7e35ba6d9c6bd018135be6b780749b631e8439d4daf8dde1d8c39f4dad83e608f26d5c061006e038c6b84da98226366a34ec06101da09d406086b90d7a1a6434e86a70d963486038800302951ad60268d20812f025c17e86b50e0b1e9c3824da78122120c06f4da59b3e03026cdcd9b0181368e3d086ca9b4303c46ba4d9f8d9636763d086bc9b371afc69d814a8e171a7c3854d6f800e102a0d5c08b035635ba363c7a50d8d3666030803b01d635c603880c11ae21a9a6cbc7870da9360e6c186e69b2b06f40a54d938f4a1b9a369c7a70da51cde3d287369b231e9c35d4d8f8d321b640ed4d8d80c609a411d81d90dce1e9436c4d8b83b203046c4cd710db1065e04681968d9b1b343c386ec9b0f052c0388d858d8e360e3d286a69b03076409586db8db635fe3d386c49afb1eb43cb4231811e08c269ac0911a6935ee34f86ee8eff1ea43bf4d798dde030434f86c084630bb4153422984520074118419b811a066a6bbc1f30475066e08d819a9aeb0bf46b9c0c10e0635c63d286b89adf01440534d6d80d60bc46b5c1f704ad1e4e03582f103ee0962351c6a30f2535a600f8031044d359e0278d169acb02340cd43bb892215da1dcc3bb01b20ee238ac6210d291a9635287149ac714ac34142038402080c32e4d6182be0d9a386c7a90e19357e333840709f935760ea83bd1ab703742ba4d598ce61a0a6abc1fb00653556332868a8a5b133c2968d53827613ba3cdc79b0c9d354633686949a9f048432e47578f5a1d5a6a6c02d005e16726a5c20705de0a926a4c2ed0545351e17582a48f57113423544c78d0e18fc3d587ad0f1912fe25f80cb098d35160fc82c10545350e28a850d0249346e1e98d1a9a83024424583d308ad34fe3738d3d8f4a1c0a394c7a50e5134ee3c386cc9a7310642e4c5bf0b9219720fec0d101ae00ca0fdc1fb03fa197269bc06d0916105a69ac48d08ad34ce24a80de9a6307242b74d2f8cda1a0a696c5831a57121c2624d29862e349e06c81ea9a4b17ac691c66f0d050a0e0338101050601fa690c067050e01fa68fc1050629347617486369a37024424584509a2702441e68d129a3312142b8c06d079610622b6c57101b615b268bc067020601fa68ac1c90b06121c2b94d1388c6120c2284d11890a105a687c225043e00ca686c2ef054d342e0ff82a28ed31ea43b44d098bb233fa683c7ad0f55341629d86829a07048c0ca4d0189a613540194cff83fe0bac12f449f8a46127c67ec4070869) (q (ReplayFast.packedGroup 6 0x20c41f3884c90770fa41f1883a9e27117422d8b629d3b3a742044f11820e03e45b446fd8e621bf2096c5d904bd0116022812c9e1f023c17680de9e1b17fc6a04f0b821e044c5aa4f09824235924a4c06112913c1e15881f31bc13c1602d80329e07165433e865c9e03032c06486930c691bd616782fd0dea378277fc2cf03e20abc1494efd81ba032c77dc2591df3007403f4ef78c7a0c1277ac1cb02360592779c5051de3124420e4edf89163b7a6d2c1b91b4a054218cc1cd070e0bb41db4311863203241884eef851e182c65c4bf786962fda776c5890b453bae2dc8ee98ee61d9a6dac5891b693b9e08b81929dcb13442764ee385de3512769c5351da53b8624a86369dbf0f4c20c4edd89da3b6e32986828f0316841ffc76b0f010fde1fb801f07fd3b6623284be815703f40554ed787ce168276ac6710d053b4e26884ee9da313442794ecf8cfe0d92766c4cf09e13b2e26784ee9d930c8c1a24ec7889a151a762c3f10b5d3b0e25b85869d8319fc0af83649d7f0bb41de4ebd8ca216ba185c30706153aee31380de9d730f7c2354eb7853217fa75ac31f06ed3ace031873f1b6235ec6d9800b04793ac600d82269d5f16e43cbc7790f2d3ab602a80a887530dc41d44eab88aa115c1e684729cf3041c73c4ba781de038c0768ba69d53102c710807483cf12440e1850d1a06150c0f3856e9d4f07240838e249d4b0b4c1d04ea38b2617f2750c2d30d821cbc1d04e9f807a10942058e9d9c4201ca74dc1cb0236064a681c5431a0537c61428df09d330d2c0a54e7f8202013c73f4e9783820d3c0a54e958b5a0fea71dc1650a0e06026dec2af03e236f22eac59b1c75173e2e785d50cb93a4e1eb83d50cb9364604382d906e23642748cd6f05293a3e1a78de50d9a08ea746c26d1c393a2e24284189d1307bc6fc8d8304753a1e24984189bf704246fd4e8580d2074406f4e83803201fa740c61b0c0139fe144807e9cfb098403f4e7b8692387273cc58303d539de0ea83b69ceb0b1c0534e7385ce07547144e6383aa398a738c6370c6a39be2c986029cdb15f4254461d8c3a037a735c7310de139a608a81648257013403f404380860ce40954e679be60ff272dc4951cb539961e584169cc70bd46994e5d892239721f0c58f0c05085e1f082169cc30d346ca8e5f8d9a090272ec5150839396e3498e469cb316ac32e4e578c7617aa72ac515082d076e2be81da9ca712142604e518796141420b4e4f80620fea724c7650d861a9c3a08e489c9b10cc03c4e4b83f608aa724c075000e1022702c7651c09391e17a8636825b13a40964e458796107a721c6930aed39060fd822e9c5b1aac03a4d999b321bda70fc3c5081536f61678dbd052538260d780a69c031a4c3afc2f5077d193e3af864e81ef03dc03f4dff86de0eda6fec6ab00f11bce04382af03e21bca6f9c3d1079e19726e5c0711b0a36526d7c6ab00e134e61688d38812f0b4413180e700820ad404b4dab9af61abc0384d9d84d208ea6cccdc91c390b2602981af05910d861b0865506d136366d7840a8d7b01ac35e4d3981e23632379c2cf0de5025e04180968f53018c3d446e780c61b9a04cc0e5013134a60368d388f5b03ac70f469f88fa1a7a34cc0650d311e9e0dc8d988f4b020c6d54291810e0a423d1c2d306091e860448dfe8f3f01946e5479d820a34a2365c06d0d951e6e0368e2c8f2b06e4700478b837237ca3c4c4791c111e1e16b8d9c80eb017c03a407180be01c203bc05f00ed01ce02f807280f3017c03c423b80c608ea04dc08301350a4e0438292831302140c4418b810a062a206c0650819102e032840a887b022421e440980ca1022208c0650821103e032840e847f018c11f424380c6090a11ec06304790906031824082a701840a9414d80c205320a7c061029d05460308150829701840a5443b811210ea21fc089087d0a5604382948883022422047838f461e6a3bbc7a30eed1d6e3d1875a8e271e8c389476b8f461daa372c7a10dc91d963d28dfc8d2f1e9434b47478f4a1e0a399c7a50e8d1c9e39987268e231ccc38847018e661c023afc7650ebd1d163b287448ef31e543bc47438f2a1d0a3b6c7950ed91a6e3d6869a8efb1eb43be47738f5a1dca398c7310f151d5639887548ec71d8c3c4471d8ec61c723b0c7870ec11c6e3c3871a8dbf1e1c36f40158f4e0052371c7a70dc5193e3cf864e8f2f1e74327469b8f2e193a00ac69b00291a5e34b80149bd303ac02f8de89c7f0dc40df82d9074138760318e1c9b2b044c0308d949b5b12146d64d6b80d635aa6b1c6711ac5352e0478d4a9a8f023c6a34d49811e35226a2c08f1a8934460368d109a5b041c696445181221142057c08b015d02ae04580aa9a1301ac684425780d6095a229c09108a5097e035825e84b701ac12d425980d6096212ec06b04b90aae04782aa8547023c15142a5811e0a92153c08f054d342e0478d0a8553023c154441980da10620b2c06902c902a604580a8814f022c05340ad811602b2681c08d1a0506560468194832702340c94199811a066220dc06d08351076036841c882f01b420b4d3787a634da71ec1030d6933fe0358cfe8de71bcc1494de99bd201c271dc59900651bfe3ca86fe9b7703b46dd42c981f2022c16480a68e0b03c417e46f58e0a1bd26f2c1bf00c60d3c6f24e398042) (ReplayFast.packedGroup 6 0x1042414cdc9047920761318f7c902f313c2148c5090131cf46d88d3b1b6600240a6409989020b7c042804101311fce3a486e88fe316242d047ef85ba38423f6cb5703722d4a3f5c7eb183e068c5c647eb834a067c5be47dd8d8e052a3e6c44d0bf91f261a782dd1b49193e05284728b6706f4790436986d22bbc57081a115d90da61b48ae503462bfa1b4c1a5033e2b8a012c2130b4d005e3f787c90a3a0da42d985e30bd2179c32787cd0a7214cc00b84a510a22174432886909960f9c2c48d5f0b421da43ac4017804a005c1fe806d00d601a442d886f10e2217c1f3840718120d3465047cd8fe21fb2327c7c90a6614e42d985e70bc61fbc340851d00d601a41b3831b0f9a214442e886510d2132c32747cd8f9214e41b487ef0b6617a43f945b38fde1f241b4806d004a005c01187eb0a7214cc3e688170fc2202440784a50b6620a42f285e107fa207411687dd10460f9c2038c7a8c9f162432747eb8f9214e43f787c906d201b40358025002e1f3440b8809094a14cc414880f0bc2179441183fd103a101c11b87ea8fdf1f2441c85390fdd20d600980051d5120c62658d5e8fe7129442d855110d51fc625287f28fdf154441a45b38ce616ca3f4c4fb17d11f9e1e28e9e8fbb1f74108881c8f9f31741388c8e8f97098c1338b3086d30da43e4c0d701a61a0c76a866d0ae91f1612186cd02a50da61b480d701a614cc2ba474387160eda2d9c06b00d20c8c1b343698a3a14e429980d7018a01b40358025002e0da42628f410bd219242f085e507fa16cc3a187e70fd21f2c3e287c90f9e101c3f5c3e719411fa603587e904ea09cc62c47e980d6019c58e826f161d1f9e00b80230fa308b41c8822a8e87009400b83fd00d6019c41e885710da1f441f38b2104ea32322d9c025002e0ff403385b30e86215c43687d107ce09a41368b2a8e87019c3a185b5080e1f2c134826d16651d0e3f387cb0f921f3c26583e71abe10d43a1875c8fcf01b403382690f8309b459645b380da019c3e2883d04d209b459985b516590da633680d701a615bc036806b00d2009400b83690fd21f041b3831b0cb20c8c2ee87e70fd617a42f383fd0b6620d42a888388b671fbc2d988690aa2215a3f7c85d0aa2213a2d9c06d080e33dc67385b30c9e132c42d88550c120f9442c87ab1089193e333864f1abd1fae3f587cd8f9a15443e447eb81aa03140338017004609941368b171ec2179411647e780d632bc3f5880300d6019c592806d1952009400b87e68fd301b40358067004a005c3f48caf19522c943f588030fcf109465183fd0b5a317c13987cb080e1f9a3f5c06b00ce2c940368ca9004a005c2f185e90bce0ff46518425107a20d442188310c121eac41f47e980da01a40338025002e0d3457c8c0d182a09b42da87e707fa302c21287c50bc620f23f3c5df0bce1f423e0c067004a005c3f387eb0fd2300c5fa84070fe2178c2ef87c10fde0ff413683e716812fd63f487e700da019c0128017169209b43e085e70fde0ff47c243698cda01b40358069004a005c349836917ea1f9c3f587e91806326c2f185e70fe21fbc1fe84071f0b0f9c6734c9b97ea035406280670f8209a41368deb165d300e3f3806d00d6019c012801719522c9420384250fe2328c2ef83fc97eb01ac5fa834b069a326a5fac06b00d22fd41a48c029e83035c0628f409f07007412b4f818d5a1cf42148409000e01ca752c1bb1d493dfe6c281509efb0b443d446998d3208f27bdc6570cb608227bcc2ab071a0a927bbc3c5084610227bac1ef1ee70b7c11e4e2d9c5a1d4a278c01f004a00ac0188d0109e11cd639a874a9ee307f420c4f6f8196032434986389edb119c7b5c3cd08a13da62b283c09b1706ec6c54f678cf21a527b2c5431ac93d8e1c780a69ec309841348317165d3d7e0de811302a53d7626c8f5b87b619727acc0c501860f3402c80329a37151468d4f5785ae090a7aac05907f52f5e0e0815297ab123c2fa83db08a52ef65ea8bd709f62ef27a9c06b04b200a406f4f518cfe19727a7c58b0b413d361f285a09e97071c7874ee38b1e0f8477185fc9e93113423847818b161e042f84e6f8122023c7374f478ed61e427a2c5390d05316e1a58c5a980f301c1a48bf88e2b19d438a4f43894218fa7a0c64509891db6048808b005600643b680d10186024404585e51e7514be2978ed49ddf341c3444ecb873a3bba3b6c3fd08e11c3e3b6870e8a5314a47654c69979606845ac4ba385660abc5d14b9397260ac46344f3f8122022c25b846e9e7b162c2d14f37812202342688546902b16f432e46c597b6068c5d740e381c61b1403847bd804e03340b28f39102a3cdc2a787bc9e7713142374c4d987a31340d08bae9e7302440468dd89e6f009c0668f371daa059279bc08b011a05ac0b781b29e6b0244045846e971f068c5c74f338ce214cc3414f3185d607fc12c4f2f9b0a052a49cc2e503ee09dc12c4933927224cc1f2892a9e5b12442b84205840a081c32e4f2b810e0b3c3604f2983ee09ec12c40ab81560e540544e1988fa0f242088e1908813c9e2c085748d2f018c0f786969e4b11fc1e485b508213c8e2da840e9e43044c4a44f1f839a0e1c0c94f1d8cc21a2278dc105038e037a78cc1051e2f072406f4f1589261072426c649090a130a41dc2e3057607e415148319076))) (q (q (ReplayFast.packedGroup 6 0x154c54950158cfe136c197865c933b267480a89aaa087057c1b050418cb60d8a39dc0650e7540fe4f6839d13811c4e38987b0a07b07242ba41df83c6077a81dc1d306c140e60f98d909d57182c263444388de3aac2218d34a06f3b6c27750358192031c1df50338796106a2c5c58b0be12a063048a809f371da47cd475d8ef21d72569c58b04260c745695031819615da817cd7d1dd940b61d886270d2912c625c84b101bd40ae33d865d16671654599502987da13ca3dac031045513fe3da84fea04f086411080329ac319fc6b0501b81ea18f416a8db894bf0fa41f38a5e9ddf3bbc3c64ad38d361d9c79e4acda03615ba565cacb159a2b4a812c7450edd408e7a286530276408629c84ee8be7162c2f942b98426009415c87010ee1407e7a38642a03b08dc2dc501b892a354280cc48d0add405e749841ea02b148c4cd50138cd613fa808c0cb0ae9403e17d8916a01b0bec320500b89b2197275cc4371d7140263b9878c9533155c54c4acd8c122b32803c2fb123940162a9855113413f2630586650d0d114e2468452954b195434a4a899f922a221fcc01d00620fe2544caa50aa615245444aa595161534552500394b2154c531421b8b22086c2d75001891a15d279dc08b0122030c0688f3a9fff008c104829b01bd3ff6034806702f9115624684549ff7163430485f29ff3032c2b74ff786620ccc0194fb19f6211c27fac2e305493fce06e856e9fe30f342294da980c236a27f7c60d098d14ae267852b09d93f9629c8fe49fdb00cc1988b809fd7101c4224fe99a0e3e627f3c051014d3f9609d84f49fc7084c10888f29fc319cc7a2464d8c9a0cea7efc67d1fbb165c32e4fdb80a203ec05345dd8cae194c2ee4faf81ba3eba2eec2530bb93f6650b809512cd3f5e09f80329eab0f347aa488f87be049c279488d911a268c2ad888e911b154c2aa888c91970cac339865c919323242a4854f11952326552855511913f5619583889fa719541c44fd18426084447548d98ab2152c2a888d89f9f184433086869f9b152c7e5c55114693f262a585570aa22a527e3c0f9014d3f16338865c9f8700746b54fc18ce60d8a455c5590aa222aa7dfc551111d3ef632d83889f7717a448b4a8d8ab62a3245fc557117d02be02980ae9eb70f647ad48bd8b1a18442f848bb917a3eec45d855311953eee2aa855b151522f62ab85510ab222f27dcc3db0b393c0e1958f029f6f338c66f842119b119de33b865c9f6b120c2624fa58192032c7d24fb38cf617727d8c457090611ca7d7c0db077d3eb6017845683bf077c06f4fab87b6115a7d4c2650b713e9e33a85dc9f4b0aac01884569f47072c08d81949f43041c2624f5d9eba115a7cfc51d1da93e763bf8f9b8f1e18fa7ccc6610c1a1a1a7cbcac10c1a2aea53ec60b0c2229f2565c60b0c222b2a55ec60b0c222af27cac03306663e4e26d865c9f23170c6cf4f8f993605fa7c6c609157d2a0620385b694f729ec5404f8b882e17727c4c51d0d053c763068f1c9f0f0ff42394da580c236924cec5250a3e26727c2c1ff05d60aaa7c0c0c9018e0aac01681929ee7070c0f5463585de18d274ac05b1d2938ee0e98e3a9b2306fc6c84d47884a351a422c6611089363e0778f808edb3cdc3b64ba384da363a5c9cba317253bde07a8ef687530b641d44e8f85ba3a3a6bbc2d11aed1a7e077869e8137010404d4f2389023c8a426c10910993c6e1738f1a9e4f07247934df1821237c274cc1c11d310a4616c82908f4703c43d147a188fa1e823cfc2db0f3d300e02d8c02961711dc5854573839e15ca434c1cf10d104b6179812c9c03075470040ab81fa02aa73cc1c91cf11b2e08086ca9ecb16d44124c1f839e307a571c5c115c52196176886481ef012407b4d03839e340a6a5c5f71a95342e1758d0a9ec316d434c4eb5810a021c75a4e51892239427abc21305713d0619583629e4314d43414eeb841e3bb274fc2e504b91cee39d8001001a3a72744c25d05e60b943254e0981f23822706c1f704b536ae1a68c5e906b20d411f4d5f81da1a626a3c3c5007a09b41a680770d4e1cdc6c9840b017e090269ecdab048133de6c28072995f196c1b3427784ee34f264dce690301323624782ef0bf218ca34cc8350d31317e0f78265047530860f98f56971f015c0a246c58d8a30f242dc85b171e308253fca7b1c1a29fa53dc60d0c1629ea628c3e907ce24a21ddc50d0775313e2d38f470c81307e0918f64982b02fc05e823b18171b340a84c0983de0b7411d4c03850a0aec2d68bf583f208aa5c6c1cf1dcd2e0632e8df31667165c0194b0b878e116c21d4b098b8a3a1a583c1ff1a8d215e16e83490dcd1f3e3e7826b10ad2bfe07580708ae712342a2857295df166422585fc95db0244034835f06ae080c32e83db006518c60e883be8c5f18bc06e863095cb1624776860d1dd52b8e328865704fe080c438c2e504b121be02a80a690db007c20b46e58b6a3dca35bc6b70dca085240ec1ef103921ae2bf853d0add21a62a2819490cb0dec6a2485f837203c44a4485d868e0c6242dc1a5033e2e0242cc3e70a4233a242bc26718d921560698021034e0df40c94851960e2c2c2108b08909f0d3c3c5409b856a026a422c60d0b6d210e076826b05a21d944a486a7000601c241fc1f30f511ace16b86b2907b099c74448398022) (ReplayFast.packedGroup 6 0x259a5f1c50d0a26080a5b9c9c7073a27ca5b7c0eb03b1118623082b3055e2dca230cb6f05622fb222fc45b17c6117c5b4445b88c2116c5b34e2d81de38b45e44fdd892642842ec8031083d31a60dc84fb02a1305e23c857d084e12ba5e5c45b179217bc3a8874908792f2622d90d096f30d940e68124825304a4495487d809e01fa430c9491012004420448538aa2155443e484b91ee3f4448f4847803a00c41fe48018ab2156c54744398872214c2a98846887315442ab884a830b27f432b9092812b0a3c048808b011e023404a8b9f16f210e40c2880090b7216c5e4484987e242522a6c54d10961524424454d8a9a154c4304bc781a2423a5dfcc69177d2e165c28c1703462f2a5c3c1a3170d1fae3f58bc690cf033c06683b690c7219c2a488629d07030c74149fd8122023c30144eb89d60ff219ac031005e0cd2450c6751fb9227e4fe88a10aa2227a4fec5550ab227f2892c02f09ba448e8778546a24322bc4588f1d11593b1650e8555114916462aa8551119908762c8821d1d89447e2a28d309fc707bc133823e936323fc4d8820f12a125e67f18979041a24fa6becd7d0b4123e6353807090f7097c145412991f204a443d4d7381ea35ca88ec5930bfd4076334901ca237141469b511987b2150422b5117971a151a88acb170856320a727c01d1c9d444e2178cc8a2230fc42765091a12200ca84bc495212d407e80f85a693ef12542468ea292c32584527828f13ed1a2e87b82711be913fe33184ff0d151cd626586631baa147c27f43eb878e10f439a83eaa21f01642764373873a0c841b9510d861a096430cc5930c31442e3068661098d44260d2819f16ed441e16e8240a083194c8204f6194a627dc1ce89ca983b12047b04bd3892a18ca5c5c48508392dee5bd81a3033e2e2a5bdcb7b034a30725e3cbc716c92f065e08b5a97932dac5e481a117a52f365e281a1179d2f1e5e881a1178d2f065e081a1179944165b18b5b16ca12040f783c50846363235bc02f02c9026e2f788408083010415a86b7013543de01d90f6a20700ec0394d8f84d6363a202c065080a1d92880c02b07f543fe10282a29ed712347b550fd8b8e09620cac53d032943ee38582fca1f308146a44df59bea0bf287bc27100e143d636f81dca1e7031c06d84c2a1e3047c0b24ff189063fc2874c01b21d143be0e78192a1db021c0428b789ae70b546b98ef68deb07c415786f4a1d72d7c5ac86f316b943a601783fa9bb706e46ed814aa1cf021c16782af1ae943961678304a1c707bc11e4be986922fa264cc34d193143861b5898e83b703cc0ed42bf858a0afc10450df83fe0bac12b50dd8202436e1728316a1b3122c1e9841ea1af3acc20590d5801a004c3d44e6d884e39b2869c2f304b9434623b84aa87b7195c2a383db08a5433e3058f9b1e79433625083e51e8f18fc7a385a0a1972b941a48f9c8f2f1e5c2db50c988e613142238470a18f0e6411983628ef31de43d94f9d9e3a36dc77645f19f3a17c2862c05b1741357e1688d5ea187249c4cc836b13a143060e181929c4f03d47134e0380be380a85fc20304b542f62e68570a17709e40fb82569d1b0d3474650b988f213ec7bb4e258206019c0ea8e24a16f023c17580dea16b11f41e48408854f04440db8188840f0a9c15182070bf942ce08d8868a09b040c2bf904c8c6b17e431a50b18b1e17fa857c5391a5d42b60768074806f00dc6e550ab890207bc6c650a98bda18ca27ec4cb09f932661a58c989b8f03ac0ec8dc700e5429e32c865106cd1a6e18f869aa14b3ba42dd50a3840a3de2850c5d920912b963308ae49def0b5477b43a9837e0ea26bbc34d1aed2366052847091932364464409b81ce026a84fc6731a091f2603187c89b3701846cd4ea183763a82404c061101142761a48c089b1b16d46c686e4a0f306e483c4e9d885e00f40394d8f8dda1ab4038800504791e566c784291a761e5400880031d3916ce04285b2a13719b46825099820e374a75dc53709dd18963128ebaa12f0ba478c5095811602442385093811a02442a35091a09e417a847c08d012203346fb507f82ae0d9a822c6530caa0492805c6590ca20d922ebc5d70cb9400e0ea83bc94b7400c2a8855714b535861958d609f2719fc8054cb58276079429b81b3183e13ba633c22703ee358215bc28f056d186630c85fe956719ec7c94a9ba08a2acc2ab8a9a9743024483f4b97972e32d45d482b318e12e5e5cb82af056a2e825cbcb970562319a846c9590aa225726eccdd91ea3121c2ba44d789ae3d42842c0dd2109422e17182e90bfd422617182a29bcf03646f3508785ce0c3a842c0cb061d420e0fc82a8a10307346b24eb1805a3ac283fc3cd006541f606e82a2a0f705340048764a0f3043c0a650778bde0a4a83ac3d908a141ce29b84f4a063031c8185071855e255a800d0010a8d41be17a8638a0db124420c4ccb965e331c2128ccaa0d719f4827865ca0d3415c32e504ba096240a833ce3b02f132de6608c77055e32da832c11f0cb9418e0e3817ea0c3032406383bca0bf19fc7c9505d8c06187c151505b8aea416629b8586a0af0c9c1948032a09f0cb48275055a0a2192a829c1d302fd414606480cb0c71413e1978032a09b121c260504b873a2432824c2f304b1210e0318842a08f03bc41e49cd939a18444e550458aa2)) (q (ReplayFast.packedGroup 6 0x2d4c5aa8871182e456a438c08d08ee18ec31e8b6d1cc63c042f684410a7a39ac7d145a981e60f2423b8067020239fc78985a9037606e40db8b6116a62d540b8808d16d6398c7368b6d0ea636c485a840b09ee16d477a835916b516a673f8b6302020a2407983c900ca11dc04485a9081636c43a98db317920b346c345a9892e10dc73f846d1e26040414485b10d6a01fc4948b59003a09944388b5a894711dc1e48db1081642d427b8dc900ce128c0dd81b9036e2d845a98b55011a3bd41a3835916b616d41348e1d16da2d743498e63070e4182251d15d08ee0f246d8840b0b6242d427b80f300ca02243b286bb0db21c0c3a485a916b21ad40ee80c9018e032c2bc88390ade2d6c29e82690876128c18245a9a2ba0194044847701e61d943818dc90b5209bc48945a9a2ba098414085a916b62db484e881d060a2d842d8863b1cb5457616682cf05a20b545ae8b5b16da07fc14090fca2b705c45b54ef996be3be45ad913d22b13be68968b5f01ea09c401d80750d5e1c2c35387371df216c47bb9159892a2db28abc16f16d53dde5af827101ea0b54897863d1e620c041578b5c9df3381c5b3848f095e2db2634cef9019600c42e68418907307dc13c82588e3b09bc41c8b5b18d21c7416680b3017602fc16782d305aa05445ae8b6116da34ec0ff86ad21ee2b847bb8b69084e42d42078b670b6217e4247825f20de0ebc7c24c698e7a1d0469d86b118d2053c0a88b57000602c403888f115c11c7641c8b5b0e3a2b84076842b21ee1a9c363814f02a2004405e84088e3b1c7423c842701ea10240068da511e22d5a38ecb691eee02f40a886cf0e3a0db27bbcf77182b2d8c1408d6690730b441a6883903de317c5b68c150dda1bc46c98d3b0e821a9c7af8c69029e05445aa8b570022000c05881c1011a10240388b61225a2b8417a91559c4a2da2760c8f116b603fc0bb887d16d62d8c1688269069a3b045ac8e3d16d242e439e873f1a7635ec0a7800f04753b061a681ef18be305437887411eed23c617c845b16da03fc03382f30b8e0a04798825904ba3ca40bb8b5d00520cb45ac82cb16d605b41578b5304de13ec4788e631d81116e893816d16a645545af883916b60a04893816d16a645545af883916b605dc5b5848101fe21f45b184231eee1cf46d88d3b0ea6116c1a3834b16c20bc47c1445b80ce053c0a88f0b036a07040468b6105e2389406f8b69091a116c713483985aa12048a085b5069a090437686f11a761d0441c814ea2ab449c2408e7f16c605dc5b584231eee1cf439f8db11a7635ec3a9915516b60b7c2da834d0486003c0a751559cfe2d8c14480ff22aa0d1c7e1515581fe3d7c0a88b55036a02c40468e15091a121c86e8b6716d218ec5e451539c2a2d6c8689104a24f44d427d9126a2a303fc0338f16a29f03bc03a514d85a62d828a5c347029d45260fb87d0a25b10a42138ae1224f05dc5b545a98b5244b45704e058bf2449a257c4290f12381c70284af16cd3e0e7c1807e9f8709f47e1807e8dfb0b6c14986fd0c29451e2469118a28b34dc5b25127960e0e347c2483f810e20fa2a1c05b036a06ec0dc81b716c22d4c5aa84870afe141c034808d023615d42b78ef50d22150c1aa81fb224d450e12086e71b26000447c514184c609ac5ac8ae1225734fc71e8b689a7f09a431e80f5090234fc895913f8b6a12046d88dc90816004c3724d3fa27a2b8416f85b5084e2dac0b88b53069a3bdc69f8240a27b03d416f826b227710a460e4ff188c63fc23c3c263055e1e1a738c1d5090e019c0818f0f05ea1a4c73180910c8a39c289cc47d08f22d9c5b480911c4944de2318b62a26b05b45a951338a8a3502898c347077d44a60df854516a935de6bb8b529c2338445a950b3836a06e40db90b29d233a445aa474788b206d43a38b61037e0704859cb5516a63a462a290b31cd7046c3c2c38f1ac91d1e24680b1017606d43498e5b20de0ef431d85ed0bf20dbc2558b5d1d221d42257c479095e1e143a38db10e9e102c71383c300260f1422c8e6b16c512be16a863d01ea11e430a86170bda1a14894840b1b621d4c25785790ae62d540df81bd16c22d4c17883590c6144a60da83c31a6a15145aa81bf037a2d845a982f106b20efa7b5c6850ae939ae246809105aa18f423c8f6b08a615142f68b551d2a06fc0db81bd16b22d845ab8b5322522d6c2da82630c2a39ac11e512980d206d431e80f505e20d6406f80ff15c209d48968dbd21be2d72702c00d05aa18f407a847900ca1b0c7028755225144ae3a9912a9c6309e4718512f96be44b616a80f504c210a460e8b5b0c7a11e413d8b59007601d435887552257389c894c553095d16a616a863d04c203d4140828716b62d642da8f751b921c1c1824405810a060c0e880690b522b840b8816d16d62d5c2138423036e2da45b181031c7a359c2438e7f1e1e2d64130828116be2d741578b5b05a203c438286b3080a1c0a2d4c1d100de10ac212842916d62d8c5b4816f0a0e121c2bf8e3b0aea15bc00d802f023a047c348865d0b520fec2318546a24f37cc01950d1850642861328b58a12716d41e284810821423e1bd83951a9120562e188148c4b037c31284870c952d0e8478b43085233b2847c421084a2d424fac0a708e514264e4839d13e9140e28485030cb925564a98955073a) (ReplayFast.packedGroup 6 0x2d4c03081c10f8a2d6c17585d316ba3cac3b186150bde2d9c0a68f0c8f8b0704030834f0f8a36cc6e28dc9001e090a3e2c00900161f128bbc2f1082b34fc5ad4189882a39520a6c28d0f0e13dc28a8b530b6215145aa917916be06f4785853d010e0b348bb8b6910be05345ab86c90da606240ce8e78a2f30b3417282e716b62d840f9834f22e945de07a85b2a2eb090c3668f5e8f0f2db4064847b090211fc5b48b6516ce44746a0855d0bc234aa28dcb53037a2d542d884f703e645dc5b082e716be0bd45b6867b01ba0354067851b082a45d48998b670bde1e1c5ac81fb006604846945177859a07041a78c0b048545d6146862b2239438e2d88b6b059a013c02d8ae116b203bc21991030d4e364c8ba8b5d05d62d6c13390e2a2eb2d642d8828d1ede2d6c172824d16be0b2c157827111d945ce31d863d098a2da2886c1b9037641965a9835916c13dfe1ac8165023a41927b7c1f105ae099c11e4d839b0601d2709c10115c200ec0828b5702122da407080c903723dbc5ad8e1308ee11e48728b6716ca096412f90d904c20d1c27b8f7f00e1384e070810115c204145ab8f6f16b606e401d8087019603247098b65221a096412f8261068e01c43d386a705b21b1c5b0815106a60d6c27b90169c2704145ab810115c206e4043805f02122da407080cb018e10a43ca910309ee1a9c35886ab0eca1d543d682db16c22db472d86930c76384c2ba510d8062032c20c50e588ee11e45b38b6517c643627b7c1b905ae2e8a6ffc2cf055e37fc6f044d785e200b409084d70cba417c33d825e89af0434016808d09ee0bc403585d104b2097c130834709ae2d740a786cf0e16398c72d8f6f01c218ec88690e516bd135e0e6835305e207fc1c382ab0bee135c82f8d649f4b1b1c7d2834706b205445a94fa58b8e33fa6a7cf5f16a51ae61c38c1f00da07542488f0f01c21ae45af810115c2353c7c0cba316b5353e685830921be3cc433e83530ba6197235cc387183e12440ea8f0f0d722d9c69b85451f4a144c6b285fb1a9d1ae68b98387183e12440ea8f0f01c20bb4030808908ee1b0c3a686b916d639442828b631e26105c1e3843d006217b415546b980c20e1c04786b9033a3c7c7c08319003600bc2c9906aa2e7018476f906d1de62d9c0178b6b1e3e067435c4929885a24a26d5c4f705be45cc71e8dab16b145ce3768d3b069a0542850c261020604ac8505171809a428283dc7530e9e368c83d516f84c21ad403f8b59003e45b41328b5aa2db173477e8418a2d716c43238636a2d3019c08080de874b1a141a3836f075e0e945b05167885210ac5b491658afe2daa8b1c765001608ea6e3c085017200045aa83a11b8e45261b79145833a064a7d1c0e1018a01e4881807304da2d6401a8b5b03ee2e827bec06f020a05e405a815f02122da407080cb1e0a39945b28e0708521d043588079220601cc130826d16b200d45ad85ad22913c160848b6901c2032c0638b631e263a7421786a70d621ccc3aa8b0b095214f42bc856e9c4306ec16987649c0b2d7c13a81d700de042c0c080e115fe43dc01a800516b2150c2d68f7d16b607dc13d87d08dd7388403c415b86b22d84179835706be02d40ab815b00d20d1c048848f01be03843758b6b02de2d5c7828e0516b93c160dd808705b203046c5872d033a38fc1d08b5506de064a735c5f91ef11eb604382d91b651bae070848f012201bc179851d030204145af82d304ea128c357870b060a18ec2e38c8d0c663ca42f690ea816b056c034834708ea0d5457080b516d63e8c3758b6508fa12047358b6716da2d6c04882f301bd1bae0af8475083a01a40af8355016a06047828b6915c217145b6847f16ce02443d68ea704aa2d6a05ac35515c202d405f847502be0d1c3758b6908f211dc23d8b6516ce2db473290d916c616c42ec8e9d16b61a9c1368d9304811bae1aa8ae1016a02fc23a815f02b601a469e8b6508fa12045b38b6d0afe1bac04885750ade2d6c33c854106ae0bcc32e80df17aa17d42e884bb17a534f61a38e651716105c5b185b10cfa3a4c01e835716b609b469e435582e20d523d6c15f228a1bae03780bd017e11d424b815f02b60d1c3758b6122c62d5c0c0857f0aea1a141d3872b0d5637243d6516380d205bc7888e6b16d5386e16882d716be386c5ae516189121a4c2bf85748dd7057c0ad806908ea11f42408b6716da02443498e630aea15fc7d1435582be05b48b08b690dd62d841aa835d22c62d94240913905ea2db28b1ce931a2145860af8f049f47057c7d1818102063c145b4515f9a6e2d9a7d1cf111e0b11e423b847b16ca2d9c5b685c521b11bae3758e6d82060602375c6eb030139ae05a80bf08ea10ac23e848116ce2db404880df05de0ba45ae8b5f03e609ac69cc23b1b0601e2375cb5702be055c0ad8069068e02f423a8bc916ca11f42408b6716da024406f82f305de0ba45ad8b5d16be07cc1348d390dd638c60ce886916a92f266888b8b003e178c03f48719be63c12251c06b21ee01c45ac803503ee00f40198df316c50c0e0328477011203cc2518421084e2d8c5b5804f1cfe2d7c8ae85a90eca1b6438181dd094a0c14181826904de0ab45ad8b590b5a38c22d4c1b902e22d4a251c0f30792019423b808900ce16a45af915d09461d2c3a98db3036a06ec0dc81b716c2)))) (q (q (ReplayFast.packedGroup 6 0x6d40e48b5701e607540e78b6116aa3c2c16e834f1df537861418b5898133024570871d16b637945af82d11bc1379606c8e329bc3449c0e78b5503aa2d8438e8b5b069e3794366871d16b630245708e3d1bc1302689a91270e3a2d6c1a782dd036a30247128b5701d62e8a604c71d16b61b3c6bd826d0e3a2d6c1a781b501b21fbc6048e1d01da2d645ae8b5f1be30aec6f850dd9b0a01e27c1c6a700f11c7638e8f8316be09f486e515581b6031c262515181e203b4805cb57042a2b827c1d00b0e3a07545b0827b15c23e0c39481b516b20e841a591269f071a9c7c1900b15c11c1616782af0e09402e140871c9f071c7413f827b16be2d6407690f69c4b07140e18e249d9b07440e68e259d9a2d4a1d0c0ed05a61a2c1d082ad055e2d741b78d0a98d310745b2471d83a6402c7128f8316da2d4c38e80d918d243f62e682589f0743f4063801d00fe402a786c03b16b121b606d80c710da01fa712c0c701b23e0a38ecb65068e08545ab8f0d16d238f45ac8e250e3a2d82786c0f31e1a44d60ea8b60a24f074c5a950fd81b243f286ec1d3201707245a988a191422d5a795c6a70d8e3a62786c1b505c212040e78b551e163bee0428d9a9d9b36545aa4e2f85760c4a47cd05f082d22860eb87a9828e05e2124ce6516c5008e3d48765000a23e200ac1ff16ba021c0fb8b5904922d4c71782f103aa07b42d8806f1d9a2db4240802311422d9c00a8b691e2204245ab8b5f04e21e9a450c0cb04a607fc10082f103aa165c34f88a1077d1a7e2ff911880472d645a981ed0052008c00e80df090e12345b48b67002a052603f8ae0802b0f24032803b1c0e1a7c39c814900293b362e381ff16ba07dc5ac84f7006200a40118ec116ca13ec5b584951cc61a4c0ea8e131e4e45840854e2f83fe2d740fb8b590052008c16d8b6d1c5e398a760c493083d38be16d8b6d059e2d7c2e38e12974f07440b24867974e219c5b44ba79cfe2d8c1af835715c6197410a8b5706b22d84886834701e638bc2e68ba708422d92717c27d05ca38bc12c4ba78b6217342e38b6516da019423c83c505c2102c39e8db10e5a36cc1d0808506de307c5aa42ff84c2125c140827f04f6171c5708b5f16b200ec7608b65085211e48a786a70d5e373c39487370d8e1ccc385849515c22e9c5af82f30c6e18cc34285ed1dfe2d7467f8c8d068e2d9c1e490b5088214f417f8b5306b22d8416983a305fa0dbc1568d0a85ff13dc5af806b05fe36545b58b55039e42dc2b7858102153b0601d85c7092e124c2b88ec116c617b4217914f0d4e373c3998eff16ba32345b3845f08ee0f1c21e4ec185e6124c319423f874e2d8423c823f16b60bc42d88ec105023bea760c5b1047e2d6c10a8b5701e606e4032810116be439c5ae8e5f85023cc211fc21516ae019c11f85b516da0c0c5b38e8f02022d7c1688e5f18bd3a3e0488e62847f07bc11f8e5f9d1e1bb2719c2891bf538961788e831c4936861d38b6104c209941378e8316b62d7c17881011f8601fc00e82590b624554185ce7f16c60f141a382f12272040410a8b571d0606e4033830308422d9c205873d1a76052c78590dd061e073c246830a874f0e9c5b48065042a2d5c0dc847901e636845ad834b1d1e38cc6d186dd1cbd38ce10a8b57037201940a580091e16030404681cf05a60b845af8b6d020238ca747c21516ae03cc0dc86df1cbf15ec0ee4da1869607bc13282dd0476353e3768dc91a7636cc60ac00902950e9e1a5821516ae06e438e8b5b03de099416e823b1d1e1bb45aa8d3b0e5a05441d384f70d0a073c2bf8f508e3b1c7460a490583ba15540ec471d82060d2c10a8b570732082c0dc814707be1c74764900b0502219c5af82d30b5e2d7c13788f70f86082c032884b123e084c1658da11e6212042e38b6c90cf0a041728dfa8e3b3f0c5af826f0502240a22dc34b16a50bfe27d871c842b03fc4338b6508b608545b68b6105fe2d7c14488f185d237aa433c0ff10ce2d6c140916d003e01fa38dc71b06d9219e07f86b516b223c4130886716c24274376871b06920db2478c86716c208cc07f817710fa01fc5b58b6302da007c8b88b5306c22c241a781c116da24142168b691b56344217fc8f116b60bfc8938e5e842b116c5b68d4f16b6125410a4e5f9d8244d26f0cc5f16b1353e07f8d4f050201fa6a7c281003a0bc412c85cd0b8e2d9422d8b6c9a67397c0a84867892208523edcedf16cd0bfe07f86b516b2098484e8dc90e0e0a245af82dd08b62db417f8b5d011e0bbc3ed80db22a11f6e177808f01fe019c69942ff81fe1ad45ac82af05fe0bf431d80f51a5a2da210ac0ff0d6a2d640f7823300ce071c7a58b5d05ae0854130828916be0b2c78682af04761ba43768d6f1a7637841b78ecd16ca116c5b682f501be449c04688670fb62d540af8d4e9d9b019c07f8f4b16ba1ad45ac821505122d7c16b81ef04c208cc0e38f0d04761ba46b78eff0bda3cac5b685ef16ce34dc27b8edf0b6205b45a9917522662d5210ac06701fe3d2c5ae82d7038e1ad45ac81ef046605dc43e807f02da2dac5b18019003e00d45a980df1e360d3413282f516be0b2c11d8b6d055e1ba488288ed0dc6105c10a8ecd07ce23ba795c2f51612124c01580de9e1b2d6c1a6913483130dc40c5414d96da18f423d80f50b620b3406e84f70312) (q (ReplayFast.packedGroup 6 0x84013802d0172037c2eb82ab16ba0b3c5af85c7061b18cc18682588baf009c16680210172037c6e1802f003600b47fb8dd30ba2097c31982590c720c341d7914d16bd17462e885d69ba700bc013802100363fdc6e180b909be048c26d8e43160f0e3458383889b872d6c16e82d716c22d741bd8b5b01720b745b082d716ba0b7c5b686931d7d36e61bd8b609b5732345ae4d9197c600c420d4d798bde2d722eec32d0bba3f7a67bc47b090211fc5b48b6516ce02443cd4c1596ae03845af81b9068e0bcc05c82751a421cbc1d28c15029634ec35690f716b2171c7944c15837204340018f0b228a37a2605c55503b91b460e0806101e61b4428186a70d561cdc3638151029613dc004801118122db47ee8b6508f21e243d685b11e622d72281c0f31d3a2d8c6f98073085210cc5b28b6b15c61734281841a8da3070403080f30002001c001803b02962d643688da312721d042d8878916ca17645b68c0988f60b846d94bc980c603cc13683491c3a37243d681bb03822d5c5a9816f161739345b5494b85c637c2476c26b21591b2e24980b905d245a400c86ca8b532d6c5b281ef0dca1bb469d8dc909020b7c031821516ae12645b480f311da2dac0b885a916a636cc1a68c1491db03cc5ad8b6503de1b943788755042a2d5c8828c170c7a39fc5af486d85d2374a417c7ad16b91f263788d930e821a9c205800700ed0c4e16d9076852703cc05c85b10ea22b8421487c916b60b9413f89391e623d4c12c831316b22d7424a848d03da0ab401d8b6d16ce0b6c2f782930dee1aac13980748f931d4457085b108f203cc03280b90b6a2db424a82e90c66396c2f68b610f92385c06f8b5d011a07cc6c88b548f930b740348b5303822e8a3a8c0b9042a0a245ab8e8306062d9c2468e1522d22d6c17487508e0b08545ab830316ce123404880b90e0a2d7c0808e150c8e2d6c3a8c5b516d91c162d887050e3b1c743a7c26f16b11c7635a80c91e5209a45ad4705a2ba18ec10a8b570b5216c423c80f300ca1c145ac86b5019205c47948b5316b60c141a687070e0637248b14705a2ba18ec2d8821516ae0c0c5b3847901e6019403387050e3a2d743a78b6d0b6a397c5ad474f819212342fc905122321a348514705891a024423c80f300ca02e406f870516b616d45b682ef21ce2d72382c0b9216e0bcc5ae8b6d010e0abc80d4499836a2d9410a8b57090e040c24c8b6b0b5215fc2628e3d0c922d645af826f042a2d5c3248b5f01e219145b682d5090238f45ac863b0206019403380b90e0a2d6c85b8b5d0e3b021c1578db88e0b19245af864516da0b5471e8b5902061c1224cc103090e06d45b28067017238f45ac849916be0a2473f8e8316c6037c70a83c508460ba45ad8b6d214242aa24cce3d16b2040c24381b516ca08545ab80f122ba12646b3826105022d6c3828b6d1ce219145b084c5037642742bc90f50dd91c1610a8b5703de03c403380b90dca1bb46e486df0e0e1c141828b5d22e63c3c2bc8b610376077224cce3d16b2040c24381b516ca019c05c8b63084612645b3809101be09bc38e8b6d220a0a04489471d85f22d641778b5d059641c235cc809081112660da8b6516c6108c8ae821516ae03c417c8e3d16b2040c2438067017209bc24c90b705022d7416582af11d912665b2847d0112019410a8b5716b644145b68e7116c206ec6bc909c836b08540da83cb07a616cc081849902f614545e445b3803e1b2c5af915d042a2d5c07883d316ce02241e58b6307aa00bc05c8b6908da117c23b85b316d615f421684a9105e1d443a787490eca388458581b9036e2d8429e8b5316aa397428a81651e0642022d9d15d042a2d5c0788ef30b5217142e68b6d16b618f4031876504d2370a24cc471209906d683681b5070b17345ad423981720b3416a86b8836b124420b851516a6143427b906d0b6208545ab8067017206d45b4823901e616fc2e28d2916da0b7c2d987c509322d545b0826122e202341c2812100fe41ac6b280c91ed11ae68b48b5e893341b42d88491082e13dc28a8b53037212645b080f3107e16cc5ae86b916a908e60da8b6908f608e224cc34f1816441a0dac491082e14540da823996122db211acd7b184106d610a8b5716a606e46d540b9836a1c745ad8c0916d203cc05c823515c208545ab81d303aa073c5a98b6116aa3c2c16e834f010a366c24c8dda846b02e46048b691bca2d940aec433085e2dac7288b62817330245b480b908ee2d9c6f28b6502ba073688d8b6a82bb1c745ad8c0916d207545b081d316a60d3c0e48b57039e3c2c079857d1bb502e689a8c0916d203cc0ae823515c2449c38e8b5b18122da407980b9036a0b746f28b65069e1f1437384f704c221b205ccc0916d203cc6f28b650e3a2d6c06d8089010a02e45b38b5507a6072c0e68b5316c21f1427b8416846b30245b480f30e3a2d6c11a8085000200245aa81cb039a2d4c5b08cf71d2d08d638e8b5b046a0b7489a423598122da4079815d0e3a2d6c0da894a81e703bc079900a82bb16c411a8ae1042a2d5c6f28b650e3a2d6c06d841d1dbe13dc5b3808902ba2d4c3e49134846b16c46f28b650e3a2d6c0da80db046a106476f83cb16ce2d8c044803d04da380a11ac71d16b60b7411c823516c243747664e2584da1a626f2d12718122da423c871d16b6) (ReplayFast.packedGroup 6 0x2e40ab80df01c206245b0823916b6046c5aa80b30b6a12042e78b57036e10122e7c0e1042a3c4425ed12d183a2b821aec53f004e008405c815701be03840c48b6104722d6c031811b16aa021408f811d016600bc37c872d0bda23e45b385cf06ba12f432e85f7077e2d741a3816303e638743748dc91ade1d246d98295030e1a3a1aec0b903120d745b045cf8172047408f818916c21cb447c8b670b62173c3738b6491f317d41ae865c8e5b1be40ab818916c2047c08e881520dd1b9e29f8027004202e40ab80df01c206245b0823916b6046c5aa80b308fa10140db8b57042a3c44896869915c1101603180850dce1b0486b83471af6101237cc1890d262d82347c5ed0b26110476083c916c914fe0ab811f023a00bc29f8d2916c914fe01380b902ae08e45ad853f16da45045af91690c2514fe08e811f02ae08e45ad881503122d8434986370c8e09a45af435d8d1e0d741df415784722d6c0ab849116ca14fc8ac461384da2b820abc157075312445b24157890e2da411c8b5b0c26055c5ae915903e61b942da86f10e820ea41e486bf891a2d9a309c0f30c2514fe8a08b5f04da4344570415788ea08e45ad811b16aa02cc0ab81b716ae12542488487042a2db45b28b6915c216d48968e2482af11d4065818916c208e45ad806302362d5404280b30d8236cc6bd87631b6212545b681570916120c5b28b690b6a0ea400986e504c245045af853f0bda361c30a453f805a0dec15543a988ea102c3c4842722b62b820abc11b16aa0214059847504722d6c031849516da36cc6d886c11af606245b08b6709222d942da83c90816055c2024189875212541d4811f023a205401380210172037c35f8d97075219ec08d8b55037e08e45ad811f023a0434017802d097a14fc5b3872d1ef234d45ae853d031114fe01783a90e122d9433d811b16aa021405981bf04722d6c031811d023e009c01080b901be12f4361874d0d7e365c086802d07921be47bc8b5d06e214fc0c546f980c602e42f684410a7a23e432e85f70df123e634685170aed1cb603185ed0bf21be681c8b5c897b02e43848b6508f22da425e847d16cd12f637c84bb097a114c5ea861b0cba145c2ba47098a2a3b0235fc3a90cf6046c5aa81bf04722d6c0318085023e047405980c10d7e11e423b8b6516ce14542e790d88d7f00bc08e811f0752046c5aa81bf010a02cc11c8b5b00c619ec0608027004202e423a80df0e121bb40168b691c52040c5af8ae104d60c1431d86bf16ca11f45b386f90b621acc7358b5c8df318cc31b85f50d1a197235fc5cf1d0d19ee01080270172038407980df09122da21d4c021004e02e41d4867581c203cc06f8613890e2da21d4cb6d02362d540df823916b6018c04280b30752184c3608db31af636c433a84f70a2a2d942da841100261afa33ac23916b6018c08d8b55010a02cc0df86130d8235ec017841b16ca16d41a4885718be45041368b5916be0a0c5704613823a046c240847f16ca2d9c6a190d887532db411c8b5b00c6046c01785b10c2619ec33a867d07521be423d848116d234445b246f996aa06fc04280b301821b7c4fb81bf0042009c05c80df0aea15e40f481dd16ad0ea608d8b5504722d6c08e80b3005a3de45ae83490751184e5b6811b16aa06fc11c8b5b00c6021408f811d01660434017802d0cba164c7bc8b5d03e60dc430982950bde2d9c37c80c11b2e062c29e8d348df3047408d802f08f612045b48b651a863442309c0850166043437c8d6f1b2e1aec0c5848108fe14f45b28d4116cd0ea60df839900c60214146837118420e244dd86ed1b921cb46d98613075108e60ab82388bb70a0457085d384fe44ba11cc11f023a00b412f823916ca09f62e985db0cb908e608f811d005a097c2e88b6d04ae08e41408ae1090e2da413e912e847300b412b8db9004e008405c80df01c2047c08e802d04be17445b6848100ca095c130811b16aa021405982391ae200ec2ebc27b16b108e601380210172037c0db8b571e223c6489740b3859a08e45b6802d1b8602cc2e3825e816708e45b68dc30b8e0cbc1a3823916da175c6e180b3059a00b412c826104fe2d7c16782d316ba2d842fb835906b619745a9812316aa23e46dcc28115c123e66e5803b06133ca45ac42398bae370c166802d0c0e0b545af82391d460b6613f825884730b545af8dc3059a00b411c827d84fe095a11cc5d705b62d742fd82d516be0b845b0823916ca370c05f80bb01660b34086802d068e0cbc1ac835b0cba2d4c26f812316aa09f42d8824f05b22b8424c830b16d10b663f3814b16c634ec6898c030d5a2da45ac8429220509f612c893904c209f45ac8ae10076372a11cc5d71b860b645b3812d16da0b8411c8b60825b00bc016812d0bb217d41978de48473009c166802101720b645b3848b01be175c6e1802f003600b416d82d504722d745af85fb1e3623e412f82570bb60c241518f951efe05e247cc2d916ce122c2eb82db16ba17ec017832f11f10b662eb8dc3086e36e419782d916c20d646f88b6d05aa2d7c57185fc9be32d4c01785d91d82136c26b812485b30cbc2eb8dc3005e0b8416c8b6d16ba17642fb8de5a0be3b026e9c021004e040c7154db9886e175c6e182cd005a097c0968ea28baf370c2eb8b6d05b62d747c282e11b71175e24a8dc3059a))) (q (q (ReplayFast.packedGroup 6 0x2241e486bb0d7a1d2401e803b08762d8c5ac84591d290b660a48b55025a2d940318b53016604344a4873b011210945b38b630a8a344a155c0b3021a25220c5c14916aa00bc016808701122d740c58b66847316d48a081888317123c2fc82ab0322115a0c4ceb321aa10420a4c2d916c2009c2e78b5f0292008405c830d01be08e45b6818916b6018c0968b6516a61a4c0c5847922723c445708b5722621e2a0c5c23916da0b645b08693004e173c5af8149004202e48a8830d01be018c5a981bd010a060c03080b3021a00bc00d86bb0da6176c1a383c106de3fdc0c581250a7a136c81845db8b9e2d7c8a886cc85b3173c5af818916b6018c5a9834f05b1173e11c8b6d03122d6c0318b53037a02cc01380b905d219ec186916917462b82186c23922b10b660a4915103122d6c366812d16ca018c5a98021004e02e423a847901be2da40818f1115c2213c5ab4149a2a208e45b6818916b6018c0c1904516a606f40968b65021a00bc05c80dd05ea0bbc5b08b5d069e0dc40a486cd031611f423c853d16ce2da422b862d0aee374426d8dcc847306245ad806316a606f4042812d16ca02cc2da848105b20c345af915104721b5c570834f0b9e2d82186c2d901ba04b45b2818916b616d40318b53037a043405c82e305ce2d745b0917906e20d3c27b84fb0f3e1b5c5b586e901e61b4c5b4886b03150b6633a806316a606245ad834d0dad06260168189061a45445af82e505b10c360c181890dca018c5a985db05e20c345b045db8dce2db4042806316a606f4059818303121b940968b65021a00b405c825f04b20d1c19785db1b8a04945b484f709f6137c5b584870afe15ba373c08500c62d4c0de80b300c2060c0c486e5018234ec086802d05e6097c1a3814a8dcb04b45b2806316a60084013802d017211d4240847916da2da417990991c52097c06f832f0206049457084df09b630548184189830604b45b280630042009c01680b903120bc433a86e504ae0d1c197812509be136c36684750902037c5b6869320611b963728b5f03120bc433a806316a606f4042812d16ca018405985c716da0a04240827b15c21d945ac86a721ed1b9601686e504fe35aa372c08500c62d4c0de80b303120bc433a812d16ca1b945b48479021a0d1c6cd46e583120bc413f8dfa8ceb008401380b90ce906260318183208a00b40c4915116be09fc6b5832f06c906265b085c716da062436bc12d16ca1204366c06316a602140de868f821a02cc6cd430d837a021403080b3021a030469d8189029504b6096806316a60c340a745cf85ce0bb45af8b5d22a209ac41f430d8b9a0c322e4c06316a6008401380b90b910c36017830d08311726739810916c238541a78b5a8a7f18ec31e8e5b16d90e1601e80f31c5a12ac5b384591a350d761c38b5c861b04b41a3806316a600b406e825f029f0d345ad412d8922018c5a980b3005e006c05c8417083213dc2d8812d16d2053c57082151ba6040c5ab807f037209841268d3316b5053e1868b5f22a200bc20c85b1082e02cc0a78d3b1b1e0e12186c12d16d200bc20c84170042009c05c830d02121e6c4368e170f0d04b601784190b62105c05980f30a0a2dac0da8ae106ba053c2198b5f0d9e34ec0968d7b0d5a2d6c039800504850d7601784170a0a2dac059814f0d9e34ec6bd84330d5a116c1ae8b5a88b7454474e8405a17a2d8a096c027005a02e418682e51c2a1e6c67b812d16d10d7613588ed000a08ea0a7c06316a6043427b814e861b018c5a9810d005e0c3417282e705c62d6c5b08b5d082e106427b85b117ae1b34610430d80c62d4c059810d005e008401380b901be03840828b570372366c0428b550242048c694412d88ee2db45b385d9025a0c320c4c06308b5055e12f841f068e13dc7af41498dae1cbc1a78e3e80c700bc0a48b6d080a018c3848b6480c7055c0a48b6d05d22d7c1798b5b04d20bd45b082ef16ba39ec0ab814916da0bcc5ad806302362d5417a8b6105de2d741b881f305d22d7c8a8835d01ba0214059810d005e1ba46e48d6f0da636cc14a818b08fa17b40c4440582922db408f811d102905260ab814916be0b9c17182e516c22d745ad84050dd214fc2d88349184114fe20286e902ae05245af82e516b60b9c5b082e316ba14fc5b283490f3d14fe0ab80dd1c71101608d8b5502ae05245af82e716c20b8c5ae837105ca2d6c0f9835d01ba02cc086802f1ade1b4c14a818b0bda17bc0c4c53d08ae2d9a0a4c14916b60624570827502362d540ab82f116c20bac5ae8371080a454437a85d6880b046c5aa815702922d6c1788b6105d62d741b8818915c2047413a83891219062608d8b5502ae05245ad82f116c20bac5ae8371023a0e24064801b1cfa454437a8b5904f224320a4c1570192006c0c4826104d6052211cd1510b6a20748958b58831300bc0c4847b09022da411c8b648313018c8a8835d02ae046c5aa8085023e0474059802f0d8235ec0c48b6106ba046c5aa808502ae03740178e5516ca16d442b418981ba0bb45ae81f30dca06245b2435d82ae0374064811b16aa047c08e80b3005e008401380b1036e06fc5ab8b611cc6085478d82f116da2b845af8b5b04d606245b28c1d0856455a0c4c5150b92107a0abc02f02ae062472a8b6484731454688418986ba2db429f80270042) (ReplayFast.packedGroup 6 0x62e24b81531e2239b20c4cb5f04ea2d5c06491510b8e3ca431b863316b217b487b90eb0d4e33fc3948347221a30541d0906482a72d7c32284890172054c5b5818b1ffa037c0478b5d03122d6c2e3818c831309a45b5818b0c8a12240c486b30b6206366978636831309a416891510311062e8a882cd05ea0bbc1798b6116ba2d6c1a482691c3a06266e48d930e0e1a9c17e82af16b238f45708079086210ac5b18b6507962c220a9c6450912054a096cd7715c102c63228489021204b42d884990b8e17145708b5b16ca130c262916504da10ac0588b6308c62d9c23e83c908161f243a086b30d622d7403b894b1e1902c601e83c5017209b46a3807716a61a9c03487370162018c205412d89120424322812d02a715fc262414984fe3d4a096c4890c8a34bc68e412185ca04845b282590b6202e42e38b6d19ee1f9c07981239bf62da2090c2e521f904368478f1e816735945aa40b1821221b2031c02100520064015809116ce11f45b285c51ee1008605c8027004200bc0318b53025a2d940a48b550242048c0588475090211f423c8b6d16ce2da42a2845708a217d432e868d1a2a15cc5ab84b105e60ba417a8b5b16be2d8424c884f15c102c60a48b5500c62d4c059810d0042009c05c818d0162054c5b6818b092a037c0c48b691e2238dc5ab885f16bd0626058815316da062c33a818d00c62d4c059810d046a06245ab4235846a02c433a812d16ca08548968ae10dd604b45b282ab16b644b4013802102a62db484b8b5f046a08545708d5f0b62018c5a980b300c2063405886750316392424a814916aa00bc85a840916ce004c2a2874708a108d60a98b6d05562d6c0108027046a2d5c10a909715c209ac5af42358162054c5b6818b0cea06340318b53016604340c4c1b91291054e0588675031a05245aa812d16ca018c5a980b3021a008401380b902a62d7c71b8b6903122d5c0dc879515c245a42468b67011225220c4c18904c202c4010814916aa054c5af8e3716d206341558b5b016604b45b285b5004e085478c8105225a2b842469085062e3c8c1338b670c761cfc5ac8763057635e430a4189816200840a48b5502a62d7c71b8b69025a2d941558b5b0b6a19d40c6806316a602cc0c481b916ae085425e4153825a2d941558b5b0b6a02c433a818d00c62d4c0598021004e45040c481b916ae08547538ae1227a2da2058c18d05562d6c0968b6500c62d4c05982d901620c345b685b50f8a2d8417382ed16be2d748a091770d662da437887411e4a424c5b38d1316c502c606e818d05562d6c0968b6500c62d4c08680b101e645445b48b5f0b920ba4171815316da2d7436785b504690c360c682ab16b6018c5a980b3021a0bd41778b6116ba07041a78e2285b306341558b5b02922d540318b53016604342a28b6701120b641868b6d05ea2d840e08e0e861b0b640a48b550a8a2d9c29e818d05562d6c0968b6500c62d4c05985b50f8a38645b085ef05da2d7216cc0dd031a018c5a9810d016203cc8a88b6916be172417482e302a62db45ae86c90e920c320c6c2ab16b604b45b2806316a602e427b84fb16d6063407991510cea2da45af80dd0afe172417482e30ade2db45ae85b518421fcc186418d825a2d940318b5309f62dac27b82ab16b605245aa80b30042009c16c81b903822d5c5b0821509b62b845b6818d1d4e2da4896826d183906362c080c901ba34c40c68f7285b3018c5a982ab16b60d340318b5309ee02cc08682d907822db40c58d9a87830b640318b53016604346cd812d16ca0aac5ad85b50c0e05245aa802f0042009c05c8087011220945ae8b67091a151422b80df206217ec7d342d985562d6c0a48b55025a2d9401780b901ba0b64043808916ba2d9c177854508ae2db42bb85fb0b6a3e9c41242d980c61a3c5a942ab85b20bac5ae82f316da021c05982e516be45440318b5300c20bc45b081c10d861d3418687650db2037408680b905562d5c4a481c109ee15bc2bc81dc861b05245aa812d16ca14f42a287a116cd0aae16c82eb16ba021c05982e516be45440318b5300c20bc45b081c10d861d341798b6d01ba05245aa812d16ca0aac27b84fb16d616042548d3116ce14f43d042ab85b20b945af915100c62d4c1788b6103820bac5ae808705550b660a48b55024604840318b53016604340108027005a02e433a830d05b22db42e8818b092a097c06f83471b8a07045b0869309ae176c81842d9861a0b6433a812d16ca018c5a9810d005a0f0457084290b9e16c4207873d0e8234ec35885d32296095a2e9c12d16ca10a413080788b9f0f04570812d16ca00b42e7430d861a2b841e0c14916aa048c017801b0042009c016828104ae09642e0906a861b04b45b2806316a613ec5b584f705b219d40a48b550166043401680b907820c340dc81c116ae2d842c084db0ba615b42edc1910779174e5b682d902922d540918121025a2d9401686910cba17042e7c5d304b1136e24a86931e4d12a6246911e878304b45b2842902922d5401780b9011200045b38073091a151422886b10ade11643aa857909510c360308d9b0d861af41a38741000e097c2d8878885b319d40a48b55025a2d940318b5300c202cc086802f0042009c01680b916d23a9c2438b5701be06e40818ae105b213dc27d8b6b0afe15bc29e854516ce)) (q (ReplayFast.packedGroup 6 0x23c45b685b516ca3b7c11f8b69109a3464238423f847e0b8c15e830e847f03cc4788b6d02462d6c2da8b650b623b7c5b3800d15c22d7410a8f2d16c508562f7849708fe00f4217845f078e0fac5e5859f1cad077603680df00561062091c27f05ca048c2d8827f1e622d7405c821516da0b947a981dd16ca00345708ae3085212343018b670bde0034570893916b209fc1398930842b09fc1728dea83bb0b940a841b79fc600ec6c141b5840609620c9cf7f16c1063628a8b5280c30abc1804011897a064a006c21516ae06dc5a98061037212645b480f3001a09841448281050e2d7c5ad8b5922ba0d3462f86ed1b9235ec69d86df0e0e052c185830500121274360400d893206345b6800d16ca16cc584400d89322da410a8b5706062d9c01080b9001a02145aa88690a8a1e12006c35516be45740db8b5300c208545ab81b909322da407984791b66368c3b286d9001a13dc0c68b6d06062d9c24780b903ba15e42b785750a8a1a4c7858e9916c1003610a8b57036e2d4c24c8b6901e60d545af915d08f206e4404800d10c2217c6d2842100220d1c5b1841110fa16c4064825d029d00361aa8b5f22ba06dc5a9849916d211e410a8b57037203cc40481b516d606345b6830316ce123c043800d16ba104417785f90b621c1431941b588f206e421384fb07a60034430418d86aa2d7c8ae849916d203cc10a8b57036e2d4c0dc806108f618f40da8b65031a2dac60b84fb20f506365b2849916d208fc5ad914103190f4e21383d286ab08545ab8e8309322da407981b716a606e4030810106aa2db423d828300fe2d6400f817b07b22d948b68b5b069a0b7c6a78c5e87b312645b481b716a6100411f8da10b510d5624c8b69042a2d5c05c86cb06aa2d941818b66836f06dc24c8b68861745440ee41b7836e08545ab830b0a2a2d9418190b316cd0c2e0db80b906162d7c1448e7f02023a0c1ec835516da141c246851516d6454c6f043d9836e08545ab8b6706062d9428583d916d50d5624782e922d106de01080b902ca12645b48215036a2d945ab830316ce06dc1858b5f10ce2d6c73f8b630202024407983550ea212341d390d122d20b3475941b796ae02e40db8e9087b32d9c24b830b16be0a2473f810116c611b4789916f12510c2e18581b516c90c2e185842722b50c2e10a8b5708f201941ec915d01e60c2c0068d8887b308545ab857d22b50c2e10a8b5706062d9c01083d916c6019c0278ba103da11e48ae8497017210546d88dc9081213dc0b2834702e20c2c6ce8b5a882b03cc36e81dc87b305c4210821516ae0c0c5b3847900ca45740798b6b0afa0f640ee8b5b0dba1b8436c8269227e1c2c3b290d7060a2db404385b10c7636aa202c19316a90f6610a8b5716d615f41818b670842125c18543d3837213ec35c430b842a0a04048806700420c2c1378b5903ee1ad4026803301920f6485d8aed02f50c2e2c3892c847f08545ab830316ce10040b88b53061636c411f8b5f07a62d8c1d385b10e3a06321e9c0670042013c5d081f70e9e06321d3c4790842387a11fc4791cfe04041418fc316c62d641a38421078a368411f840a861705c45a98281042a2d5c1818b670122019405c84d707a62d7c8b4810105063f0c77e8b590b620e9c1858b6087a71b7410a8b5702e22d4c0dc847900ca03cc01082d51b6607640428e30831b2d9420a821516ae0b5423c806501e60a0477b870b02e22d4c0dc87c30d81055e5b28b5b1a7e45620a8c27f1b2243f20a4c0b90922054417284a9029105467798b6b0866124402f8b5f031a107c27b851517c62d4c22d86a70d621aac363875507a6098426b825f02ae0d1c5aa8151017a07045b0853f070a101226bc0f305e20bac1798b6116ba2db40e0808718110f4e12d8259068e0bc40a881c116c106367798b6b086603cc01883c307960f4c5b18b6708ee06341308f3120922d745b6863d179506361e58b63007a0f4c5b38ef316d610cc24880f300ea38b431e8b6d05e6063225ec36f1d490c265af808f048e092c127827522a212f45b082d309ae0a8c156868b0611135e886834722a200841b7832b1d4a1cac39786ab1a42128c1af8b52897b075c037835902f112a6254827f1d3d12a649c8b59007604145ab810916d2017c07080c9221a09cc038827f0d56096479890e516ba1eb4709906488af08041ab825e8783008405c84f709f62d4c1ac8164874b09ac8a88dfc861b17145b642d996c600f4219826b0a7e38b43ed423596a60704708418d8d621d54353873308ee15c45b18f13007a38b41e38e27087a18ec8548b6c8317163c2d7418980760b548a88c1d00ea2d6c353806b1b9e02e416a8eff183a2d7485b8b5a82a70bcc2e38f52816302c45af86450912125c05c8153018603140648f1102062d5c570818916b6062c0c68b53046a2d7416c830d03762d842839160861b09d48a8830d16c600f457f8de90d5a1b7c605430d85a245441a3883d16b207e413a805f0042016c5d0803316ce0f2c0448b6508fa450c6ba86c10b620ab43978637074a0a8a16ccb5f16ae2b845ad818d16a60aae0108e3a846b02c45af849702a63c445ab810315c21224322818916b606345a9818b004208d41a38e3a846b02c45af82d104ea454470e883d0dda364c5ac86df0d4e01c401e8b630a8624120c6c34d0f15) (ReplayFast.packedGroup 6 0x10a404d803516b60b4413591511a7200d41a48b5a806b026c0068ae101ae0b341798b6d01d62da40918b6500ea16c413a803480eb0034570809b22a2035c16682f316da0bac5ae80eb16d2048c5b2842900ea2d6417c912f019e00841268b63007a09d400680f315c1048e0758b6901ae0bac5ae82f316da0b3406e809b22a2003457090bd0b9a2d8c76f803d085e2d9c0db821481e70774357870b1ded00d617c800d15c244bc31e80f3006901d601d8271055e37d403a40eb81ae0bac5ae808705e22d841798b6d059a026c0068ae101d62d942e68dad1d163b7c1eb8b6708fe17bc091827b1c1a0d1c7c9835716a6070434e412396ba45440068ae116b209c437940eb81ae0bac5ae808705e22d841798b6d059a026c8a8800d15c2017c240818901d62d9c7f883cd08c6344c2f690b107f644a402d86c116b21bec77f40eb81ae0bac5ae82f316da026c8a882f90bde03ac130827b21d503ae06b82eb16ba0bcc5b685ef0312048c067809b22a20be401080eb21d6093603581f700b616b47068033045a0f441e78673064619720c4c0d705d62d74166809b001a2b845b1803d084a06240dbd151001a2b84130827b00ea2d6435782af21f506260068ae116c6109404d82751225048e06b82f316da120417582f116c20b3406e80cf00d6026c8a8800d15c216c42e585c1049a0954128812316ce05445b1803d078a10940758ea882a3054c30c8ff082472db42408b5d010e0be40068ae1086e17bc30280eb121624c42128b6302462d6416582af11e9048e8a8800d15c2017c010805b0b5a21c4116822b064a0ab4488839b1ae903ae006827515c1035e035809b001a2b8405c80d716d2369c5b3812316ca09d4075412381ae2da403580b9090a037c01585cd1d1503ae06b8b6900d6026c05c8437090e42dc06f8b5d01622db42f780eb01622db4243809b001a2b8426291670312175c3e340eb81622d748a8863b1b7a18045ac827b0fa9035e04d82f9001a2b8406b8b6501d616c42e38b6d225e0b5431e80f304ea00d68a8800d15c2077401a8007007a00ec3c48b6316b21cfc2d681f70e1608ac156830081e7003457086a70e6e12ba075c0d716ca026c17c800d15c202e47948b59007609c40ee86af0e163ddc07591591ea503ae06b8b6501360be47948b59001a2b84138803b03ba1abc3858f7716da454417f863b00c22d740758cfe80c30b3c03040eb80d6026c17c800d15c202e485b83091df22d5a06bc00d15c217340a4409b96be026c06b8b5b05ca17340a840d7801a2b8413680d716d22d7c04d806d0246003457080b901d62d640db8b5d0d661ba46c98d6f0d4e0a440798b670122037c17482e716da2d8423d8bc881e703ac5ac81b716ba2d7c09186b30dd235bc6c986a7052203cc06b8b69013601b40068ae1017210dc23b8bc916c20b9c06f87d30b7e17143028b6d0bde1f52148c1f301e62d7c04d80dd0916124c5b38b6d1bde0c4a0dbc0f301ae2da45af809b00da003457080b91c2e0c0c601848b0c762d8c5b3803d085e38b2075c0d716d22d7c04d806d0246003457080b901d503ce06b8b6916be026c0368123001a2b8405c8261050a09fc5ac8b5b01d703ac3538d931ede3dd45ae8b6d0926385a075c00d15c203cc6fc40d796be026c0368123001a2b8405c80b10c9212145b68e1716ba0b6c06b8b5b03e603ac1308285047a2d646c9803b0d4e2bfc6968b5681d702e404d848501ae2d6c0368e1716ba07cc32480b116da048c18b831105ce0ab45b080eb0dd235bc189829116ce2d5476f911d226503ae00682c315c1035e13f82e50b9a3d4a04dc09b0c92035c5ad827f21b5035e04d864901ae2d940068ae101d62d9c0a98b63084a2d9406b809b0c9203ac5b3815316c60f140588b6d05260aea0a9c463098503ae5b2809b01622db4240864901ae048c0068ae10792054c0758b57036e102c39c82bb1ade098418b831105c60ab45ae81f306250aee2408d8d215607cc5ac894b16b906de0068ae1085613142c28b6a82a7026c0588b6d05be2d94240864901ae048c0068ae105261a648b384c48137035c5b28123001a2b8405c8b6901e610a423c82bb16ce381c6d8875301362d740478e1516b606dc31d864709562db478982df057a300c1338b5881370a3415d8b6716ca00345708b690852035c05c82d716b609fc57181531c2a181404d8b6c85af048c0068ae11c0e1cfc6bd82c384da1aca15dcb6516d211e40068ae1085203cc06b81230172024470a8b5b058606dc16b8b5c836f048c0068ae101720b8c70b8315062e01a415d826116a62d641a681b685af0b5c71243058f5a3724610430385c638ba161c0d70172024470a8b5b16d22d940068ae10c8e2db416f826d057b003457080f322750a4e006861281af048c5b280d7210a0ab409180d708ea0374478831716da18ec15e82c316ba2d640f886fd0bde1afa06bc0dd01ae03440068ae101720984142827f16b22d6c01d849516da3dd46c986a703ba38a45b441dd8852453a091c12316b607745b285b516da02c4323829316d107762d881dd16d2213468c8edf08e1077624881dc847f125c217845f1c5a0f1c8a786090d4e1ccc21e41dd801a2b8411f828516b200ec0918b5b04c216c405c857116c610bc8a786a71b2642745b082e703b908fe0918b5b0b62))))) (q (q (q (ReplayFast.packedGroup 6 0x7a47b583a2801700d45af802316ca008405c8165016a0d1c00380e101960034570805f046609ac16880630b6a03ac5b68b69021610a40f481e300f20e943538d93047615d400586930cf236cc5b08f41037e1012031c03516be0b440068ae104d6008c5b280210172059405a8347000e03843f386990482450c5b184291b2602dc78886a71c0a2d5a01ac02316ca008405c8165016a0d1c00380e1001a2b840848b69085200d45b0835916b609b403c86a71b2620d400380cb019216d45b6869322d500d6003810516ae04245b4802316ca008405c8165016a0d1c070800d15c2017c0dd803516b60b7441e8b5900c616c42da8b6d0c8e0a1404d8b631e0a3a745b386ab191a20ba04dc5ad0bd5018e00380e1001a2b8416e883d16b204145ab81bb00be1f9c5b18c03060a2d7201ac007020a2d5c0dd802316ca0034570810916d210a401080b902ca02d41a380e100be12a42d887e71efa2d8c5b38fa302b61a9c3558b6d0e52371c6044023804202e40b280b5000e032c0068ae1004605bc732803502163c148af4035804202e40b2800701c2032c062800d15c2042469e8b5f1a222e2c70d82d30b2a19f40c98b5a8047001c00680231e220602011c007001a00d40118b5e806b00345708b6b0866008405c8165068e001c070827500f21c6c3564023820a0602003c00716ca12440038b65001a2b8401a8b5b0162008c5a981c116c202e40368f0f16ba048c3538d931d19008e059802316d2018c0038b6500da026c01a8b5b05a20034570826b004202e40b2834702461a9c6c98e1d047609045ae80050b62023c86c8e4501be2d9c5b182ef047e2db2091c0b300462da40038b65001a2b8404d803516b609ac03a82488167008c5b4800716ca01b40068ae1013600d45ad826b22a202e40598b611e1e2d7409185b10d66364c353812d0a162c2a096c00d15c2026c01a8b5b04d6008c5b480b9000e2d9403680b316c23c3c5ae81230b621acc6c986a700ea2d8c0588b53037a2d54046850d0a0a037c871851a824702cc5b0802316d2001c5b2800d15c2026c01a8b5b0a0a2dac2b882d881af14545b240b38162001c5b281c1031902c60118b6900c6001c5b2806d013600d45ad82d1001a2b841359151017202c45ae80b316c600f421780751c061a9c044800b1b262d9c11d848b1e1e0d245b040b3800e2d941e580b116ba023c0118b69000e2d94036809b017202cc20c8f0f01be105c5b082ef029902ce00383a88163008c5b48063000e2d9404d803516b60b440068ae104d6454402f8087107e36cc2d886ab00ea2d8c1e58e871ae62db203ac03d085e453a011c0b1000e2d940068ae1013600d45ad826b22a202cc2d88d1916c600f40118daf0e95008e0038b65090a02cc2d8841907862e2c03a8b6716da02e4036802301ae3c3c5ae85ef00c610f422c8e530a2a160c3f640f383722d5a059c07516ce2db40038b65090a02e4036802301ae3c3c5ae85ef006a2d6c0f9806301360b440068ae104d6008435986e90de235bc3a48731052a18541b7863b0986116421f853d030e02ca011c07516ce0224011809b006a2d6c168915100ea2d9c044800d15c2017c031800716ca09ac2d88d1916c600f46b8402380c6026c01a8b5b05a20034570826b22a2017c01140d796c2121405c81c103762d4c5ab8e5d0a2a34b42c187150ae901d60038b651dbe16c401a800716ca026c03a8b6100c62d6c16891511a6e13dc3e2818c80eb001c5b2848500da0034570809b006a2d6c13580b91e1e2d7476f85b102a21acc5b18d93007a1a9c47684310399018e0038b6500ea2da403180d716da11fc3ed4075813600d45ad82d122a20034570826b00ea08d45b0800716ca01b423d847716da3a3c5b340d78172001c5b2806d00c62db423f8b671b4e11d404d803516b60b448a8800d15c209ac03a823516c23c3c3c38d3680c7026c01a8b5b05a245440068ae104d601d411a8b61000e2d9403680631cc501d60038b65004202e405a851502c9001e01080b9000e02f406b80f309ee02d40b24007806a2d6c03a8b6901d6026c168800d15c209ac8a8802101721a642158b6b000e0d1c0918b530a0e0592091c007006a053a003c03516b601d45b480eb001a2b8404d826b05a209046c986a70de21cc43a0812322a202c45b68699084a2d8c2158b6b107a01c45ac80070a8610445ab84f7090e34b4793863b0d0a185a091c03516b601d45b480eb01360b440068ae104d6454401080b901ae03cc27b8165068e450a075c5b501d503ce091847d01e62d9a091c07516d2026c01a8b5b05a2454411c80ea81e701d45b48487001a2b84079842522ce44dc26040f380ea2da404d803516b60b440068ae104d6454460e80eb81622db206bc09b006a2d6c006812c80eb100404d803516b60b440068ae104d6454405c913d02ae10a423c8b6d00ea2d7404782ef01be01a45a980eb0f72035a075c1c101e62d8203ac03516b60034570809b04d60b4423c915108521a642d8913d16da10040ab81f300ea2d8417a80eb01e62d4c742808d01222d545b383c90d2641bc1d285ed0dee1d2c14a8187088103ce17a80b9037a06e45aa8b57011a215406f40eb806a2d6c0438479001a2b84214809b05a209ac8a880d780be035a03ac03516b607cc03a40d78eca3e0a03ac00d15c2) (q (ReplayFast.packedGroup 6 0x160008007020a2d7c1698b61059e2d7416a8b6d05a22d6c05d800516ca00443538fa509ee0f0426d8b6a802300d4003400580020b4c5b082cf16ba0b545b682d116b602ec00380e10196030c0068ae100421764684835306b6405c27b84a31f4a1a9a000c00b16a6001c070800d15c2000405e8011000a3c42008c00b16a6003445040059f0200145b2800d15c211ec5b685d9029100160058b53000e003423c8f111141000e00380c903ee098412c867d018a030c0068ae100420d4c438827516c604845af4001800e0314061800d15c20084000800516b6000c130800f06a60d6c13a827316be2d640fb806302422d8a007c26100162d4c00380e101920034570825704ba35b45ac827116be042408285cd16d22d5c5b280150f29000e0058b53000603cc001803d0d5e1c2c35387371b9e002c5a981bd16aa00040028b5b0046003c5af800700423c44009835306b600ec5b2805f16b201840088b5c80c3001c0708eff00c217b431d863d1e022db202fc0071e22002c5a980c9018a030c0068ae1004207dc0318b63085e0e9c1e290b90b6210245b5825909ee44bc26d8b6c8077001c788800b16a606f45aa800d15c205240f3827c8027001c001803d0d4e373c0058b53037a2d54000800516b6008c0078b5f019202e418c8b5d00262d6413d8d6c802707c46ff4003800200145ad802300162d4c00380e1001a2b8402f8d71000600ec6cd8b59068e004a011c021010e02145ae8b55002307fc086400580162d4c149800516b207bc00886a71b260d3411d4011800a2d640068ae100760a4c00380e100e100160088b5f052600040058b53000e03240068ae10172008c00281bd03722d545ab8f11007a1a9c3588d930eaa01cc5b2913d16da38043498347077a38741ae4073800e002c5a981b916ae3c440de8b550526000406580c501860034570802103ce01cc03a8b63070a18f4186853e80eb016c1e5803303da07ec11e85130b623912039c00700162d4c0dc8b571e2200340ae8ae0807b001c0058b5303722d5c01acf1101c200345708e9d00f22d8c896843316ca39445b5400580222d7c149800b16a6001c07080cb001a2b8402f87651b6635c442186a71b92001427b8079047a101c2d88c688047002c5a9800701c200345708087010a02dc5ae8b5510ba1bba008c00b16a6001c070800d15c204145ab81b91745003e0058b53000e04145ab81b902122da407080cb001a2b8402f87651ae21a9c001803d00f225245b1842909ee39945b2400180162d4c00380e101960034570805f16c207040008b5f02122da40088b5b069e20f40078b588023002c5a9800d15c2001c0008b5f020a2d5c0088b6101c209dc5ac803b00461e9c03880091e55008e0068ae104ee2d6401d80070952002c5a9810916d20704070805f04c235ac86f820116ba172c3d686ab0a050006008800d15c20004138826b00e62d640fb8b5a8003001c070800d15c2002c5a98b61038200043f78b5a800300440068ae1000200ec5ac801383ee001c06480348003002c5a98b6103820034570805f000e03846b8801116c2002c5a98087000200245ae801316b207e40398f2b004501ce00380c9001a2b84130826b04ae2d6a011c00701c200340388ae080272d840068ae10012002c5a981c1000e03841a5807480232d840098b5b004600445b18021010e2d740ff808916ce001c06290c516b200241a3800b16a60704070800d15c201cc5af80758296361487b40738016001c006810502f10046011800900020d1c0058b530382001c070800d15c200445af810916d210bc79780728023008c0428b5500120d1c0058b530382001c0068ae1004202e403a8f1116ae052c6ee86cf033a1cbc0084075868e002c5a987dd001a2b84353827500e9008e1a3800b16a6070400380e1001a2b8402f87651b661b646d1802300162d4c0e0800701c20034570805f004202e45b48f1102122d5c5af8d951d422d548a48b6e8047002c5a981c1001a2b841a380230d3a2d7a031c1f710e1008e00380e1001a2b8402f800b16a607046d98da3068e008405c810509522d5c33e824f1b2a1b445aa832b228a362a007c0230eca36cc6cd86a71b92000c0078e9d00e6090c5b184290b6215c45b24023800e04245b4800b16a603840068ae1010e00245ae814b180634ec5b186ad1d39004e005823306c1002e005815f000e004c082800d0555004e00580d716be008c5ad82d1001a2b84135800b09ee018c35387371b26026c05880eb047a004c20640b1801613dc03186a70e6e026c5af802316b60b440068ae1000e03841358c1d16da364c5b484790812004c11d8347069238045b0409b80160034570842b0a0e2daa031c00d15c22d7c0118b5b04d6002c00380e10a0e2dac21580788047002c00380c902be008c5b285110a32080c2e6825e8047002c0af8b5f000e0384064800d15c2008c35390f716b207dc01ac27b04ad008e39b800b02be002c27b800701920034010850f0a2e38ec1018f11225a097c23c85b1081d002e00380e101920314061800d15c2008405c8165016a008c5b2803516be002c5ad835906be0d5c5b082d304ea128c35386af0e521c2c17e806316b207dc4388b630fce16c47944063855a0b4c1a38007019603240068ae101720abc1d08b5d221a07fc1518b5706de) (ReplayFast.packedGroup 6 0x18022c5c17b02fe012c68b4585818e40422bfc16f06cd0eb61d980de82870eac1d680de826b050c09a43ed87e613bc27683ed05850fce269849f05860fcc27a457d8aea073c2a340eb88d603ac23741df83be04dc0bc4573a21e13ba2b8ce8502fd150e0ea80de826b04d4019453f872202c2288c5590a96236a197c32f20fd126611080728927136428844618922124a1aac49906aa2962186c8a30ab227fa02fc05f08c103164de80c513d50aa610282a885270a4c18645098a120d1228ccbd30d2914563b3877d0be50f061e088a30a32158428a451b893e13ba28cc5551409145e28c85171aa114660ea8ff3076d145e3498bd301b22b3228ac8a30a9e280a234c0c91a4d116e21a86048783408c22d41fb89be0d9a055ccb503f604ec29b81e509ea161c02a8469183e02aa00bc01707810e9600b83a48747005c1d143a7802e0e9a149c01705250b0e00b82c282bb005c0ae4149802e052201ec0170079144e00b8b328a23005c815450f802e41a203cc01700f1142e00b8da68a13005c4384505802e18920efc01703bd140e00b8ba089d7005c82b44b1802e12c226fc017209d137600b902689b7005c7fb44d7802e3fb2260c017170112f600b8f4a895f005c70b44ab802e3c62254c0171e1d128e00b8d0e81bf005c06f4033802e00ca24fc0171a01127621a8eb68173186c22680b90f9a081c32882ed013512662ac85571165124e5318555116912462ac85511171123e2c48667205d122e2a88a7688b7116c23fc47f13fd076e22681da88b7158422d446188c22982242c39112ad11fe2a88a0488fb0d3c053801f1a69017e2a5805e856f0adc79e44618a9e22d222dc45b13fd117e75c858a88b7152c50142b7856e1dc2220c09d08dd10fe84580fb062910f6226800d0c02164c72d4435802e175220ac0170432409c2cc83a488230fb427642bd9b320af2207c425194510362c68a8086af0d5c5f48bee88172c9458b8263165d10262128c5484cf099c5f841b38cb613ca055c0ab0365100626586670b120f9c6be40d58b12101c2d08ee91089034e5ff8ccf09f6334a036cc99180101ae1348b1080d30d2c603401781aa034c036806b00d2200c00b852f101e1004336866f0ce60efc41187e1080e101664c8c0106922fca200cd05002d0ffe1388b2687d717f430182ef21fd0f6607f817710fa13d21e9c3ff0b150f3e2c88aab0ab223721e5c9791361067e5df8b85034a067c5ba42b78e020ada1e4c5510a922aa213cc04d04f201fc064883903ee177c3e843c7810602245bf43c5810a36a2066c541091a41d2030c0cd00c10f0e67a863d19990f0668084f287530e744fc43a79f2642421d2c65d0747137c26e803287431c4c1a841138226376a1cdc1c90b0d0a5e2cd82970bfd0e1e5658ace870b342c118836286bf064426f812486bb297454783e715390d662c482110b490d5e1a68c5a86ab156c2ab88b486a716642278604869f11bc437846a867716247a64317889a3a8a189c36b13810c3610282ca861703fc095430980324402182c54b11510c0e017801f02890c0632c865702c6049217fc54f11250bf63158ea285d72274458839d11250b962ac8fbe85bf22ac76242dd9442184451142db8ace07aa16cc50914990b5e1ce8d5485ab409421a42d1894a128454a42c382663f5a0eec66103b90af61688f0681af1124892406780ce035a15dc48f0c690a9e0cf82a68397020c876419b8396066a155c3311ffd0a563378f8a80471514011429380ae355a148c055079a119c1fd41538906054a13ec5451a6909de3298cae802b00545a1842b084e108c5a04015802a09dc218842d169109de6738433167d005600a8ce884ab0bc412e4253a04a127a128c66b080e162411b85ba849b34ac24380c70ae90926129820884870794120c53b0b0d08fe24b910a847b427c0b242398a6a356411ad0f11cd213ba10ac24706cd07ee29b8d5283e7162476b41f18b1216da00ac01519e9079e2d1870f030d07762c686110b71076e3148ea2839b16247cc8779108906fe3058f9b1e9d06de30185fd05de18da0c9ceef0c7d004e3068012831b01642754093812611845b84189854208220c3c31f0675057e1b2836705e206d20abc2f104bd05460a881570a3e3e7c4b5415d82be35a4031904f18cd056e190879882af25a40a8c5250a463e7c4b9414f8a723b6a0a6c2130ed21c3432685a28297003432b8ec682931754301412d94be29ac1f28a90821b171c86940f381e6043449a4093812611845f582b517f5048e749841682430bc473b410d926603cc1f1892e81fb016473340f398a224ca056c0f9015903ae02a8e6681c33f246db8f4e81af03fc7a540c5873a2832022c1db0db6011205fc0c3019a07aa05ec28f1ff502ee01882a305520bbc57740b9889a3a0205ac59b001902ce1c38c1e816300b400d822a8137186c34a40798c3e187203ac3f309e501ce1918071827a0d12031c057009a05f2030c38b0779017e2ac88b6807b02442468f168077084c5724035805e1142011c1cf203100860e78d64802b2d0c2178b4a802716247a340118c1218fa007c1d50ae900362268602801711ac003c471000b03f405340038c5e18dc24786028003002c5a9800d0f52000405f8007001a2b840828b5f05a20b4c5ad8b61000a003c138800316b1))) (q (q (ReplayFast.packedGroup 6 0xe441548329064e0ee41c987810d420a2414082f70f36013c2f988c88f3711cc23891550206142a3c0c78b068a104c79d81350f12178c1c583930722196c194832708c21e6c1ef83cf119214c42f69123086e1e023cdc72b07721b0c79981650e1205e42d88fa08e5b16dc2ed85ff21161cb23c4c3930722104c79d878b068a04d41c586550cb619643c483ea8f2b3ed4238478b8726050416f472fa1161cba3c4c44d11911cbe7ed8315021211ca209c39308260d1432a86830a7222ea384c709083a106c06e80cb00621cba3c3cfb70f0e335c2138cd48f0f108c2168cdc83fb10d40fe808f0df11e160b2817888270e4c0a088ba87af3b7c39c83d7082606da0ffc0dd01961bf418a81ff051519365f3834d188916de2fb87510e5e0bcc14544d989b23f122d1c5890b6e3ba42d145ed8e9215441c38acb0bda193238ec71d14d51d263a48abd1f2d1c7638e89688eff1de478e47658446062a3b1c599089702ec2254755836e03742ed45f78192032c31b41fd8c5e10d42fb80cf03f91cde2cc87368ea30ba418a474f850e1c223a6ca3313860e744f74749958a3e34561474780fa07a40bf4741853e112a365c6c3017a15643658f3d0ece341c89046cb91d2239c7ce88e4817b1b2c79e87670efa02f2365c6cb15811b0e17585590e7d0c1618286c28e7f40fc513473d8c5e1b1c4ab8c7919720acc5d8473b8c061bec2fe472b81b2031c397445b8cae27f424f409798ee2ebc64e8cc1189a025a151d0f309860374151845a864b0c9427580bb0e551ce620c8e871dbe03742c84737a0ba17f2399c0d9018e0c521b4c3b906d20bac38447319676109466f472f862a21ea396cd0b0515181620e907d0c091cae32c844b09d517ce06b8bc7006517b63068ac88bb70a8c37e45a58bda176c2d28f9d0be51ca64fe83a683fb166437c81fd0c6d112e22586028c571824315471d93a61abc5348ecb13f51c6e1f283e712dd1c561f283e715151c36737870c8e0b3cec21a46f38de609a438246f38de61c542188433198d1c56597842d16551bce3798b308e27121c26146e780b61b9a384c7130e1210942178cdc8e27335c59a842919a91c362c9849286d31fac1b4842516f6000438681a11789124e559849300651c3e217842919891c365e7842517a11c2e04f84c48e132cdc2108b388c0b34dc30246d7a1be043485846cf881e09a436b8b2d1996108459546c78d9e1b1a383cb2308462c821f0c18b0a060f8222dc4c30912142c068845a8c0b3c5430247058e0a2c942188ca28e0b10cc2168b208e032fd437c46fd800617fa37dc2ef05451be62ff8601012210d21ffc3ff0f962c641358c7087ff324c1ff8c608def2c64643842919091bd602c83fc8de7444c6684095908220cc3fc87d90f7e025441b46f18b5a1b9a377c6ef164a109c59146ef885610cc65446eb8dd609a41368b308dd72c9c13a8c928dcb1b9459346e98dd20d341a48c048dd32fdc64e46d9964e32ac2148cac881f103c36c46e78f6a0ff2372cca5084a32aa370c1ab172d1b7613a827304da316236dcb15162e108458946d98db22c921e9c3d31e791b66590842116451b5e136840f881e10bc2148ca0881f103c65446d19656108459646cf94fe1b3a0c9c60b03251b3e53e8a848d9b03746df46cb95763e7456146c794f62a0a361c8a50a9e286a22fc7690efe117c7a745118a222a9c2a788cc8d8306ac05384b90b0d19d61798694836706cc1a245318cea15442ac88e08a530e7478e447d8a52173a182c5590609110e2988ec3096e15740f4847d088516be2c6861120390fd61fa8a0f0aa628721fac5510aae284a1f7c329064e16bc1f783f50065153679b854c8d7f155c4b843f3918e233c20388b4859f253c2a88950843b212410e83f3222103b616782af01d9086e42483f12222086c1f945cf8a6e13d435f83d90b9d1afe29b84ef030205f426a81e102c91af62ac89168d773f44425820f12991ae62aa88928d6727344e846b1894a25c205ec959144a288405e89ec8023129400846af878229b21eac41b07aa13b234fc48d0d3d0f1e04283c6855700a4155468b81e23882076c0ed0d151036333840c8d5733b4664863d19e11a7632d84d509a613741a24699948a1a3e2a88a248cf705a41454061819e018233acaaf0aaa2342326cad10aa22b0a31acab90aa22b1a09ac65b205204d2319c39305bd04d6193813500ea13aa313c9b30aa226ba30cc6190aa2156446f4619955a155446745a58c3220042d245db8bb6189a316c62d11a61554558462d8aa21564471462b8c162b62314c181022a05fa313ca910ab6234a312c18f0a8d18765e09109170e306230dca3f0aa2287a2f6c5ed151a233230cc801119d0d7e199835e8c2f40144d68557134518565238551144d184e06381648be717cc46a8557118917ce2ac855b152517be4498559138117b62ac88be8bb3176442989368bb715642ab88c28bb315642a888808baf0e2c1dc45d583ee09620afc65902bd174e1d986271ecd16862d08a970aae2ab22e8c5d11562154c54845d18aa22a622e7c1811ace161a2e6c4730726029a2e4c9430aa224ea2e2c8ad0aaa29022dfc17d061605ea2d9c4bb0966037a2d8c0cb01b607aa2d4c38f015516962ab88c08b4315442a98a8e8b2b353480a422b8062007c1154591840e) (ReplayFast.packedGroup 6 0x3b240b1821904421ca432b81fd0602065c0b08b788413399c1048033000f3d6c00380ea841300c41238309041104d67ad847080170e9c01981ff1f720f44005403587260e2c01a406588a6445a030cd592006141c767403587c2000c33985e7006a0c8c032806105460864110909f178e0e8c09a83a4854700d41f080030ce60c8c03282a300c3000c33983231d920864110827b00c20d9c32e8e9b07b501961f080650686000c33983230547060c1258d59200605ac1b2406587c2000c19186730bce17a47648065041609ec1b183990b49058e0018f391d92088433f832305461054125816320063b3a120c4070b4501861d180612081088e00180738686060a02fc3231d9208641118221002d00d61f08003006a427c45d4035828200d41f0800306463b2410c8223044219cc13d836300c2005c1824035806a0d0c1f0800300e60f840018035072217a43398183036604c402f403587c2000c7648323044219cc13d836706c621940e883bd01ba0bd437c80350c0106ce123824b0bb50196001839103663b2410c822100ca090417e4095812a0e441a28655064e0ca412f872b051605940bc856908d212aa1f7c07b09d50f8684d90af1175011e1c883450caa1964193825f07ae011c14543d7818e3fe21e7cb7b179a000212fc25f02ae19d2118cd0d04621a521dbc3b70a310d562ff86010b321142184cfb100a20014053846b01963eaa0d9c2231d921d9402c838b028204c41fc81b307c10aee5dd8ba915d62ee45db913d17350a8e1108219064619fc394836706c616640b1806109b90a7603c85fe84830fec87485030e6d060e19183671bda060a103c02b07fa42520ffc435089600ca0d9cd0b1a92422433d8360829300cc227814883070c8c1b18ec90716378c0c141999f3a431c57241838cf60d9a00bc69d002e19746a68508826b3ee488b41098b1216e2073c9f30aa227b205fcb73148d02f61468183029502ee4288817085e1022001c5e9000502563de80bf02f101de0e2823480cb06cc27982190442116a02fc59b03f9011e845831480070e2c1dc80950bc6000c06280470bce14bc02f80650a761a0c329865509de0d14110828702fa06041fe81c50d6d01961c8839307160d0c02c853b02820fdc37a86c101761cf202fc5e707220e2c032853b0d06194c32a84ef068a088404b40478716000c06285e3012a0ee41c88393008e0d0c10c822120e614ec341865100be18bc84186c70e3a336c5ee84e919c9017e83985db01920374053805f08e60d52023c00307220e2c06285e3012a15e41dc839304c202f431786c718f2336c023853b19ca255c03b8b3d0d420a245d882b5198501de03b86ad0ec2139c29340bd80060e441c585e3012a0e4c07386830ca619542768345017a1a840b9858700fa121c02fc4c31e92017a05ec6830ca2195439681ff036e0c242ff81091a160a742c3806d9a3e0a2a001c5e307160e441c980030416088c110806d017a04d41fb83fd01ae1b2c288413587160e4c2f1800300da025429786c30772039c1438ef1013102f60368003067a088411182190bc60e2c1dc839107260f5c04b86c301ce0a1c04cc207017a1cc204bce6707de0fda036c0030686025429a90368007025404c80030bce0e2c1c9814107ee1bd406b830480cb179c1c8838b028206641fb4003812a02642f180030c5e0254297838b07720e441c982bb0d8604d4350816902e609040ba8b8b02060a041448b8d090e025c261845900ca108c670806d0d6504d61c583930722178c04a852f05761b0c1dc87091cf204d2103ccd5166a10ac66c4135812a14bc0738113a0a63e3a073c53b0129000e04a800301330d1432a8d04800702542f1838b07720e441c9833f05761b0c10386a1000611c409a8240800705cc0b486a10af23b7c001824102ea040c24184c308b20a041448b8d012e01942118cbf175a30ec600806d1896039c089406599aa336c6398bab1872325c6248065013109060b9824080073b7c048804b0bee17d4001853b02621e1c019844b0545081e29786c307721c241e784130c02342c10382e30515104e2db84890b3606da1e7c3b90a5e1b0c3848309090604243288d04821317fc1e78d0b0986042414543cf8bfe342c397828a861317d400185b6857714d476e42a9892a06da001c2bb0006091410441998ec61bd209ac1030e2502f62188423166d02be1f283e7141d02561c583b907220e4c09a820b068608641118221012a3cec0cc85e30c5e02bc36183cf017a23242f680d707fa336a05ec6c308c20f9c05e4199812a04d419e8221044608641c883930716066415483091cce0fbe1fe865108950c26184846086d33d2400287aa86131b0c1eb83b90e9e00147a488c8855304d410c82210686116c8104199867a088410c838b07221c342c9873b089a15b204ac39311760e2c1c98391026a088c1548343043208842f18095061202be24f9020812b02bc25f84f31da2005c26984d5099e066406880bf012a107c143836885530e4409a82230726088410c834307160aa417e83ef11750f5e39c83d70b3218121f7c45b09e50bf61fd90e90a0616643aa42a98446088410c834307160e4c73785931176005c87485030c060bf46a2413588263cec3c583450cb20fbc3c4878b068a104c79d81350bc618bc32a865b0716)) (q (ReplayFast.packedGroup 6 0x132c24740258bd23ccc2f1802507be00d47f0803b00ba025c1f383c10aa229cc53c85890c1a152c2488a71014a23643278f49086e125c2f88a74812f28741ef816f012e1abc230823f0c9d025e0b78555012e0e54463409780220e5429888c91e921eac0508d2a80bb00ec7f0805c80773f8401285e3012e19cc001803b07ce0f042a88a7314de267c4b68a790996199c1098199063636d201dcfe1006a00942f18a1d012e0f7c5108a1905be0cbc4ff801114460e3c0df4011807600420dfcf49064e1c2c3d54097944a0f9c24540259e663f8401285e3012e000c2a8816f0b1215641ca838d05ca227c46b831f0996199c6be416f872a186204bcf330006154404b87671482162416f898f14560e3c2658667025b1a6c4f940bb8aa2290204bc7f10b4e189c109897a804b00d47f085e3004a017450e80250aaa025c69783c10a3a14cc25283950c320fcc16a87f0812f3ccc04b86af14ce02be7cc8db70fe1025e2528097002606fc30c83c915760294226824d08dd025e2528abf15461fc4291902519f901761ca862c804b000c5128a1d1e6600944ce89af1356266c3f88407094a0b52012c0250ede1d1402e8d2f078214742528a2119fa286202ec9ff0c2a0ef451040258fe2009201dd009081900d67f08035072a22ea01acd591fc20174299803b0782093c778828104f602bc2cf83c1097e0fdc00180bb0c2e084c01a86bf12e900ee299824f0466000c04b812d0612296c38d83e707ca2a4c01d89a0817731ec63e84290db5025e52d8097048d00960128976812f2a6c2e886170b42183400982130b124334358405d8a6601742cf8fe107ee178c77880bb012e22ea05dc3650cf201ec03e817106c209dc85383670766137c06f848d07b9025e2f18ef10782088c057859f07820fdc25f8ef104160e3c2d387670e3e082c20780030cf2167c13083471512185c2d0853d0b1202ec2bf816f0cb60d8404b83b30ad2077a05dc0bb06da039c38c8717063e079c3698d93054e38741bb4223897e167c1e083f7081e1a14001828b04960be468f80bb062a04b418482230e360f9c38a89a1150e1294109840719050c562cf83c107ee000c2e886170b421fc43b4878f0c8619042bd84a10b6a25c41098c7a80bb3f8445d805d02e214cc1b090a704ee232c6ae405d9fc20174145820b0a66178c1a982478b4e1da43c787670ee6296c54d85d10b420c141238a1080bb1ccc14286810bc60174820838f1bc501767f08a891fc21ccc1e88347071e40046f1836106c605ac196908900ba137c18a8353815e296a18ac4bf0b3e0fdc2c283150ea20b341a985ed07ad01762cf83f703520172184c59f06ba0fa418443d7990233bc5a29047194d0f468218d611bc50a7e25290ce80c30a7403c829f00c217f21e2c4a522150ef62528012876f1544406414d8ed205344478024865f3f3419743a7944615445214385931e15444c443698b3e1aea1b2c3b520750cfe02783fc85530aa42fe432f9436152450e432983f20a2a193c0dd088e1644223848908d50a867d68d6480672bbc2ff82a100650c960a085ce864709a457242e98c0e117a0c4c3310311092e1d9824b1ece0ba4145430f8b121dac3bb8fa91dd90c261f28a66860b16247f54301934e156c44840178b12005a0c4c59b031106ce2cb81b285fb16643a042c38cae1a7a151c4d30821077e00c81de812f025c72041bd837a0f12124c17307b1091e3068f4284470fa41f286ae84430cd47ad4219890e161a10ac2c31da108263e780731629057e32b815e83fb05140c041b3865a09220c1c74d018a101c7b0416383c207a403c4161830205f40e28164807b00f40b14135a10a192a075c8f30aa223ba06bc4bb01d5025e0018e4a812b0f5c2b7830f01a21412039c7cf1646098c5964061888e037a02fc5151e79011e1f18407176500d62a9855112dd005e3348237214a3baa005c0b10e01001e2268ee28007178c1c9838b0016005c0018323000e19c4111824b00c1002e00b800306460e4400385e90a5e179c01a81611d92086411085951e76002a00bc0070a5e358c2b288c8800f0e2c1c98047012a025c0038017028204c4339849907220c8c1c285e90bce00d402f824704f617cc79d820880bf19cc0394017800e025c04a86730bd20c8c1c880470bce00d4764822104f63cec1b1805f20c2399c15180a70269001e04b8047012a0e443398323070a17a42f380351a5e001c8578499026205ac1b3824704f63cec10480d70065001e33985e906460e442f380351d9208641108f3b002e399c00381fc812f427c04ac0470bce00d400185e91a5e19b404b851701ae1db42b58183072202540c6813d076e032469585cc8307179c10c82210746167428740958006025c01a80470bd2145c3b680d7068a0fbc04a4097a136000a023c215012e00d402383910ec619cc2f482a3093204c41a187050366060a151c6730bd200d47648f3b03f9085684f8046812f00d402383910ec619cc19185e71a5e42bc24c8097212a07f4764813102d608540ff41fd84f60cbc26e407199961c3c36840478722000c33685e9006a426c79d80710cb6196419f833d064a0fac03d844d008d01c6001909b215e17a42f3803503fa088403841fd812e07f41b483d683fb029c86441979a9210f20b1c4b108dd0586001867f0646) (ReplayFast.packedGroup 6 0x348c12d41e7996e0e4447541db83be076c13a827303b231c20efcd231d3d076e0ed8d2304b6097400e80c900fd076e598826f163207666918e0c837f0bec47b40eb8c1a182c4a240e78f461a2c38140c58afa15b205ec0f103b102e61a08b8e80bf34bc2438d2b1ea240f42f481d30b1500d616f8393006a0a2c1c2836b0bd2077a01ac63305be09dc05c838f0516039c34c8385074e0dac14781df0bce178c30d80350426017a05cc2df01720e4c145838506d6179c0ef40b985be0fd405e8277055a0cbc1c780b90d320b7c1fa80bd04ee0ab4197838f01720e4c2b281db0d0a0a2c07380350c360c843348589070a084c0f38eed1b6a13943b78a1d143234bc3a280c50a3a06fc25280ea817b0b7c1c7832f05160fd40738615089a0e7405e86070c020a346aa8ddf06e50a2e00389c10aa2271a13bc2df072a423205ec665073a1a243d7872106e602f41ba42718a4220c2129c5471ef60e8a0aec29902b905260c8814882a7118c6898153097e393c1fb90e91eb23b4a0cfc253033d09ae6568cd104d62d42012c02507fd099e2438542824b195c32c812484a710cc2158cdc849f1bbc36c41098a7a15b2062c5390aa21aba04aca0b018a261400389bd063a0dac48985e70bc6281c04a8a090b12094c0848767049e1fc2084c60d0cca341c3b981091e39094e30686650f063abc3d883491e39093e271824f0a7227fa084c3490211093e26483df09c613b44ff40c5800e03144de424b83aa12a20b7c141206d03160018a0b122603145038095007628243378d05140a05bc34140c5941612141258a05018a05be29c816e818b34bc50686650bbe28243068a0d0006244c003900d0f1a341c344838b0189092e00380030a5e0e4c4518559064a27fa123c66f0bd5090637b91150866109c58a423f872a0c420d6c1ad072d088e07f887c841f136c1c440bf8a3e02fa106c36910962644106895e841707e4117800317e901ce25b82e90c950096012820b041e098c03984fb15e5083e58a84fb15e1082e3e7827104d61fa2101ca2505f62562012c02509f62fb41338af483f7412c493419f966e109c59c419781ba382a015c20b123d00960398c6c800f427c0128007076e206a012c007004a21242a68006804b001c79b802510c5001e00383930055011e5138a53146622c45068fd9008e285a09acb8b083a3c5409a402b9fc2427c16f4007a13e001c1ca802a82bf0f3c42d84230fd504b686c8b8b0259001e84f800682bb163c37e412da06611aa029c0531f8d03ae1ef8cfc814b42c44ca4007814a42bc23f8025000e057c00380a5215e00942a88a250bca287a008c2b31965001e09680a5215e3ccc6978007004a28fc2ef8ef1123a18ec1888673131e29044ae8a2b080e401c1068c6d1ad200443c985d505e63542008cc8f01d61f02003c63b0622065c2ef8ef103be15442a9832f05be288450c838f0022101c511908d1312283c17d820d000e31b2052c0a5140a02942a88fe113fd029601280a502ba057e51f85e5148905760528fe1032e179434740a5825a00940528a47147e177c7f081df14824234306900d1fd21e32052c6731f12067c0968fe10aa218ec18881df211a18544c482fb041a0294299815d18e102962ef80a502be28820cfc0251fc2186a096c12d215e179c0cbc0250c3504b62f3812c82bf12947f7412d9e6600947f08a3f0bd2009431a8551153e299455b86630bc612947f78ab481d701340b881fa80e301c413782750db502ee0cf82650c3902863068adc812f340c1014025a13e35640128539072a0b7a04ac3c1141900ee330860d061e1e44320826f064500d605d8a20804b00941c9802b9fc20b7a012c02501423f8404b85e11e6600ec1e0802b006a263c5208a1d05be423451585891dd60e3c2658667025a1d9a01ac5d911fe24dc49e8941071e00d2015c551004a245c84685d3004a288450c85891dd600ac203866704821d9c50786070ee635442dd83af076a09a44f68095056e02e4511403b8ce61a0c28e802501d6057c4c78a41143a0b7c8468615145616247758661099600ec3b3415f804a15442a98673065e423430a89ff141e288450c80a51dd6101c12087670c0e0b743ab87cd0a02051c0af40eb8bb20e3c07588ff126e24f44a08035806a243a04bc0250b3e08a4188809707823ccc2f581df041e287419782df211a29141f385570ad20e3c17d8c6b189e284c4f98e650c0e0adc2ee8d51032e290a107c02503be15442a983c1065e0b7c8468a0f144a0e3c17d84a513da407c15b83df037e288a0efc91d01d7154448b4097804a3ccc04b891d03be281450e832f211a185452283e70aae0bec6278a130c0e182c18b8a42812f03ac2a88553065e0b7c8468615144a283c4ff82fb053e0e3c2528a23012e06fa075c3110b3e08a407585510b9224ac80784a5049a31ba105c91707ce244a0efc59f0bd502867f080250b3e0f2c2a881df041e02820efc0eb04220b3a0ccc555114d05be2a889fe81a3155445740c38f2a12fa01ac31f0069029633086631541028610988fc812f0f7c80f406b812e1b740358b0e812f09bc13282731639022e3bf81dc80bf182402f405d8426090201dc38f025900ae1f282530675009684f8025018603442f484c50122022c01580190b3e3f841fe846d0871009684f8024806b)))) (q (q (ReplayFast.packedGroup 6 0x18343d787b10f661da43bb86a30fe22114210863e812f017c6974079923a001c87089c680eb14e40b7405f8a7200d2012c0251a69017600a84ed1dca0eea02cc60d060a402431f4025804a0e341c585e90bca08a2012c5e5004901567e7877903b9009602f80790bd20154224827d228e009402c832b1faa0d6c1d580ad0b82197202cd14700b219543378255071101662f090be804b0e342f4802507160832012c00700ba017c02a8445036a009425b85b30c8a192417b83b10aea01466b18034804b009402e805f00f20154224827d088a10dc1c781b50bd211cc0288e010712083c1998059009e01d43238e010c0e178404b856502ca01ac1ab890b07a6241a04bc6550c72341423440758c8e05e4085809680a30094239805f00f20154224827d00ba451c222838d036a17a43258e7f00a2159403a80c9020a027434883790cba07640c685e11a9a1e1204ecaa5071101d606f90871fa640b2028c64b0bd20e340289035210d014601284730c9639fc02e805f00f20154224827d071e06d41c4820f06660164028810520cd014632a84730c9639fc04b868302f216040f5402580ba017c03c8055089209f41c6838f08ca1a8403a802500a2192c07d8fdb1ec6006c04b4051871a0e3c35081b51c020e241078333013a014404bc1650aba0b6c71d407580aa119402f8079089209f422281b506563f541d7814301c6027407d81b30cfa0e942de864a804b0e341c786a100ba009407d8fdb06be05e435081eb0b0215740b04025871a017c03c838f0d420154232805d0716112413e9147088a06d42f4864b1c02083c04e805101be01d4311817903d616042ae906d0482280401281291779017602f807900aa11141c685e901b215ac6f3805d0c96178431c405d80be01e402a844904fa07541c48331036a158c06b405580be06d402a805d0976036413381a080bb178402a85b3096e04bc6ec8381071a017c2f48055096e16cc097805d1bb20e3c322864906fa0bdc003825b217e007426880051cce11c202ec6711ea1015602f85e9071a0e3c237834f019203ec32580b50c420154744825904020ebc33c8097071101561c6805f071e0e2c237834f01f602d432586210ac21594303846b00aa1a842f482530d260e04075814900d601742aa893e80bb01742aa88fe80bb1554479805d127905260a48873110621fc43a805d8cce01741e0414991160dac7e0889281d722b4075899306d63f044e540eb8aaa250205ac46f08d6015402f838d00f20e3c1a780fb0c9603ac2e382530322170c6818381098101e62268185029602d43008149031e187c03c85b3088106d600c8f37040d06860c78fbd0c4903ae237834f01c703ec82a40d788c6035a02fc5e900bd035e10a803480bf0dfc06b844d228e0e34222808f00be038c1718ff50c9212ac6f382050cda19c482d40e3889a11148a380eb0c96118c07140eb9a96205432e866d1b3d038e29c84ec80bf0e3c06b844d228e0e3422480e301b2031c2b18567054a007410280a7003a0ff4239868100bd038e1bf80d7089a451c1c68449088a038c14d82e305de192c25b80eb025f19b481640eb9ea219c432e85e10b39038e04782a5003a0814071868d1f21038e06f85b30c9603ec7c340d78706151c26880d708de12dc01a40d7871a0e3c1c1837b01ae029c1a7801d096e12cc32285470cae194c3e686951ef203646fb40d78706151c268865306fe035a056c35b0369014e4458559131101262ad89a8807301240548c9d007203ac0e38265050631da01cc393028a012401c816d01521ba407f838b10ee03dc36290c1003601fa01cc14500922f6c0548c9d07160cdc59d8393007205f43de8e9b187a021408880e3015a33046dd86a70d5235fc371812f07223f1c029805518ee33640f782170d2d02b619b80e3038a04140f58391210a0c4425782c51f8e02b41a2801b0cb2059414e844281c72f6c61e811100722ebc36280e2828b04e40a2887902821af20a2c0490152077c0d0814502ce076a0ebc39106210686054804903be03ac1c58d2f0272075c37582eb044e2c9c1398c61058a05fc5cd8e9b034230a2113c265069209b44dc8b1910762ca41b88b051d3605fa0efc049015205a40edc6e9072605042f741c7993a09a46604145988e09b458640eb993a09b459d400b893a002a033c9cf0c1a272a02bc0eb128d012669783b9071634bc81a805700923b5403f801b00962e9c0bd404980ae34bc81a8faf00ce071c1df82e700fe012402682cb172e23ac4a6836b12a5015e69783b90152076417682e70dd605140ed805703be006c0f3ced502c1077e69783b9071a076417682e701521bac0a281db044e23ac7048b9680af015c1c682270dc223aa0edc1d901b2076a02bc05700a20b2c1464145805a007405481d901b234bc1dc90351f5e3b540b086830ca6194415581df028a13b42d6838d0451077e1c783b883b73b547c741d99a5e0efc3189062815334bc05480c585e207541df40a983be076c86f8d2f03b202a41c581fb03cd02a60ec81df03b6437c69790c304ee32dc47582cb0d063b54329866f021a096c12e8ce5003a0a5c06480dd01d6251c1ca864b0152119425b80c484ef076c69781fb051609da146cb9711d50a2e0ec81df03b6437c1c7838d11d600745cb80a70d060324337825c84ef) (q (ReplayFast.packedGroup 6 0x19c0a2813d01060e4c2f0818500160e441c58343026a0ee404d809f04ba03642348f8e813f01ac324819f0ddd026e2f0800b04c2001c03f81691a2e0404744840506ae109c132826f1921019e003834500ce16fc1c8812b0162184a041c017072601d41864067800e0d1429f81608073022400bc009001600342f28007132226144cc85e11e6619944c9898b046e16242038251002e1dd43bd894d0ed21a9419d898703e6262429c838d025a0ee44c18321073a056c1a884f919bd002e00580071379002e00380670af2020c3428039001625f2047c6850aed00e6033852f01061a1413080071a0a14ec03a866f012e023c4f189df0a4205141c581811ec200e2047c067072601d42978007011e101c04d408f80ce0e4c03a852f000e023c04dc9dd0ab22252047c26100ce025c03a853b000e023c05485211381025e682865501c60c2c0b98344811f019c682866f0a5e3bc4033853b04c2023c13a827304da093c6478c5d031e19242d6812e811f019c03a853b01061a140038b4b0a420e2c1dc873f166d020e0338261000e020c0c2852f1a0a14ec03a89e50caa19bc4f08521072627a405481451136101c1a285bf1de23bd40718be119563104164830b04da068c5754083800e020c00689808107426c033c035001a001c03a897c801b0024005808f00160dac0038551023214e42688d530d71002e1b5833704c2001c03c87e513a214ec682852f0ca6194432f866f1386272c4de80830abe038c77881e903c2037c00585e5139e003408c9111137e12847f7400d93a2019c4e584070a42155c67c89bf0c5e0bbc006400b83ca001c1b589cb137a101c2f7800706d6272c4e4858904221f941308ed309da15cc124812702660f7c1ac87670ee21dcc38885bb03e2061c1368607139a26e40058b148107001c1b5833704c201e4041854b023216a417f408f8a92020e003808313890226682814a81070dac4c68185147a0e2c4f880891476023c2ef8a390a5218343d986a3201a020a047c36b131a0224130812f146a154403a8a1a8113280c1b5898d0bc2022451c86710bca28a41c88a37080e005c4ad40899a0a0dac0a5898c81070e444ad405f8a76017a040d09b1479011651e8185010201144c6836b0105011651e8185131a246c00389c5063a0112043c66d010b341401a4045808a286c2f18a39080228a429780348107001c4e24081a15e28f2022c3c11479010e15882b518c9008e3178e4705ea0574366402185da023c25e85708013426c04b4001800200243e18021215e20b2004c0090fbe010c1b587e28043008401180010bd220ac2f188250a72008477283df0ab6201c2aa821b103220142ae881f01aa2042004c185105a010c3f1808707161fd400483730e4e1edc6ea8f331021010e010909f0aaa2062000c0010f76156440540238a9e204a010c7bb000302ac1c780850002001c3fa87e306ea377c16b4009873a1fd2000c82d000202241ca866d0042002402180070045010e04380850396026c0d78ed9183630c42bd88188047061411081cb228e010c229400980020e5404480210396123433681850102075400480230aca11547ae8d35013e0eb419a402380020e5404480210396002434982c303aa123433681850ade008c1ed804388ce06c4279803480470b0c32e8007010e021461a83350242309414a882521b216d4616400981120e5400080210d26021c0428c350cda00242ff8085010e164c2cd882521b230b42da8c25000e097a004c021039612340ce8009016e020404280870aca3db461581af0bfe0d5460d859b014611940ff81b1186204945e180450a0e30ca010c48d0cda02140418d0b046217ec2fc8d5103aa43e425480cd0a82027c2b78b77170614347d98f6516f90006044866d072a000411885f91aa202cc87c4001811206a42468185072a06740048083010e151401181cf183e066c0108f09054213dc33b8b71005a006c08b858f045e00040d38b91171241e43648d7f008502261ca81c7035207641ca866d010a02240438c2f04620bb42c8869303b30e540e3866d030a021404480871aa207646178d0b04621bec6a58c27013607e421f8c23186e098c3eb87df0f86084c2f3881e83b30e540d481c78cda02240418087173e0f1c11881c71aa2307c6a583ea838f020c0448087173e0f1c003831881570e541c987df0a76020c043838f015614bc3eb81d90ff61fdc3fe8521038e177c3ff83e70571076604180871d6a1c8c392875b0dfe3d5c408881f100a202c13885df1049071e1c787f70ffa021404188251de2101c5db81a91881013e27a804f0a3506d6333866b121106ce20d903309e106862aa898e833f0d240cf4027804e43a20c8c34b069a337c0ab8caa831f1b943838431085632820c6c1e9097241620c2d09b029505be2ef80030622282c299816f030a101c51841858bbe29420b7c003124a05bc11b8a5082df323c137827518ba2c8c35a81710192031c3a18404829701d401a4149829209a41368af482932bcc13a8bf082872fe41368afc825f091c6824027805a009c1f68e348253027478e4119800e0c4a085c40719e900960128452817b06ec05e40fb800e430a05cc119017103ae28e86f280b7016c37840e39e66035e29d909f0b0e044c68b858b003602d60e98164815b17a404a409d8b12) (ReplayFast.packedGroup 6 0x2c00bc6550111002e00683910042098400d80070016096c00b82570bbe02c413c834301b20e4c799812f08d21e12010c01b04c2001c005825701ba0324067825b001a0d1409e81310072144c249800d068a0504010801704c2177c3378095025e131409180fd00e1002e006839104c2001c00d90df00120e2c010800b003a00c40fb8345028200e4017834b0e7e2554799874d0076024c0b581670152038c05f403b801a05041c8839300360984003803e805f006c0fb8039001a0e440a08031003a0e4c004800704c2175c010802f00762e4c01fcfe7000a0324065825d0042005c79985df07fa025420b8070807700340048007003609842eb81f7005e0e44016801d0726437c1c58233002e259c4b288850aaa2574682810d0b961be44b0808b12c500e6006839102820e4c0048007003609842eb802121be002c0b981750d4205a4054803901260d2c5c9802e8073038c047402f80420984003801b21be32c41378c628043003400b826103ad0036006802f131e008400d8261000e14e40548ed51316148c4c2402f80420034004801b002e098400385370a5e341407189971332262c086847d0ca6172c0f08e6902e613b474f8e0d132640cc30680d304de09d458d40218042003400b8997001226641308007003608cc4c9803b13221b5c02a8994804319bc68280528037006c0038039005e008400680170016265c00d839904c2001c4c98237010a34bc81a899910fa00ec0458991132a04ac0c5402180be002c006802f132608dc00b899700360e640038d2f1f5e40d44cc80211c8e00ec04580a5132100be337802e8037005c0068261007e019404b806902e6013400d89930cde3414029813b0f39006e01f8261012e01a40b9804d020a23c4004800b001a01944cc8017132e006c033409780ca021629c853b00a501a61308009001600340328999002e265c01f801b02fa03fc04288f11a4601a44c940859a4600fc13082230012002c00680651332005c4cb801b132608dc01d860d13220c2c1ab818b04de18bc64a40658722025c01f826100ca006c042817d044601d41c5800b0dd2005c188808f0132026c134834d17f9026e130831119162f6464b84e90405026600d8009002e002c1a4834b01060bec5f8409780ca006c042817d04c2025a032c03f04c2005c0b98064810b098400b803f02ee01960eb804c807f005c00d82610012002c006803f0a7201d40bd817f132e266409f807f00ca177c4c985f700d308dc3068069193d019629c8d24807f005c130803f025e00d2029c00d070900fe042800d00a6177c00b809500360984005800703ae013404b8391007e291451285250dd23bcc0b7403f8012177c1c8800b007e294c11b8098807f098400b80090bbe075c02680950036002c01f813d0bbe09840ba809700fe1ba408085f70722023c17d8065046e183464a406594421494520403f810a006c130817901ee025c2e2838b0016199400b80950036003411b809b073a01943268bd9007e2e6204dc3c513e5026600d82610012005c005831112ce0bec5f8834b1915021600b8261010a08fc0264085802e0254130801b00160034042817b0a7214ec1c98384810b04ec09c813702ea262468b86e9048614944c74067846e18340a1834b193d013600d800b02920d341a5804c8037019c1c8801a81070ea452b404d963e09d4645401b8036020c0b5801704c2349200dc06700ea006c3288084803709840418067002e0c4404c822b00ea006c003804d013614cc29d8165012a1b9c06d9155082e1b3a04dc00703cd023e0a8895c809b09840418067002e0c4404c822b000e1ef400d8171009a3b6c275865d0ce202d2041c261002e0c440338083013216ac0474099868a01ac32a81710d05023e003806704c2005c18887bd0bbe006c2d6822509460cf40038261002e02541c984d902ca031c06d81c50256029c20e80d701861b3a041c017012a177c033807500360984005800702d204f40b58139028a01ac05c85ad0b56087c04c80eb1ee213645c54067805e006c0a382610012005c005800d000e0254338866f00ce05944c58993071a0c444a6899701b6101c11b81bf083a323a023cce3069232b2017c00d1a0a263c2a88f451311006e0a380090016003408e811f022a006c1a28159005e020c4cc898313163414810839d008e263a017c02f022a047400d83450236005c0068261071e0c44445806b02da1a8405d402f8016003408a811d00360d140a38009002e0e34033811b02b2055408f80091a0a40042b6401b823e047400d802d028e0984017838d072208b472c808380160034004801700cf197c3378997132626644c1823700cb14a4190839d074100be130811f023a00bc00b800b016216ac2d6865d00ca177c34086710836026404a406584c23ac405885ad07260e2c00480171c7a05b435086b50196045408d811f023a00bc0038171012a34a40af82eb0f0d011e39a8988801f3ebc007403f8372043c07281a5007e360201cc1850bad005e01c86710bc23bc41308017030a026c04b80390d02001c2f286550ce2019c0a2813d01060e4c328865300ea1784005839107160d0c06b83b903c206ac04f90df021a097412d8e9f0bfe00c46eb83fb00ca011c06e808e8133063c1a48098813700e43408017000e09842f286550ce2))) (q (q (ReplayFast.packedGroup 6 0x291c52080c50ece1fc451f40c58efa22f452140b98bc603fc0828cff0651027e08380ff019600c42f38847002a178c20c405384d60824038840a8027004c43a404789c200d42ac8243111100ae02f8d23013e001c0158d630066020467a80b51396014c0238cac80a7358c0038349069a338c60981d1046900ae00d8ed50055011e05c809f000e33fc140827b04fe32f45a88c8701da3342015c0c5013e34bc0158007000602047788cf5016a264c4e5831d01c6014c67d86371c8e0bcc0234053800e272c0718a510102132c307860b149e014c67180e7195a0d3427f40e799fe055c178859b0df9014e0258007073e0d2c1a4839d00a6304c65687591dea074c7348cff0f32310c0568be5197a07d408886d481c7001c06e8faf19c63d841a58349182632b477a845719fe0e22062c0b9013e34bc52985e7149a3ccc04080b519ea40cc0198ced00aa006a05cc09f1a5e00ac00580070006248448180fb124a025c3068cad19f60d341a48c1319c607443af409f8006027c33785e31a0a01e405980b101ce020204fcf33000602040598089003600cc06280b9013e179c03c409f9a5e002c00385e708fa0e6c4818e69013e3032062c0810112006c059800700e202d427d8a411a0a41641cd8653046a13bc0b98af881730204044801b006634bc0158007010e0e6c11a8c0d013e273c4e5910b13a1027e003834d069632a40628cdc810f02cc5228a3f148e0734520402f800604bc03c402b8016001c00185e50bc23ccc040805f0bd2248447b891f120606d42c480b5063a00ac059808900f2006c82c847d0066059c60684f9069a1e64017402b8102248405a8cf5206600cc0158cec807700ec02a874880e7163c2ef85e5055100f600180fa8067358c81983d48027004c0d080871ac614d425b839b0bd23b0c15185e100963cfc2f2909f031a0fb4019864b0c0e03dc34389950f5e1ec40398777120225fc2d789b4806712dc79f8647007a00cc1a78025072d021e0438d63010206842f180130a6a086c4cb8993132202d40e64087801623da03acd630492035a009c0130016156c47d4013911a14d403a85e90bce341432984ed07be004c024855b134a02bc4d44049934e022c4db401380ea0c044c88013009101d63378d05111901a605e820880b719a4304858d016a1e5a025c6610cc628ba00bcaf706962cda001c075006a040400380170a5e061429d8d050cde0e2c02583b9000616b4778805b010e2cdc0348cde810f02dc05c8b3a80b7336459a807119a9000e297804b1a0a19bc29d8007030a0e2c1dc800b00ea005c001812f013e0e4425b805b010d027e1fb80f319b22cd4038806719aa2e2c66b4017800e14bc00b80750a76027c001800b0102022448b404b8006038c095807f0096005e00b834481c73ccc07f81850006038c2c241018716001c0c2800300b102462f08ed5083902360468090807b3cfc18382c7007903f606c8d5a81ef058c76140f1815606da075d0ef0089039e6b1801a81cb02ac23540d583860652069cbb700ca2baa067c0cf15ce019c5da40cf817a01c457440cd819a30fc0338b00819b02f40388b028123024402240c3843202b200fc34f003e0f344fa408f811e13ba01cc403007103062108038817f126c01c40bd884e00e205dc4a7007102e62128038816f108c01c40b5880e00e2059c523007102c62928038815b14f42bb40458a8e0112055c44d008902a62af8044814b158c02240a38a8a0112050c2f1077d027e0018144813b002c730409b80161e9204bc0070151015e342805680c327f40304043894a00e201fc53707d9004601f8011173a0abc5d2401180860042027c1290071006668b801d0032012c02f804f012d026601c874d03061cfc42c82d8812f00d404ac58301c5024e23c8477168d00fe6328b95056231b201dc03b007d023e2688044801b03c400640898a4200e202ec039213614ec82c839b0492017200ac0150071021e01c8ef1002902060058919010e28c4040909b0bce28cc01c85e3145a024c5174081945602045158551003614e42688d530331021e00585e9123102062a4804480b3002c0fd4045808a179451d8007138a022402c8a35048602042ef84970cca3fbc51c405980b201142f28a3b0072022429685391fca16a409d8a2907e228d42ef81b30a4612fc168810b1471011601c8089008a125c1218a35094a28ec043801b0bd2023c48d40878112011424b82431f9501160228a3b0bd2021a047c007138a01d41b5898c80b3154400d4045946e011451c85e3010d01160048a3d007201640228013011e28a2049c09d1f31023e1ef852b0035011601c804507ce004a045c4a1007102260448d052136197c3378a3d010e179c2f48a37007228ec51c860d013a1a1a044ca350aaa22a2043c00b123500ce2cd802d003a0a5c0198396810b10b401c4071885600e2034c4310071019e219803880cb10a401c405587ce00e2029c34b2025013618186f4807700ec308860915bd00fe56a862b15ad00ee0508ada8073002c0568912805f1dd42dd40218c5207f200dc0070016245c4ff801b0bce287a00dc00b122e006c2f18a208037006c5128087144e002c48b800313122704865812904261cfc1c689588037002c7dd400d83760b4c05e86df0019000600080e6801b0004060400b801a) (ReplayFast.packedGroup 6 0x1ec71e8289071a0e3c00289650022084c1258c74802b000c2f48d2f14ae178c52885e7149616244e78665132e0c740418349002a14bc68280810ca602d42dd87750f32132c00d814d071a259200ac5e91a5e000401591551daa3d42000ced5000e125c00485e70bc617a469780010b0e009c00a8029148a011c0e68a3e80530054013804b092e010c04080b50166003c01489cf14960d241a585890b761d7428040299de2027a000c4970012178c2f485870002011c00aca5100862902000c5e9092e179c00485871a5e178c00380152066098462b80011cfe044a000c00119f203f47704001999a125c23d83c3104e00040078cde802b02f404380808013002400a8034804f291c0218a568013002400a801b0a9602a200ac0090bc617a46978d63006600540038faf00523c8432984ef09da05cc01381831a5a01c2014cd2f0012358c01b813b0b61009e004803102fa179c7908655004e04ec0348d2f00123ebc06e85e70bc617a41c4838d19fe00a403640158bc600cc6b1800908ea032c2f385e91a5e005401c849700ce00ec00380811f5e00c40438f2103ca125432984ef09da15cc013817300d201c457b8b4d019a0b840de80e901ea033c73a8b2c8077005401c80670bc600cc0048d2f068e3ebc0188017880a0a0400b40398bd200e200ac5e9002a00e6696802a802b34bc2f180330012358c00a81e5027600de084808e802b34bc00380db006200546078faf19be11d42d88d05092a194c67c8ebb05c205cc0998b4b00d203bc0de8c408013179c2f185e904c234bc001800700a600240198031007607940f08d050e8e194c32a86511d7613b40b980b9011a39e406f802b0072303c00a8b4b01de00fc0518291188200dc069403f80662d2c04680df059a3aec09984ed04c203ac679836f008200fc1c68245053621bc1558cab1976034c14282bd1999010623b84ed00663ab4069809b08ba07044eb89d513b6013c4ec4039859a02342768d6301023aec0b981e103ca00c40328479008e00e457d804101462d3c0228ead15d6117450a4045859a098422c803f087607b4122874b10522c9a020c173160a011404e82911eaa02ac0208b26807700246b18d2f207900c66b1807680133ccc2f48d2d00110056607834b069a337c0508caa801300c469785e90bc6179c003805300ae10740048047181e064400185e90bc6179c0038031008e014c02b841d006a079400a801b02e60a1c01d4047816a020201dcbe1190a0ce40234031806a178c51780031a5e17a42f380070036132c524805500a6015c20e81e503c234143a386530cbe00c40158009002a05cc14380491e6a037c056803a80930fdc0248bdf067231fa00ac00302fa013400a403b80f60164072803a80b3009c19f8503008a43bc1c682fd0ab2239444b889115a6221a02bc41d02da07140b280271a5a0052029c5e70bc617a46978057038a014c0158fa10a5e08e4016808080a702f402984f70112021c11c801a80af001c2f385e30bd2098469780310056021403380bd00a613dc04480b3083a006c04381e503c234143a386530caa19440568ebb0ae602340b980df15ee0b3402c80571132156c4ec83ed03da0914591806b0476018c37680931a76028c6ca80cc80d702f403380e901ea033c59682bf014d018e1668261095a27643a983ed1b9207b4122823b1645015e06f8059059a2bdc04580bf017606f45808ee70146015c4ed838d069d015e06f82cd15ee01640de8b011dce015c4ea89e707da183414d8b4d0c0618ba02ccaf7002e0d341788b2280af2bdc05789cb01c2005c1a68a4f01ce2c8a029cf330101010613d8cff04fe02841658b07035900c62f48d2c805b022400d4029858200a2004c03108320022014c0630415008600580d0803b03fc34185e704461ad475e4009801200c40168029003a01ac42383f90b3e17942f3845900b2136c04c838f0b5a00842c3838d1f8e0c441a7804110d2095436b8b0680430074035884707f20164004838d1ec6179c2f2831107160e3c04c807f08b2167c020825d08d20082020c009003a01fc0f6818900a618bc01e80570576334c0208c888133006c0448ed50101016602c806a80e301c404c8067017a2cda02cc847001200742f3807f00b101c659c8cdd00e2338a02cc3b9005602c403380bd00b22cda058c3b9001607ec04ccb3b00ca337a035c009003a005403f86b50bce0a0401d81890772027c76a80988077005401582810bd20a24317803b00d61aac6788ce9194a16d4528406b8c5e02f46628ceb0c7a1d2404480b1070e14bc040403b8c5e0304042803b19f101a606a80a88013032c0358103001201a40638ed520b601ac03481030b0e00d204fc09f19be338c0608cd8813f027c66e80b719ad027e04280bd19a901ae00380c71daa3e3c034c031019601a476a841680d307a4034810701fe005406288470bca16b404f8007000603fc083810501920974035802b01a324940218078818b07a46b18d2f019640f205ccd63015901a608380ff002a03e40828031005a00a400e866f0bbe211c0a7800309de135c14981ac80a7014c03483fe813f027c857810701fe00c4065809f1ac6105c00a801d0bc6179c1fd8d590172078c0f480ff020e179c2f485f7002a0f7c07c8683005619442ff846f086e031402180d0818b)) (q (ReplayFast.packedGroup 5 0x4001800b010223ac00a80b5000a008403c85e5016608a40048135190a084c47b400580063b540008081002a02d4005800d11d60014025802b1a0a090c3298651002e019c044801b0066017482c8013044600642f29111124a022c0084019845200241098b14802f090c00a80b511d6005c2f58229001200640088557003600cc0098213190900661218ec3039207a41cb8061069e007c0124017816a1794492808b1f3200443d891110eb613f400d401180162452006c0071daa00046978d230016020400680150022024405a80170036022400c401780221a0c0018d2f00023b54691800d0122005c1ca8653001613b41c680d704460ee40fd8e7900e100661c683b903f6337a00bc015010202d400580790166003c00b40118002348c00a800d1daa020400580051a5e2494008860d083a02d467c85eb0046005e66f838d03f500560058920802300340018ed5000202040058d231a5e0e341dc81fb083a02cc0448079005e006c10e807501ae3704038400d871a34bc7d780cb1daa0004040800b1a4607ec00681970bca00243248011006640cc00d808900aa3362008c07110fa027a006c4950002036c76a80110c96006425a800d1f1d0046697800b000207ec7d780cb000a3b54691804b124a004409780150056022c48a8ed50b0e04b400e8070802b036c06580dd092e142c0c98073124500460018001004234ac015400d81b6032c0f5902300690026005891e800b0004697803c8003001c76a8001005617a4697824d0102001400085e71a5e000c34186530ca2197c00480d903aa074c05284cd001a442c52689d11332162418e8d7d07be0154276801a801b0014000802b0bce178c2f48d2f14a6272c7558a4f0dfa0aa467f81530dd213b401640098d06197c04080010056178c5c580050012179c6978011028e326c11c823d0512006c71a8089099600545298a49104213fc02a8559098e33246298ce90902003200ac081002208e400d8089000200ac0048c9b1c7a39a42f18b8b000a34bc00180b522162f846428339133100460408011016a0052008c011000200ac08186830cbe194400280090bc617a46978a531d56293c2438016802b004414080010056040c34186510102178c5c58005001217a46978003221627444cc831d002a005c7d78404802f130c06180f0802b18bc52a860900b633e427c8c10802300247c740059a5e17a4000802b000a01441264005802a17a42f189cf14a2000401580091a5e14bc5c58081016a044c002806f0772337c00b802d03a608e2002c5e30bd22944001852f010202d4000802b171600544cb85e714960024243811300fa) (ReplayFast.packedGroup 1 0x2f80051a463b5400380011a5e000c004800500020252004c081002a02d40058b8b00f202cc04b800f19be32ac1a48902800b348c015800d1daa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27591 : (runProg 6 (evenMask 217) (s27591,get4 s27591 0) p27591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h76 h94 h96 h100 h111 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s27591 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4408,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z7258,Z1765,Z1765⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z194,Z4914,Z194,Z194⟩,⟨(R u116 Z1006 116),(R Z5702 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u7 Z1996 7),Z7545,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u124 (R u116 Z3105 116) 124)⟩,⟨⟨(R u71 Z366 71),Z5082,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,Z6772,Z1205,Z1205⟩,(R Z2214 u47 47),Z3534⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5326,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u94 Z1479 94),Z6928,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u111 Z2487 111),Z3805⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4449 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,(R (R Z5612 u32 32) u96 96),Z904,Z904⟩,⟨Z1819,Z7303,Z1819,Z1819⟩,Z2856⟩,⟨⟨Z289,Z4972,Z289,Z289⟩,⟨Z1067,Z5756,Z1067,Z1067⟩,⟨Z2042,Z7605,Z2042,Z2042⟩,Z3328⟩,⟨⟨(R u65 Z430 65),(R (R Z5122 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z6810,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2244,Z3591⟩,⟨⟨Z654,Z5363,Z654,Z654⟩,⟨(R Z1574 u32 32),Z6978,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4500 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,(R (R Z5633 u32 32) u96 96),Z942,Z942⟩,⟨Z1897,Z7379,Z1897,Z1897⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z317 7),Z5007,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1107 94),Z5783,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2078 u100 100),Z7701,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3388⟩,⟨⟨(R u76 Z482 76),Z5173,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1322,Z6858,Z1322,Z1322⟩,(R u111 Z2332 111),Z3651⟩,⟨⟨(R u7 Z722 7),(R (R Z5433 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1605,Z7055,Z1605,Z1605⟩,(R u116 Z2643 116),Z4130⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4624,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R Z5664 u100 100),Z970,Z970⟩,⟨Z1937,Z7497,Z1937,Z1937⟩,(R u57 Z3029 57)⟩,⟨⟨Z334,Z5038,Z334,Z334⟩,⟨(R u7 Z1149 7),Z6713,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z7781,Z2136,Z2136⟩,Z3473⟩,⟨⟨Z531,(R (R Z5242 u32 32) u96 96),Z531,Z531⟩,⟨(R Z1388 u92 92),Z6892,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u111 Z2430 111),Z3729⟩,⟨⟨(R u76 Z791 76),Z5472,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1720,Z7154,Z1720,Z1720⟩,(R u124 (R u116 Z2697 116) 124),(R (R Z4318 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4430 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R (R Z5593 u32 32) u96 96) u100 100),Z859,Z859⟩,⟨Z1787,Z7265,Z1787,Z1787⟩,Z2826⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4937,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 Z1015 116),Z5709,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u71 Z2013 71),Z7563,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z370 71),Z5097,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1220,Z6786,Z1220,Z1220⟩,Z2223,Z3548⟩,⟨⟨Z621,(R (R Z5342 u32 32) u96 96),Z621,Z621⟩,⟨(R Z1499 u125 125),Z6934,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2509 57),Z3824⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4458 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z912,(R (R Z5617 u32 32) u96 96),Z912,Z912⟩,⟨Z1825,Z7328,Z1825,Z1825⟩,Z2862⟩,⟨⟨Z295,(R (R Z4983 u32 32) u96 96),Z295,Z295⟩,⟨Z1074,Z5763,Z1074,Z1074⟩,⟨Z2052,Z7613,Z2052,Z2052⟩,Z3352⟩,⟨⟨Z459,(R Z5127 u100 100),Z459,Z459⟩,⟨(R u121 Z1271 121),Z6825,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2269,Z3606⟩,⟨⟨(R u94 Z686 94),Z5370,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1579,Z6988,Z1579,Z1579⟩,(R u116 Z2589 116),Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z947,(R (R Z5638 u32 32) u96 96),Z947,Z947⟩,⟨Z1902,Z7453,Z1902,Z1902⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z321 71),Z5013,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 Z1119 94),Z5843,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2083,Z7708,Z2083,Z2083⟩,Z3424⟩,⟨⟨Z506,Z5187,Z506,Z506⟩,⟨(R u28 Z1346 28),Z6864,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u62 (R u46 Z2351 46) 62),Z3663⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5437 u32 32) u96 96),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u1 Z1672 1),Z7064,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2647 116),Z4150⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4654,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z975 28),(R Z5668 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1963,Z7513,Z1963,Z1963⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z338 7),Z5053,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z6726,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z7799,Z2151,Z2151⟩,Z3500⟩,⟨⟨(R u76 Z574 76),(R Z5248 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1392 u92 92),Z6896,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u111 Z2441 111),Z3776⟩,⟨⟨(R u76 Z802 76),Z5502,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1729,Z7202,Z1729,Z1729⟩,(R u124 (R u116 Z2710 116) 124),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4435 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,(R (R Z5599 u32 32) u96 96),Z879,Z879⟩,⟨Z1791,Z7277,Z1791,Z1791⟩,Z2836⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4947,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z5714,Z1044,Z1044⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7583,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u1 Z392 1),Z5111,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u96 96),Z6795,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2230,Z3570⟩,⟨⟨Z644,(R (R Z5346 u32 32) u96 96),Z644,Z644⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6947,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u121 Z2542 121),Z3828⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4470 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,(R (R Z5622 u32 32) u96 96),Z916,Z916⟩,⟨Z1833,Z7338,Z1833,Z1833⟩,Z2873⟩,⟨⟨(R u7 Z304 7),(R (R Z4990 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5771,Z1079,Z1079⟩,⟨Z2058,Z7634,Z2058,Z2058⟩,Z3359⟩,⟨⟨(R u76 Z469 76),(R Z5134 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1279 121),Z6835,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u76 Z2275 76),Z3613⟩,⟨⟨(R u94 Z695 94),Z5397,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1594,Z7008,Z1594,Z1594⟩,Z2613,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4562,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z956,(R (R Z5644 u32 32) u96 96),Z956,Z956⟩,⟨Z1919,Z7463,Z1919,Z1919⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z326 71),Z5017,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z5849,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z7723,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3430⟩,⟨⟨(R Z518 u12 12),Z5201,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1367,Z6874,Z1367,Z1367⟩,(R u62 (R u46 Z2360 46) 62),Z3690⟩,⟨⟨(R u71 Z748 71),(R (R Z5442 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z7075,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2652,Z4170⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4698,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z982,(R Z5680 u100 100),Z982,Z982⟩,⟨(R (R Z1975 u110 110) u118 118),Z7518,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨(R u7 Z342 7),Z5064,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),Z6750,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),Z7814,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3506⟩,⟨⟨(R u76 Z581 76),Z5261,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1461,Z6905,Z1461,Z1461⟩,(R u111 Z2450 111),Z3783⟩,⟨⟨(R u1 Z817 1),(R (R Z5513 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z7216,Z1755,Z1755⟩,(R (R Z2740 u54 54) u61 61),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4443 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z892,(R (R Z5608 u32 32) u96 96),Z892,Z892⟩,⟨(R Z1814 u100 100),Z7294,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2852⟩,⟨⟨Z269,Z4963,Z269,Z269⟩,⟨Z1058,Z5735,Z1058,Z1058⟩,⟨Z2035,Z7598,Z2035,Z2035⟩,Z3318⟩,⟨⟨(R u65 Z421 65),(R (R Z5118 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),Z6802,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2235,Z3582⟩,⟨⟨Z650,(R (R Z5351 u32 32) u96 96),Z650,Z650⟩,⟨Z1553,Z6962,Z1553,Z1553⟩,(R u121 Z2550 121),Z3835⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4486 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,(R (R Z5627 u32 32) u96 96),Z935,Z935⟩,⟨Z1879,Z7362,Z1879,Z1879⟩,Z2877⟩,⟨⟨(R u7 Z309 7),(R Z4995 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5778,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2071,Z7659,Z2071,Z2071⟩,Z3382⟩,⟨⟨(R u76 Z478 76),Z5151,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1302 28),Z6851,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u124 (R u76 Z2284 76) 124),Z3644⟩,⟨⟨(R u7 Z710 7),(R (R Z5418 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1601 u96 96),Z7027,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R Z2635 u52 52),(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,(R Z5653 u100 100),Z966,Z966⟩,⟨Z1924,Z7490,Z1924,Z1924⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z330 71),Z5029,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z5856,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),Z7772,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3469⟩,⟨⟨(R u76 Z523 76),(R (R Z5237 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1384,Z6887,Z1384,Z1384⟩,(R u62 (R u46 Z2367 46) 62),Z3718⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5461,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1703 65),Z7098,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2658,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4908 u32 32) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z999,(R Z5692 u100 100),Z999,Z999⟩,⟨(R u7 Z1984 7),Z7538,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z362 71),(R Z5076 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z6759,Z1182,Z1182⟩,⟨Z2193,Z7829,Z2193,Z2193⟩,Z3522⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5292,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u94 Z1474 94),Z6920,(R u94 Z1474 94),(R u94 Z1474 94)⟩,Z2454,Z3789⟩,⟨⟨(R u65 Z843 65),(R (R Z5518 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),Z7226,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2761,(R Z4376 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,Z7260,Z1767,Z1767⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4915,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1008,(R Z5704 u100 100),Z1008,Z1008⟩,⟨(R u71 Z2007 71),Z7547,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u71 Z367 71),(R (R Z5089 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1206 u32 32),Z6774,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2217,Z3545⟩,⟨⟨Z599,(R (R Z5327 u32 32) u96 96),Z599,Z599⟩,⟨(R u94 Z1481 94),Z6931,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u111 Z2489 111),Z3818⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4450 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,(R (R Z5613 u32 32) u96 96),Z905,Z905⟩,⟨Z1820,Z7314,Z1820,Z1820⟩,Z2858⟩,⟨⟨Z291,(R (R (R Z4979 u32 32) u96 96) u100 100),Z291,Z291⟩,⟨Z1070,Z5760,Z1070,Z1070⟩,⟨Z2044,Z7607,Z2044,Z2044⟩,Z3335⟩,⟨⟨(R u65 Z431 65),(R (R Z5123 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z6811,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2247,Z3593⟩,⟨⟨Z657,Z5366,Z657,Z657⟩,⟨(R Z1575 u32 32),Z6983,(R Z1575 u32 32),(R Z1575 u32 32)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4502 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,(R (R Z5634 u32 32) u96 96),Z943,Z943⟩,⟨Z1898,Z7388,Z1898,Z1898⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z318 71),Z5009,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1113 94),Z5785,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z2079 u100 100),Z7704,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3390⟩,⟨⟨Z486,Z5175,Z486,Z486⟩,⟨(R u94 Z1331 94),Z6859,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u111 Z2334 111),Z3656⟩,⟨⟨(R u71 Z733 71),(R (R Z5434 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z7056,Z1659,Z1659⟩,(R u116 Z2644 116),(R (R Z4139 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4628,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z5665 u100 100),Z971,Z971⟩,⟨Z1951,Z7503,Z1951,Z1951⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z335 7),Z5039,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z6715,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2141 46),Z7787,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3489⟩,⟨⟨Z535,(R (R Z5243 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1389 u92 92),Z6893,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u111 Z2431 111),Z3756⟩,⟨⟨(R u76 Z795 76),Z5476,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1723,Z7158,Z1723,Z1723⟩,(R u124 (R u116 Z2701 116) 124),(R (R Z4319 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4431 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R (R Z5595 u32 32) u96 96) u100 100),Z864,Z864⟩,⟨Z1788,Z7267,Z1788,Z1788⟩,Z2827⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4939 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1017 u92 92),Z5710,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2016 71),Z7579,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z386,Z5098,Z386,Z386⟩,⟨Z1224,Z6788,Z1224,Z1224⟩,Z2224,Z3550⟩,⟨⟨Z625,(R (R Z5343 u32 32) u96 96),Z625,Z625⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6938,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u57 Z2512 57),Z3825⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4459 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z913,(R (R Z5618 u32 32) u96 96),Z913,Z913⟩,⟨Z1827,Z7335,Z1827,Z1827⟩,Z2864⟩,⟨⟨Z296,(R (R Z4984 u32 32) u96 96),Z296,Z296⟩,⟨Z1075,Z5768,Z1075,Z1075⟩,⟨Z2053,Z7614,Z2053,Z2053⟩,Z3353⟩,⟨⟨(R Z461 u12 12),(R Z5128 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),Z6831,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u124 Z2271 124),Z3609⟩,⟨⟨Z689,Z5373,Z689,Z689⟩,⟨Z1590,Z7001,Z1590,Z1590⟩,(R u116 Z2590 116),Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,(R (R Z5640 u32 32) u96 96),Z948,Z948⟩,⟨Z1903,Z7454,Z1903,Z1903⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z322 71),Z5014,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),Z5844,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2086 57),Z7713,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3425⟩,⟨⟨(R Z514 u12 12),Z5191,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1347 28),Z6865,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u62 (R u46 Z2354 46) 62),Z3665⟩,⟨⟨(R u71 Z742 71),(R (R Z5438 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z7068,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2648 116),Z4154⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4662,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z5669 u100 100),Z976,Z976⟩,⟨(R (R Z1971 u110 110) u118 118),Z7514,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z5060 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z6727,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z7802,Z2177,Z2177⟩,Z3501⟩,⟨⟨(R u76 Z576 76),(R Z5249 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1396 28),Z6897,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u111 Z2443 111),Z3778⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5509 u32 32) u96 96) u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1735,Z7203,Z1735,Z1735⟩,(R u116 (R Z2715 u100 100) 116),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4439 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R (R Z5601 u32 32) u96 96),Z882,Z882⟩,⟨Z1802,Z7283,Z1802,Z1802⟩,Z2839⟩,⟨⟨Z247,(R (R Z4953 u32 32) u96 96),Z247,Z247⟩,⟨Z1046,Z5716,Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z7584,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,Z6798,Z1231,Z1231⟩,(R u111 Z2232 111),Z3575⟩,⟨⟨Z646,(R (R Z5347 u32 32) u96 96),Z646,Z646⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6950,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u121 Z2544 121),Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4472 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5624 u32 32) u96 96),Z917,Z917⟩,⟨Z1836,Z7339,Z1836,Z1836⟩,Z2874⟩,⟨⟨(R u7 Z305 7),(R Z4991 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5773,Z1082,Z1082⟩,⟨Z2059,Z7636,Z2059,Z2059⟩,Z3372⟩,⟨⟨(R u76 Z470 76),Z5138,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1280 121),Z6838,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u124 (R u76 Z2278 76) 124),Z3620⟩,⟨⟨(R Z700 u110 110),Z5398,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1597,Z7009,Z1597,Z1597⟩,Z2626,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R (R Z5646 u32 32) u96 96),Z958,Z958⟩,⟨Z1920,Z7464,Z1920,Z1920⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z327 71),Z5018,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5851,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z7729,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3443⟩,⟨⟨Z519,(R (R Z5209 u32 32) u96 96),Z519,Z519⟩,⟨Z1378,Z6884,Z1378,Z1378⟩,(R u62 (R u46 Z2362 46) 62),Z3691⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5444 u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1698 65),Z7078,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2655,Z4172⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4904,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u28 Z984 28),(R Z5688 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7531,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R u7 Z343 7),Z5066,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z6751,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7819,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3517⟩,⟨⟨(R u76 Z583 76),Z5268,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6906,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u111 Z2451 111),Z3784⟩,⟨⟨(R u1 Z823 1),(R (R Z5514 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,Z7220,Z1756,Z1756⟩,(R (R Z2741 u54 54) u61 61),Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4444 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,(R (R Z5609 u32 32) u96 96),Z894,Z894⟩,⟨(R Z1815 u100 100),Z7295,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2853⟩,⟨⟨Z270,Z4965,Z270,Z270⟩,⟨Z1060,Z5737,Z1060,Z1060⟩,⟨Z2036,Z7600,Z2036,Z2036⟩,Z3319⟩,⟨⟨(R u65 Z424 65),(R (R Z5119 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z6805,Z1235,Z1235⟩,Z2239,Z3585⟩,⟨⟨Z651,(R Z5353 u100 100),Z651,Z651⟩,⟨Z1565,Z6967,Z1565,Z1565⟩,(R u121 Z2551 121),Z3837⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4490 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,(R (R Z5629 u32 32) u96 96),Z938,Z938⟩,⟨Z1893,Z7363,Z1893,Z1893⟩,Z2878⟩,⟨⟨(R u7 Z314 7),Z5002,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z5779,Z1103,Z1103⟩,⟨Z2072,Z7669,Z2072,Z2072⟩,Z3384⟩,⟨⟨(R u76 Z479 76),Z5154,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6852,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u124 (R u76 Z2287 76) 124),Z3645⟩,⟨⟨(R u7 Z713 7),Z5427,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u96 96),Z7033,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R Z2637 u52 52),(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4578,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,(R Z5656 u100 100),Z967,Z967⟩,⟨Z1925,Z7492,Z1925,Z1925⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z331 71),Z5030,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z5857,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z7775,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3470⟩,⟨⟨(R u76 Z525 76),(R (R Z5239 u32 32) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1385,Z6888,Z1385,Z1385⟩,(R u62 (R u46 Z2368 46) 62),Z3719⟩,⟨⟨(R Z780 u12 12),Z5463,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),Z7141,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2659,Z4220⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4909 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u116 Z1000 116),(R Z5698 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u7 Z1987 7),Z7539,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z363 71),Z5077,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,Z6760,Z1195,Z1195⟩,⟨Z2198,Z7845,Z2198,Z2198⟩,Z3524⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5293,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u94 Z1475 94),Z6924,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R u46 Z2469 46),Z3792⟩,⟨⟨(R u65 Z845 65),(R Z5522 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u100 100),Z7227,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2764,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z7261,Z1771,Z1771⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4924 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 Z1009 116),(R Z5706 u100 100),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u71 Z2010 71),Z7548,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3211⟩,⟨⟨(R u71 Z368 71),(R Z5090 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u32 32),Z6775,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u111 Z2220 111),Z3546⟩,⟨⟨Z609,(R (R (R Z5340 u32 32) u96 96) u100 100),Z609,Z609⟩,⟨Z1485,Z6932,Z1485,Z1485⟩,Z2498,Z3821⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4451 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R (R Z5614 u32 32) u96 96),Z910,Z910⟩,⟨Z1822,Z7320,Z1822,Z1822⟩,Z2859⟩,⟨⟨Z293,(R (R Z4981 u32 32) u96 96),Z293,Z293⟩,⟨Z1072,Z5761,Z1072,Z1072⟩,⟨Z2047,Z7608,Z2047,Z2047⟩,Z3339⟩,⟨⟨Z436,(R (R Z5124 u32 32) u96 96),Z436,Z436⟩,⟨(R u121 Z1268 121),Z6813,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2253,Z3594⟩,⟨⟨Z663,Z5367,Z663,Z663⟩,⟨(R Z1576 u32 32),Z6985,(R Z1576 u32 32),(R Z1576 u32 32)⟩,(R (R Z2584 u52 52) u58 58),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4514,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z944,(R (R Z5635 u32 32) u96 96),Z944,Z944⟩,⟨Z1899,Z7414,Z1899,Z1899⟩,(R u116 Z2910 116)⟩,⟨⟨(R u71 Z319 71),Z5011,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z5787,Z1114,Z1114⟩,⟨(R Z2081 u100 100),Z7705,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3413⟩,⟨⟨Z491,Z5183,Z491,Z491⟩,⟨(R (R Z1338 u92 92) u122 122),Z6862,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u111 Z2336 111),Z3658⟩,⟨⟨(R u71 Z736 71),(R (R Z5435 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z7060,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2645 116),(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4650,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),(R Z5666 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1954,Z7505,Z1954,Z1954⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z336 7),Z5047,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z6716,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2143 46),Z7793,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3491⟩,⟨⟨Z545,(R (R Z5244 u32 32) u96 96),Z545,Z545⟩,⟨(R Z1390 u92 92),Z6894,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u111 Z2439 111),Z3763⟩,⟨⟨(R u76 Z797 76),Z5480,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1724,Z7163,Z1724,Z1724⟩,(R u124 (R u116 Z2703 116) 124),(R (R Z4320 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4432 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z875,(R (R (R Z5597 u32 32) u96 96) u100 100),Z875,Z875⟩,⟨Z1789,Z7273,Z1789,Z1789⟩,Z2830⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4941,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5711,Z1023,Z1023⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7580,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u111 Z3254 111)⟩,⟨⟨Z387,(R (R Z5102 u32 32) u96 96),Z387,Z387⟩,⟨Z1227,Z6789,Z1227,Z1227⟩,(R u111 Z2226 111),Z3564⟩,⟨⟨Z632,(R (R Z5344 u32 32) u96 96),Z632,Z632⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6939,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u57 Z2518 57),Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4467 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z914,(R (R Z5619 u32 32) u96 96),Z914,Z914⟩,⟨Z1829,Z7336,Z1829,Z1829⟩,Z2866⟩,⟨⟨Z297,(R (R Z4986 u32 32) u96 96),Z297,Z297⟩,⟨Z1076,Z5769,Z1076,Z1076⟩,⟨Z2054,Z7623,Z2054,Z2054⟩,Z3355⟩,⟨⟨(R Z462 u12 12),(R Z5131 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1276 121),Z6832,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u76 Z2272 76),Z3610⟩,⟨⟨(R u94 Z690 94),Z5375,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1591,Z7002,Z1591,Z1591⟩,(R u116 Z2602 116),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z950,(R (R Z5642 u32 32) u96 96),Z950,Z950⟩,⟨Z1905,Z7457,Z1905,Z1905⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z324 71),Z5015,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,Z5846,Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z7714,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3427⟩,⟨⟨(R Z515 u12 12),(R (R Z5195 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1349 28),Z6868,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u62 (R u46 Z2356 46) 62),Z3670⟩,⟨⟨(R u71 Z745 71),(R (R Z5439 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z7069,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2649 116),Z4162⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4674,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z978 28),(R Z5671 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1973 u118 118),Z7515,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u124 (R u121 Z3045 121) 124)⟩,⟨⟨(R u7 Z340 7),(R Z5061 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z6732,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7808,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3503⟩,⟨⟨(R u76 Z577 76),(R Z5251 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R u28 (R Z1419 u12 12) 28) u32 32) u60 60),Z6900,(R (R (R u28 (R Z1419 u12 12) 28) u32 32) u60 60),(R (R (R u28 (R Z1419 u12 12) 28) u32 32) u60 60)⟩,(R u111 Z2448 111),Z3780⟩,⟨⟨Z811,(R (R Z5511 u32 32) u96 96),Z811,Z811⟩,⟨Z1743,Z7204,Z1743,Z1743⟩,Z2719,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4440 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R (R Z5603 u32 32) u96 96),Z887,Z887⟩,⟨Z1805,Z7286,Z1805,Z1805⟩,Z2848⟩,⟨⟨Z267,Z4957,Z267,Z267⟩,⟨Z1049,Z5725,Z1049,Z1049⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7587,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z5116 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),Z6799,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u111 Z2233 111),Z3579⟩,⟨⟨Z647,(R (R Z5348 u32 32) u96 96),Z647,Z647⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6952,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u121 Z2547 121),Z3830⟩⟩,⟨⟨⟨Z35,(R Z4474 u100 100),Z35,Z35⟩,⟨Z924,(R (R Z5625 u32 32) u96 96),Z924,Z924⟩,⟨(R Z1839 u52 52),Z7342,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2875⟩,⟨⟨(R u7 Z306 7),(R Z4992 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5774,Z1088,Z1088⟩,⟨Z2064,Z7639,Z2064,Z2064⟩,Z3373⟩,⟨⟨Z476,Z5142,Z476,Z476⟩,⟨Z1282,Z6848,Z1282,Z1282⟩,(R u124 Z2280 124),Z3635⟩,⟨⟨Z705,Z5403,Z705,Z705⟩,⟨Z1598,Z7017,Z1598,Z1598⟩,Z2632,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R (R Z5649 u32 32) u96 96),Z961,Z961⟩,⟨Z1921,Z7469,Z1921,Z1921⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z328 71),Z5020,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z5853,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z7769,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3446⟩,⟨⟨(R u76 Z520 76),(R (R Z5222 u32 32) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1379,Z6885,Z1379,Z1379⟩,(R u62 (R u46 Z2364 46) 62),Z3696⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5458,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u65 Z1700 65),Z7088,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2656,Z4176⟩⟩,⟨⟨⟨Z164,Z4905,Z164,Z164⟩,⟨(R u28 Z987 28),(R Z5689 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1977,Z7532,Z1977,Z1977⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z344 7),Z5069,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),Z6753,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7823,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3519⟩,⟨⟨(R u76 Z587 76),Z5270,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6918,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u111 Z2452 111),Z3786⟩,⟨⟨(R u1 Z830 1),(R (R Z5515 u32 32) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1757,Z7222,Z1757,Z1757⟩,Z2757,(R (R Z4371 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4446 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R (R Z5610 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1816 u100 100),Z7299,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2854⟩,⟨⟨Z286,(R (R Z4966 u32 32) u96 96),Z286,Z286⟩,⟨Z1062,Z5738,Z1062,Z1062⟩,⟨Z2038,Z7601,Z2038,Z2038⟩,Z3322⟩,⟨⟨(R u65 Z427 65),(R (R Z5120 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z6807,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2242,Z3586⟩,⟨⟨Z652,(R Z5354 u100 100),Z652,Z652⟩,⟨Z1566,Z6975,Z1566,Z1566⟩,Z2556,Z3839⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4494 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,(R (R Z5631 u32 32) u96 96),Z940,Z940⟩,⟨Z1894,Z7366,Z1894,Z1894⟩,Z2888⟩,⟨⟨(R u7 Z315 7),Z5005,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1104 94),Z5780,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2076,Z7678,Z2076,Z2076⟩,Z3385⟩,⟨⟨(R u76 Z480 76),Z5158,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u94 Z1319 94),Z6855,(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2295,Z3647⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1603 u96 96),Z7039,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u116 Z2640 116),(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,Z4594,Z87,Z87⟩,⟨Z968,(R Z5658 u100 100),Z968,Z968⟩,⟨Z1928,Z7494,Z1928,Z1928⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z332 71),Z5036,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z5859,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z7777,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3471⟩,⟨⟨(R u76 Z526 76),(R (R Z5240 u32 32) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1386,Z6889,Z1386,Z1386⟩,(R u111 Z2428 111),Z3721⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5464,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1706,Z7144,Z1706,Z1706⟩,Z2665,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4911,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1002,(R Z5699 u100 100),Z1002,Z1002⟩,⟨(R u7 Z1990 7),Z7541,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z364 71),Z5078,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u32 32),Z6763,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2210 u47 47),Z3525⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5314 u32 32) u96 96),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u94 Z1476 94),Z6925,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2472,Z3801⟩,⟨⟨(R u65 Z847 65),Z5544,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),Z7239,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2766 u118 118) u125 125),Z4387⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4427 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z7264,Z1773,Z1773⟩,Z2825⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4932,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 Z1012 116),Z5708,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7557,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u71 Z369 71),Z5096,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,Z6785,Z1212,Z1212⟩,(R u111 Z2222 111),Z3547⟩,⟨⟨Z615,(R (R Z5341 u32 32) u96 96),Z615,Z615⟩,⟨Z1487,Z6933,Z1487,Z1487⟩,(R (R Z2506 u110 110) u128 128),Z3823⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4457 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z911,(R (R Z5616 u32 32) u96 96),Z911,Z911⟩,⟨Z1823,Z7326,Z1823,Z1823⟩,Z2860⟩,⟨⟨Z294,(R (R Z4982 u32 32) u96 96),Z294,Z294⟩,⟨Z1073,Z5762,Z1073,Z1073⟩,⟨Z2049,Z7611,Z2049,Z2049⟩,Z3351⟩,⟨⟨Z440,(R (R Z5126 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 Z1270 121),Z6814,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2268 u12 12) u60 60),Z3596⟩,⟨⟨(R u94 Z681 94),Z5368,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1578 u32 32),Z6987,(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4516,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z945,(R (R Z5637 u32 32) u96 96),Z945,Z945⟩,⟨Z1900,Z7419,Z1900,Z1900⟩,(R u116 Z2911 116)⟩,⟨⟨(R u71 Z320 71),Z5012,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1116 94),Z5842,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2082 u100 100),Z7707,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3422⟩,⟨⟨Z493,Z5184,Z493,Z493⟩,⟨Z1341,Z6863,Z1341,Z1341⟩,(R (R Z2346 u110 110) u125 125),Z3661⟩,⟨⟨(R u71 Z739 71),(R (R Z5436 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z7061,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2646 116),(R Z4144 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4652,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z5667 u100 100),Z973,Z973⟩,⟨Z1957,Z7508,Z1957,Z1957⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z337 7),Z5051,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z6724,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2147 46),Z7798,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3498⟩,⟨⟨(R u76 Z573 76),(R (R Z5246 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1391 u92 92),Z6895,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u111 Z2440 111),Z3775⟩,⟨⟨Z799,Z5494,Z799,Z799⟩,⟨Z1726,Z7193,Z1726,Z1726⟩,(R u124 (R u116 Z2707 116) 124),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4434 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R (R Z5598 u32 32) u96 96),Z877,Z877⟩,⟨Z1790,Z7274,Z1790,Z1790⟩,Z2834⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4945,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5712,Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z7581,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3255⟩,⟨⟨(R u1 Z389 1),Z5108,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),Z6793,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u111 Z2228 111),Z3568⟩,⟨⟨Z641,(R (R Z5345 u32 32) u96 96),Z641,Z641⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6942,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u121 Z2538 121),Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4469 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,(R (R Z5620 u32 32) u96 96),Z915,Z915⟩,⟨Z1831,Z7337,Z1831,Z1831⟩,Z2872⟩,⟨⟨Z298,(R (R Z4988 u32 32) u96 96),Z298,Z298⟩,⟨Z1077,Z5770,Z1077,Z1077⟩,⟨Z2055,Z7626,Z2055,Z2055⟩,Z3357⟩,⟨⟨(R Z464 u12 12),(R Z5132 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1277 121),Z6834,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u124 Z2274 124),Z3611⟩,⟨⟨(R u94 Z692 94),Z5377,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1592,Z7005,Z1592,Z1592⟩,(R (R Z2611 u118 118) u122 122),Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4554,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z952,(R (R Z5643 u32 32) u96 96),Z952,Z952⟩,⟨Z1914,Z7461,Z1914,Z1914⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z325 71),Z5016,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z5847,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),Z7717,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3428⟩,⟨⟨(R Z517 u12 12),Z5198,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1358,Z6870,Z1358,Z1358⟩,(R u62 (R u46 Z2358 46) 62),Z3689⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5440 u32 32) u96 96),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1694 65),Z7074,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2651,Z4166⟩⟩,⟨⟨⟨Z141,Z4682,Z141,Z141⟩,⟨(R u28 Z981 28),(R Z5673 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7517,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u124 (R u121 Z3046 121) 124)⟩,⟨⟨(R u7 Z341 7),Z5063,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z6733,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7811,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3505⟩,⟨⟨(R u76 Z579 76),Z5258,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1447,Z6903,Z1447,Z1447⟩,(R u111 Z2449 111),Z3782⟩,⟨⟨(R u1 Z814 1),(R (R Z5512 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z7206,Z1744,Z1744⟩,Z2735,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4442 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z888,(R (R Z5607 u32 32) u96 96),Z888,Z888⟩,⟨(R Z1813 u100 100),Z7293,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2850⟩,⟨⟨Z268,Z4961,Z268,Z268⟩,⟨Z1056,Z5733,Z1056,Z1056⟩,⟨Z2030,Z7597,Z2030,Z2030⟩,Z3317⟩,⟨⟨(R u65 Z418 65),(R (R Z5117 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),Z6801,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u111 Z2234 111),Z3581⟩,⟨⟨Z649,(R (R Z5349 u32 32) u96 96),Z649,Z649⟩,⟨(R (R u94 Z1547 94) u96 96),Z6955,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R u121 Z2548 121),Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4484 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R Z5626 u32 32) u96 96),Z926,Z926⟩,⟨Z1871,Z7347,Z1871,Z1871⟩,Z2876⟩,⟨⟨(R u7 Z308 7),(R Z4994 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5776,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2070,Z7656,Z2070,Z2070⟩,Z3375⟩,⟨⟨(R u76 Z477 76),Z5150,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1288,Z6849,Z1288,Z1288⟩,(R u76 Z2281 76),Z3642⟩,⟨⟨(R u7 Z707 7),Z5409,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u96 96),Z7018,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2634 u52 52),Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z964,(R (R Z5651 u32 32) u96 96),Z964,Z964⟩,⟨Z1923,Z7470,Z1923,Z1923⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z329 71),Z5022,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5854,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),Z7771,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3447⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1381,Z6886,Z1381,Z1381⟩,(R u62 (R u46 Z2365 46) 62),Z3716⟩,⟨⟨Z758,Z5459,Z758,Z758⟩,⟨(R u65 Z1701 65),Z7091,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2657,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4906,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z997,(R Z5690 u100 100),Z997,Z997⟩,⟨(R u7 Z1981 7),Z7535,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5075 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,Z6757,Z1177,Z1177⟩,⟨Z2189,Z7826,Z2189,Z2189⟩,Z3521⟩,⟨⟨(R u76 Z590 76),Z5272,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6919,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u111 Z2453 111),Z3787⟩,⟨⟨(R u65 Z840 65),(R (R Z5516 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),Z7223,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2758,(R Z4375 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4447 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,(R (R Z5611 u32 32) u96 96),Z899,Z899⟩,⟨Z1817,Z7300,Z1817,Z1817⟩,Z2855⟩,⟨⟨Z288,Z4969,Z288,Z288⟩,⟨Z1064,Z5755,Z1064,Z1064⟩,⟨Z2041,Z7604,Z2041,Z2041⟩,Z3326⟩,⟨⟨(R u65 Z428 65),(R (R Z5121 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z6809,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2243,Z3589⟩,⟨⟨Z653,(R Z5356 u100 100),Z653,Z653⟩,⟨Z1572,Z6976,Z1572,Z1572⟩,Z2560,Z3840⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4498 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,(R (R Z5632 u32 32) u96 96),Z941,Z941⟩,⟨Z1895,Z7378,Z1895,Z1895⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z316 7),Z5006,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,Z5782,Z1105,Z1105⟩,⟨(R Z2077 u100 100),Z7698,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3386⟩,⟨⟨(R u76 Z481 76),Z5172,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u94 Z1320 94),Z6856,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u46 Z2304 46),Z3649⟩,⟨⟨(R u7 Z719 7),(R (R Z5432 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1604 u96 96),Z7054,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u116 Z2642 116),(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4610,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z5660 u100 100),Z969,Z969⟩,⟨Z1931,Z7496,Z1931,Z1931⟩,Z3018⟩,⟨⟨(R u71 Z333 71),Z5037,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z5861,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z7778,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3472⟩,⟨⟨(R u76 Z529 76),(R (R Z5241 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1387,Z6890,Z1387,Z1387⟩,(R u111 Z2429 111),Z3722⟩,⟨⟨(R u76 Z785 76),Z5468,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,Z7148,Z1712,Z1712⟩,(R u124 (R u116 Z2694 116) 124),(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4912,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u116 Z1003 116),(R Z5701 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u7 Z1993 7),Z7542,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z365 71),Z5081,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1204 u32 32),Z6764,(R Z1204 u32 32),(R Z1204 u32 32)⟩,(R Z2212 u47 47),Z3531⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5321,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u94 Z1478 94),Z6926,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u111 Z2485 111),Z3803⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),Z7247,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2767 u118 118) u125 125),Z4399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27591 ok27591)
