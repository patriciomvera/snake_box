import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s18571 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8265105214304626065460) (lf 286725) (lf 286725)) (node (lf 11611234445) (lf 9372063002007264231514) (lf 11611234445) (lf 11611234445)) (node (lf 122610245001371) (lf 7969930296323065118788) (lf 122610245001371) (lf 122610245001371)) (lf 128651921014848)) (node (node (lf 1433739) (lf 9150593966940080570422) (lf 1433739) (lf 1433739)) (node (lf 8120705077) (lf 7969759126551875895304) (lf 8120705077) (lf 8120705077)) (lf 1612345298024710182) (lf 954848888547180572)) (node (node (lf 120407060603027) (lf 1053959967663112256) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035941177349128326) (lf 6125012668180596998164) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2089175) (lf 9150395800859894513704)) (node (node (lf 125906229436579) (lf 9150566957436944203852) (lf 125906229436579) (lf 125906229436579)) (node (lf 132505178595533) (lf 7674701306558673305632) (lf 132505178595533) (lf 132505178595533)) (lf 3408231) (lf 1116987273641525292))) (node (node (node (lf 2483134469) (lf 837769590544482358) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 9371999957110039068772) (lf 12819226795) (lf 12819226795)) (lf 12839366270349736509468) (lf 7822176177757792567324)) (node (node (lf 10805715085) (lf 1116994970222854202) (lf 10805715085) (lf 10805715085)) (node (lf 1532061) (lf 7969885227341442498568) (lf 1532061) (lf 1532061)) (lf 1117024664420122792) (lf 7822338307344378200092)) (node (node (lf 10537361549) (lf 1117019159478976576) (lf 10537361549) (lf 10537361549)) (node (lf 1663051) (lf 8781623037976501747732) (lf 1663051) (lf 1663051)) (lf 17114718399) (lf 954855485616947240)) (node (node (lf 127005338443943) (lf 8265123246295321624660) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311307415701) (lf 7969786163542802956324) (lf 119311307415701) (lf 119311307415701)) (lf 3375481) (lf 8855446056262632734764))) (node (node (node (lf 1630343) (lf 1035927976698970166) (lf 1630343) (lf 1630343)) (node (lf 1080961229026328720) (lf 7453115184498247565320) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8265145767599913156766) (lf 810733699665920028)) (node (node (lf 5704687637) (lf 9371954898024021098554) (lf 5704687637) (lf 5704687637)) (node (lf 1144019320927797406) (lf 6272586616372495335436) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 69826572574827) (lf 9371900838335818137628)) (node (node (lf 14966579355) (lf 1144030862041055304) (lf 14966579355) (lf 14966579355)) (node (lf 8634058123378647646346) (lf 7010555464011580047382) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3195179) (lf 8265096200508301541416)) (node (node (lf 2751766537) (lf 9150639019429028773972) (lf 2751766537) (lf 2751766537)) (node (lf 14967038151) (lf 7231979454286396899370) (lf 14967038151) (lf 14967038151)) (lf 92368036954152) (lf 7822257255745224917044))) (node (node (node (lf 1155085) (lf 8043735279319965663286) (lf 1155085) (lf 1155085)) (node (lf 12819292327) (lf 5903651732698609958920) (lf 12819292327) (lf 12819292327)) (lf 1013431976446263456) (lf 8043600157037493141532)) (node (node (lf 963870386419851398) (lf 1008918473160097856) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 117111747289283) (lf 7969759128750899150860) (lf 117111747289283) (lf 117111747289283)) (lf 62129856716849) (lf 9150611967044938924060)) (node (node (lf 2885984291) (lf 1080992560946430024) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 8781623039076013375510) (lf 7449731147) (lf 7449731147)) (lf 3490121) (lf 9150395803058917769260)) (node (node (lf 129204361715875) (lf 9150621006130030886998) (lf 129204361715875) (lf 129204361715875)) (node (lf 8120901717) (lf 8191327243009885143088) (lf 8120901717) (lf 8120901717)) (lf 963870384875814966) (lf 954862082686779444)))) (node (node (node (node (lf 1335429) (lf 9150566944242804670516) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 8855473106447699329120) (lf 792728653582860428) (lf 792728653582860428)) (lf 14698496154) (lf 139647305891904)) (node (node (lf 1695879) (lf 9371981917422762115126) (lf 1695879) (lf 1695879)) (node (lf 532521) (lf 7969786148149640167432) (lf 532521) (lf 532521)) (lf 16040911015) (lf 1026906483658850332)) (node (node (lf 120409073868947) (lf 1026940568519524416) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535120453701) (lf 6125039689778361270292) (lf 44535120453701) (lf 44535120453701)) (lf 1761463) (lf 7527091329569755938856)) (node (node (lf 125905424130181) (lf 9150611993433217990732) (lf 125905424130181) (lf 125905424130181)) (node (lf 132506252353681) (lf 7969876233336327274528) (lf 132506252353681) (lf 132506252353681)) (lf 3391851) (lf 7896161321232462676012))) (node (node (node (lf 13221568645) (lf 8043618185729653817398) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 9150666050922397696102) (lf 16040583343) (lf 16040583343)) (lf 69825498701911) (lf 8633832917002489233436)) (node (node (lf 11879456905) (lf 8412634134196832010298) (lf 11879456905) (lf 11879456905)) (node (lf 102266662387868) (lf 8781623031379431981064) (lf 102266662387868) (lf 102266662387868)) (lf 61030076604459) (lf 8486421093999130017820)) (node (node (lf 2214846487) (lf 1144050653250650176) (lf 2214846487) (lf 2214846487)) (node (lf 120410416455883) (lf 7231844335302459260950) (lf 120410416455883) (lf 120410416455883)) (lf 3482023) (lf 1026913080728617000)) (node (node (lf 8486322021408760414342) (lf 8412724220483030745172) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118761551593620) (lf 8191210142822503530532) (lf 118761551593620) (lf 118761551593620)) (lf 3473785) (lf 7527091336166825705524))) (node (node (node (lf 79174032212100) (lf 1144014369366474806) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959873587) (lf 5682263782215928414216) (lf 3959873587) (lf 3959873587)) (lf 9371950412022486253726) (lf 8043591149838238384156)) (node (node (lf 117110136348821) (lf 9150639005135377612858) (lf 117110136348821) (lf 117110136348821)) (node (lf 1441187619047604256) (lf 7969687071156861091852) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 140203907735787) (lf 8265123215508996046876)) (node (node (lf 1318945) (lf 1117010363385823304) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 7674701301061115166742) (lf 44535388921869) (lf 44535388921869)) (lf 3522861) (lf 9150548923247225389096)) (node (node (lf 11342766245) (lf 9372062998708729348180) (lf 11342766245) (lf 11342766245)) (node (lf 48934106603593) (lf 7674728333653995716650) (lf 48934106603593) (lf 48934106603593)) (lf 98965106720820) (lf 918833285130879028))) (node (node (node (lf 112710479126669) (lf 8634031089679745056822) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362526773) (lf 7305631303900850290696) (lf 4362526773) (lf 4362526773)) (lf 7181492323) (lf 9150404801462079504412)) (node (node (lf 188425) (lf 1117004865827602496) (lf 188425) (lf 188425)) (node (lf 117111747289221) (lf 7969849200743446724620) (lf 117111747289221) (lf 117111747289221)) (lf 16175194321) (lf 9150638988642703196188)) (node (node (lf 11476983971) (lf 1144046255204073544) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 7305631313796454940698) (lf 14966989007) (lf 14966989007)) (lf 3424599) (lf 7822239236948668891180)) (node (node (lf 8633913991695816810634) (lf 9372062999808240975958) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8120901705) (lf 8781532989073698357310) (lf 8120901705) (lf 8120901705)) (lf 1080963975187660854) (lf 7822338320538517733428)))) (node (node (node (node (lf 1204363) (lf 8855446060660679245876) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 9150639026026098540640) (lf 3154468903) (lf 3154468903)) (lf 745549) (lf 1117021359777448042)) (node (node (lf 7600842271574581133446) (lf 102259413745722) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 7969849198544423469064) (lf 34638576050203) (lf 34638576050203)) (lf 16712081639) (lf 1144000075715313692)) (node (node (lf 1286173) (lf 1026943867054456896) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 7969714097152671875092) (lf 44535120453641) (lf 44535120453641)) (lf 2040025) (lf 9150404808059149271080)) (node (node (lf 8412526040113556504708) (lf 9372062994310682837068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1080987069898670224) (lf 8781623044573571514400) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3408241) (lf 8634031084182186917932))) (node (node (node (lf 11074183301) (lf 9150422830154240180278) (lf 11074183301) (lf 11074183301)) (node (lf 91880723694654925561987088) (lf 9372063014101892137072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 123710025195727) (lf 774704902110019612)) (node (node (lf 14027202705) (lf 8265096210403906191418) (lf 14027202705) (lf 14027202705)) (node (lf 69823350956087) (lf 7969660049559096819724) (lf 69823350956087) (lf 69823350956087)) (lf 131407411765419) (lf 7896161312436369653788)) (node (node (lf 4228112407) (lf 1053954470104891464) (lf 4228112407) (lf 4228112407)) (node (lf 129207314784459) (lf 6125057705276382412822) (lf 129207314784459) (lf 129207314784459)) (lf 3293455) (lf 1144006672785080360)) (node (node (lf 26940786663461) (lf 9150593983432754987092) (lf 26940786663461) (lf 26940786663461)) (node (lf 12617996333166656897046) (lf 7969930278730879074340) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3359103) (lf 8264961099116549947444))) (node (node (node (lf 106507) (lf 1144014369366540342) (lf 106507) (lf 106507)) (node (lf 12148056213) (lf 7969660047360073564168) (lf 12148056213) (lf 12148056213)) (lf 53332689952801) (lf 8633886960198017777692)) (node (node (lf 954862087519248530) (lf 119852807815232) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 13624729795) (lf 7305631306099873546252) (lf 13624729795) (lf 13624729795)) (lf 140203773485263) (lf 9150566931048665137180)) (node (node (lf 123705863954589) (lf 1144034160575987784) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713566560397) (lf 7305793441184017317910) (lf 112713566560397) (lf 112713566560397)) (lf 3424565) (lf 9150593959243499175976)) (node (node (lf 11342749833) (lf 8855419057754612645974) (lf 11342749833) (lf 11342749833)) (node (lf 66526426882121) (lf 7969849220534656024624) (lf 66526426882121) (lf 66526426882121)) (lf 1116991672695062580) (lf 1008905279020466228))) (node (node (node (lf 7527046286980775231620) (lf 8265105215404137693238) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362526761) (lf 6272631650169745866760) (lf 4362526761) (lf 4362526761)) (lf 1603336999258325028) (lf 7822257242551085383708)) (node (node (lf 172041) (lf 1008922871206674496) (lf 172041) (lf 172041)) (node (lf 954875284410613892) (lf 7969885229540465754124) (lf 954875284410613892) (lf 954875284410613892)) (lf 811091) (lf 774711499179786280)) (node (node (lf 55528357437477) (lf 8486457149184428113996) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040714443) (lf 8191327230915257237530) (lf 16040714443) (lf 16040714443)) (lf 3514795) (lf 9371783753541599313964)) (node (node (lf 26941055131685) (lf 8855446081551400173658) (lf 26941055131685) (lf 26941055131685)) (node (lf 1117015867454570708) (lf 8781541996272953114686) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 981886982677020730) (lf 8043735278220454035508)))) (node (node (node (node (lf 1597587) (lf 9150620987438333214772) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 9372063005305799114848) (lf 11879702695) (lf 11879702695)) (lf 794653) (lf 6641584557038233780252)) (node (node (lf 5435957257) (lf 1008908577555349562) (lf 5435957257) (lf 5435957257)) (node (lf 12819325083) (lf 7453367386077380771848) (lf 12819325083) (lf 12819325083)) (lf 16175112361) (lf 981870486714122268)) (node (node (lf 18143888187405) (lf 1117015860944044096) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 7969849205141493235732) (lf 48933166948361) (lf 48933166948361)) (lf 210015244632126) (lf 8264979106917989695528)) (node (node (lf 96218610196643) (lf 8486466160781729382484) (lf 96218610196643) (lf 96218610196643)) (node (lf 1744981) (lf 7674611236765148987428) (lf 1744981) (lf 1744981)) (lf 3359091) (lf 9150548925446248644652))) (node (node (node (lf 319495) (lf 963870381587300406) (lf 319495) (lf 319495)) (node (lf 132503030833321) (lf 6051162634893771505672) (lf 132503030833321) (lf 132503030833321)) (lf 140202699612375) (lf 8043555121041219354652)) (node (node (lf 84672462880915) (lf 9371909862027747311674) (lf 84672462880915) (lf 84672462880915)) (node (lf 860289795624386718) (lf 7231799293808627335180) (lf 860289795624386718) (lf 860289795624386718)) (lf 15772237994) (lf 8486457122796149047324)) (node (node (lf 12819112095) (lf 1008922871206674504) (lf 12819112095) (lf 12819112095)) (node (lf 129207314768067) (lf 7969741119849947774998) (lf 129207314768067) (lf 129207314768067)) (lf 3162407) (lf 8486421100596199784488)) (node (node (lf 26940786663433) (lf 8855473099850629562452) (lf 26940786663433) (lf 26940786663433)) (node (lf 122610110881943) (lf 8191210143922015158310) (lf 122610110881943) (lf 122610110881943)) (lf 3473791) (lf 8855256909476329340980))) (node (node (node (lf 1155211) (lf 8412634131997808754742) (lf 1155211) (lf 1155211)) (node (lf 4228309015) (lf 7305586267904576503816) (lf 4228309015) (lf 4228309015)) (lf 123709622460577) (lf 819740898383806492)) (node (node (lf 100615985488019) (lf 139646433034304) (lf 100615985488019) (lf 100615985488019)) (node (lf 46734412161093) (lf 7969732107153134878732) (lf 46734412161093) (lf 46734412161093)) (lf 9372026984762365821102) (lf 8634085118581622439964)) (node (node (lf 1008894837821505680) (lf 1144039658134208584) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 112713499443340) (lf 7674737329858134196246) (lf 112713499443340) (lf 112713499443340)) (lf 3244351) (lf 810742495222071340)) (node (node (lf 58827026571307) (lf 8855446079352376918102) (lf 58827026571307) (lf 58827026571307)) (node (lf 66526963769429) (lf 7674728336952530599984) (lf 66526963769429) (lf 66526963769429)) (lf 100059853537291) (lf 1080962874132135988))) (node (node (node (lf 1302673) (lf 8412724203990356328502) (lf 1302673) (lf 1302673)) (node (lf 8120623145) (lf 7969741112153366380552) (lf 8120623145) (lf 8120623145)) (lf 15369535652) (lf 9150422815860589019164)) (node (node (lf 729097) (lf 1080980466318344256) (lf 729097) (lf 729097)) (node (lf 1026937276964839556) (lf 7010438369321756573716) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2040039) (lf 6715425583125804515368)) (node (node (lf 88255274414894044227608610) (lf 8043744298613848326220) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1712209) (lf 7969786161343779700768) (lf 1712209) (lf 1712209)) (lf 3457381) (lf 1116987273641459756)) (node (node (lf 1351106279510458404) (lf 9150621008329054142554) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 136354476007638) (lf 8191327250706466537534) (lf 136354476007638) (lf 136354476007638)) (lf 1144016569262653498) (lf 8634031088580233429044))))) (node (node (node (node (node (lf 1106053) (lf 9150548929844295155764) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 8855464099248444571744) (lf 97318390243469) (lf 97318390243469)) (node (lf 14899962058) (lf 8191327254005001420868) (lf 14899962058) (lf 14899962058)) (lf 136348502523968)) (node (node (lf 1695883) (lf 9371954895824997842998) (lf 1695883) (lf 1695883)) (node (lf 434217) (lf 7231916385199915925512) (lf 434217) (lf 434217)) (lf 1612349146650951718) (lf 963856087936139292)) (node (node (lf 120409073885339) (lf 1117010363385823296) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035945575395639430) (lf 7010456383720266088468) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2089143) (lf 6863008542915004121128)) (node (node (lf 125905692598437) (lf 9371927886321861476428) (lf 125905692598437) (lf 125905692598437)) (node (lf 132506252353743) (lf 7969849211738563002400) (lf 132506252353743) (lf 132506252353743)) (lf 3424615) (lf 7822338316140471222316))) (node (node (node (lf 9463472261) (lf 837769591081353270) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 9150666049822886068324) (lf 16040452267) (lf 16040452267)) (lf 1826911) (lf 8264898035527627112476)) (node (node (lf 11879456909) (lf 954865381221662778) (lf 11879456909) (lf 11879456909)) (node (lf 1482925) (lf 7674755336560062316552) (lf 1482925) (lf 1482925)) (lf 136354878750888) (lf 7896125283639350624284)) (node (node (lf 88521223348365) (lf 1144040757645852736) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979623499) (lf 5903651740395191353366) (lf 58829979623499) (lf 58829979623499)) (lf 17114587327) (lf 963862685005905960)) (node (node (lf 127005875314855) (lf 8412697198885266473044) (lf 127005875314855) (lf 127005875314855)) (node (lf 14497259716) (lf 7231979450987862016036) (lf 14497259716) (lf 14497259716)) (lf 3408249) (lf 6863008549512073887796))) (node (node (node (lf 1122313) (lf 1053942375476887606) (lf 1122313) (lf 1122313)) (node (lf 1080961228892078224) (lf 7674476113383164837896) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 9371954918371161194654) (lf 7527082315773431414812)) (node (node (lf 117108525670547) (lf 9150611983537613340730) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592305) (lf 7010456379322219577356) (lf 4362592305) (lf 4362592305)) (lf 69826572574823) (lf 8043744272225569259548)) (node (node (lf 12819095703) (lf 981902372551442504) (lf 12819095703) (lf 12819095703)) (node (lf 8634058124478159274122) (lf 7969786155846221561878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3309867) (lf 8412670153098246389800)) (node (node (lf 3288670217) (lf 9371999948313946046548) (lf 3288670217) (lf 3288670217)) (node (lf 999917878962077846) (lf 7969849217236121141290) (lf 999917878962077846) (lf 999917878962077846)) (lf 94562295316487) (lf 8264979113515059462196))) (node (node (node (lf 42334217805837) (lf 8265096208204882935862) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292311) (lf 7969687068957837836296) (lf 12819292311) (lf 12819292311)) (lf 123709555343520) (lf 8264961085922410414108)) (node (node (lf 7896026205551422750854) (lf 1026932871938015296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840311491) (lf 7010555458514021908492) (lf 125907840311491) (lf 125907840311491)) (lf 202317723713616) (lf 9371972895929856196636)) (node (node (lf 2886000675) (lf 1117021358502264904) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 6125039693076896153626) (lf 6375989319) (lf 6375989319)) (lf 3162443) (lf 6863008545114027376684)) (node (node (lf 129205167022243) (lf 9371981935014948159574) (lf 129205167022243) (lf 129205167022243)) (node (lf 66526963769417) (lf 7305793463174249873470) (lf 66526963769417) (lf 66526963769417)) (lf 1008906381149601846) (lf 981883680853655604)))) (node (node (node (node (lf 1597573) (lf 8412724202890844700724) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 9150621011627589025888) (lf 3288719403) (lf 3288719403)) (lf 122060489179290) (lf 123154631229512)) (node (node (lf 1433759) (lf 9150639002936354357302) (lf 1433759) (lf 1433759)) (node (lf 8120705065) (lf 7231979435594699227144) (lf 8120705065) (lf 8120705065)) (lf 16175128805) (lf 1035913683047809052)) (node (node (lf 6862900449933387776138) (lf 1053962166686400576) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 48933166964805) (lf 6493974571253223391252) (lf 48933166964805) (lf 48933166964805)) (lf 1144050660230742198) (lf 7822239234749645635624)) (node (node (lf 125906229436549) (lf 9371972922318135263308) (lf 125906229436549) (lf 125906229436549)) (node (lf 1080987069898670284) (lf 7969885240535582031904) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3441003) (lf 8043735273822407524396))) (node (node (node (lf 10000375941) (lf 8264979114614571089974) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 9372063008604333998182) (lf 1450033) (lf 1450033)) (lf 69825364451415) (lf 9150341751067296202780)) (node (node (lf 14026940553) (lf 9150503897146556252218) (lf 14026940553) (lf 14026940553)) (node (lf 1564735) (lf 6124985642184786214924) (lf 1564735) (lf 1564735)) (lf 1630363545429098570) (lf 8633995046589074866204)) (node (node (lf 4228128799) (lf 954875276826345544) (lf 4228128799) (lf 4228128799)) (node (lf 129206509478091) (lf 7674566193072293806102) (lf 129206509478091) (lf 129206509478091)) (lf 3195149) (lf 1035920280117575720)) (node (node (lf 8486322024707362447494) (lf 8486511196778003169364) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1761367) (lf 8781505953182282924068) (lf 1761367) (lf 1761367)) (lf 3187075) (lf 7822239241346715402292))) (node (node (node (lf 756683911430455428) (lf 954863182198407222) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1482805) (lf 5903624711100845686792) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 8264952078723155656732)) (node (node (lf 117110136283269) (lf 9372062984415078187066) (lf 117110136283269) (lf 117110136283269)) (node (lf 1597507) (lf 6125039685380314759180) (lf 1597507) (lf 1597507)) (lf 132507192090831) (lf 8412697168098940895260)) (node (node (lf 4362346525) (lf 1144031961552699464) (lf 4362346525) (lf 4362346525)) (node (lf 42336231399437) (lf 7969849206241004863510) (lf 42336231399437) (lf 42336231399437)) (lf 3178801) (lf 8265123222106065813544)) (node (node (lf 11879653543) (lf 8265123247394833252438) (lf 11879653543) (lf 11879653543)) (node (lf 66526426882133) (lf 7674737340853250474026) (lf 66526426882133) (lf 66526426882133)) (lf 98965375156276) (lf 954862082686713908))) (node (node (node (lf 112710479093893) (lf 8855392018564662329398) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421737) (lf 7674566185375712411656) (lf 3691421737) (lf 3691421737)) (lf 1876069) (lf 9371765730346996776988)) (node (node (lf 729111) (lf 1144026463994478656) (lf 729111) (lf 729111)) (node (lf 125907840311429) (lf 8781505939988143390732) (lf 125907840311429) (lf 125907840311429)) (lf 16175194289) (lf 9372062967922403770396)) (node (node (lf 93469629776035) (lf 7896161338824648720460) (lf 93469629776035) (lf 93469629776035)) (node (lf 16040730831) (lf 7969714100451206758426) (lf 16040730831) (lf 16040730831)) (lf 3490135) (lf 8264961094718503436332)) (node (node (lf 8633913990596238000266) (lf 8412724223781565628506) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709622509781) (lf 7674737351848366751806) (lf 123709622509781) (lf 123709622509781)) (lf 1116992772206690358) (lf 8265060178308352278580)))) (node (node (node (node (lf 1335435) (lf 9150593965840568942644) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 9371999954911015813216) (lf 4228243499) (lf 4228243499)) (lf 745501) (lf 1117024658312331376)) (node (node (lf 3288473613) (lf 918836583665762362) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814629418) (lf 8191210127429340741640) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16175128745) (lf 918820090991411228)) (node (node (lf 18143888236565) (lf 1035951066443415616) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964745) (lf 7231979442191768993812) (lf 48933166964745) (lf 48933166964745)) (lf 2089087) (lf 9371765736944066543656)) (node (node (lf 1368103) (lf 8043744303011894837332) (lf 1368103) (lf 1368103)) (node (lf 1080987069898653840) (lf 7010510435711887654948) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3441009) (lf 8855392013067104190508))) (node (node (node (lf 13221666949) (lf 100060390490166) (lf 13221666949) (lf 13221666949)) (node (lf 91882494582086001678942224) (lf 5460866824533992112136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 140202833862875) (lf 774704902646890524)) (node (node (lf 10134659219) (lf 8855392020763685584954) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 6051207673089068548108) (lf 69823216705591) (lf 69823216705591)) (lf 15973834954) (lf 8043735265026314502172)) (node (node (lf 6375858207) (lf 1117004865827602504) (lf 6375858207) (lf 6375858207)) (node (lf 120410416439491) (lf 6272631657866327261206) (lf 120410416439491) (lf 120410416439491)) (lf 3391773) (lf 1116985074618269736)) (node (node (lf 2751782949) (lf 9371954912317672259668) (lf 2751782949) (lf 2751782949)) (node (lf 12617969311018801217558) (lf 7969786164642314584102) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3383707) (lf 8412535051706494795828))) (node (node (node (lf 221195) (lf 7822338321638029361206) (lf 221195) (lf 221195)) (node (lf 12148048020) (lf 5903633718300100444168) (lf 12148048020) (lf 12148048020)) (lf 53332287299617) (lf 9150395794262824747036)) (node (node (lf 954862087519248516) (lf 123151745351744) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 111063963566275) (lf 7969714092754625363980) (lf 111063963566275) (lf 111063963566275)) (lf 140203773485231) (lf 9371927859933582409756)) (node (node (lf 123705863938193) (lf 1117015860944044104) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912724033677) (lf 7453367393773962166294) (lf 114912724033677) (lf 114912724033677)) (lf 3359035) (lf 9371954888128416448552)) (node (node (lf 11879653513) (lf 9150566962934502342742) (lf 11879653513) (lf 11879653513)) (node (lf 5973401673) (lf 8191210149419573297200) (lf 5973401673) (lf 5973401673)) (lf 1116991672963498036) (lf 1026919677798383668))) (node (node (node (lf 81605370723245044590002182) (lf 9371909859828724056118) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 532535) (lf 6493992579054663139336) (lf 532535) (lf 532535)) (lf 1603336999258325028) (lf 8043618171436002656284)) (node (node (lf 729109) (lf 1026937269984591936) (lf 729109) (lf 729109)) (node (lf 1026932878448541828) (lf 7969930265536739541004) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 811059) (lf 7822194198753371848744)) (node (node (lf 55528894308389) (lf 8634031101774372962380) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972615) (lf 7010510433512864399392) (lf 14966972615) (lf 14966972615)) (lf 3375461) (lf 94562832351276)) (node (node (lf 26941055131661) (lf 9150593986731289870426) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159866687700) (lf 7969930293024530235454) (lf 123159866687700) (lf 123159866687700)) (lf 1008908580441292858) (lf 8265096207105371308084)))) (node (node (node (node (lf 1597603) (lf 9150639001836842729524) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 9150621013826612281444) (lf 12819243183) (lf 12819243183)) (lf 696397) (lf 6715371533333206204444)) (node (node (lf 5436088337) (lf 1026922976333267002) (lf 5436088337) (lf 5436088337)) (node (lf 105015911211163) (lf 7674728314962298044424) (lf 105015911211163) (lf 105015911211163)) (lf 16711983273) (lf 1008892084880998428)) (node (node (lf 10477894764999764770828) (lf 1144037459110920256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 48933703852041) (lf 8781505944386189901844) (lf 48933703852041) (lf 48933703852041)) (lf 210015244501054) (lf 9371783751342576058408)) (node (node (lf 100616656707747) (lf 8634040113371674230868) (lf 100616656707747) (lf 100616656707747)) (node (lf 5704933445) (lf 7969759141945038684196) (lf 5704933445) (lf 5704933445)) (lf 3424627) (lf 8265123224305089069100))) (node (node (node (lf 1122439) (lf 981884780365217846) (lf 1122439) (lf 1122439)) (node (lf 132503030800529) (lf 6272523563778688778248) (lf 132503030800529) (lf 132503030800529)) (lf 140202699612367) (lf 8412490002516081475612)) (node (node (lf 1220629) (lf 8265123232001670463546) (lf 1220629) (lf 1220629)) (node (lf 1144019321196298414) (lf 7453160222693544607756) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 130857655943338) (lf 8634031075386093895708)) (node (node (lf 14966595743) (lf 1053958868151468104) (lf 14966595743) (lf 14966595743)) (node (lf 8043708269824413548682) (lf 8191102048734865047574) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3211559) (lf 8633995053186144632872)) (node (node (lf 2751782921) (lf 9150621005030519259220) (lf 2751782921) (lf 2751782921)) (node (lf 14564384967) (lf 8191327237512327004198) (lf 14564384967) (lf 14564384967)) (lf 3506559) (lf 9150404814656219037748))) (node (node (node (lf 1269899) (lf 9150503894947532996662) (lf 1269899) (lf 1269899)) (node (lf 3691307031) (lf 7674521149379438624776) (lf 3691307031) (lf 3691307031)) (lf 123709958062288) (lf 819740898920677404)) (node (node (lf 819742003734659206) (lf 954875276826345536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55530505183301) (lf 7010528436916257636364) (lf 55530505183301) (lf 55530505183301)) (lf 9372026984762097385646) (lf 8855446047466539712540)) (node (node (lf 123156108132496) (lf 1053968763756265544) (lf 123156108132496) (lf 123156108132496)) (node (lf 114362968211596) (lf 7969885235038023893014) (lf 114362968211596) (lf 114362968211596)) (lf 3408193) (lf 810742495758942252)) (node (node (lf 58827831877675) (lf 9150593984532266614870) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510288981) (lf 7674737344151785357360) (lf 6510288981) (lf 6510288981)) (lf 100064886784054) (lf 1116991671687970868))) (node (node (node (lf 1433745) (lf 8486511180285328752694) (lf 1433745) (lf 1433745)) (node (lf 991287) (lf 6494019600652427411464) (lf 991287) (lf 991287)) (lf 1892455) (lf 9371783744745506291740)) (node (node (lf 1269787) (lf 1117009263874179136) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 7305586274501646270484) (lf 56630687899719) (lf 56630687899719)) (lf 2040023) (lf 810740296198815784)) (node (node (lf 88255274414894044227608580) (lf 9150548943038434689100) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 62127843418185) (lf 8191147090228696973344) (lf 62127843418185) (lf 62127843418185)) (lf 3506533) (lf 1144008871808335916)) (node (node (lf 1351106279510409228) (lf 9371981937213971415130) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 136354476007636) (lf 8781623061066245931070) (lf 136354476007636) (lf 136354476007636)) (lf 9060286528) (lf 8855392017465150701620))))) (node (node (node (node (node (lf 1138821) (lf 8265123228703135580212) (lf 1138821) (lf 1138821)) (node (lf 11879686285) (lf 9371972933313251541088) (lf 11879686285) (lf 11879686285)) (node (lf 14899962010) (lf 7969930297422576746566) (lf 14899962010) (lf 14899962010)) (lf 136348770959424)) (node (node (lf 1302663) (lf 9150611981338590085174) (lf 1302663) (lf 1302663)) (node (lf 8120606761) (lf 7305703361494888349704) (lf 8120606761) (lf 8120606761)) (lf 13208364209366475784230) (lf 981870486714056732)) (node (node (lf 120407194820755) (lf 1144031961552699456) (lf 120407194820755) (lf 120407194820755)) (node (lf 1035945575865442438) (lf 7305604288900155785236) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1892567) (lf 819747495453573160)) (node (node (lf 99517145063557) (lf 9150593979034708475980) (lf 99517145063557) (lf 99517145063557)) (node (lf 132506252353741) (lf 8191210140623480274976) (lf 132506252353741) (lf 132506252353741)) (lf 3457383) (lf 8043699245025388494892))) (node (node (node (lf 10000343173) (lf 7822257256844736544822) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 9372063007504822370404) (lf 12819226791) (lf 12819226791)) (lf 53332690034775) (lf 8412471988117571960860)) (node (node (lf 14026940557) (lf 1144016568389795898) (lf 14026940557) (lf 14026940557)) (node (lf 1482909) (lf 7969930263337716285448) (lf 1482909) (lf 1482909)) (lf 136355549855912) (lf 8265060165114212745244)) (node (node (lf 10805813389) (lf 1117021358502264896) (lf 10805813389) (lf 10805813389)) (node (lf 99739700883462732043010058) (lf 7010456384819777716246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140203706269886) (lf 981877083783823400)) (node (node (lf 6715398561535624495238) (lf 8486484175180238897236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14497259668) (lf 7305766427282834440228) (lf 14497259668) (lf 14497259668)) (lf 3424633) (lf 819754092523339828))) (node (node (node (lf 4899282953) (lf 1080963973643763766) (lf 4899282953) (lf 4899282953)) (node (lf 3691421747) (lf 7969624018563054534664) (lf 3691421747) (lf 3691421747)) (lf 9371954918371161129118) (lf 7822230220953321111580)) (node (node (lf 117110136283283) (lf 9371972912422530613306) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592289) (lf 7305604284502109274124) (lf 4362592289) (lf 4362592289)) (lf 69826438324327) (lf 8265105201110486532124)) (node (node (lf 14966579351) (lf 1008923970718318664) (lf 14966579351) (lf 14966579351)) (node (lf 1679437) (lf 7231979443291280621590) (lf 1679437) (lf 1679437)) (lf 3375405) (lf 9150539916047970631720)) (node (node (lf 97318121824421) (lf 9150666041026793046100) (lf 97318121824421) (lf 97318121824421)) (node (lf 1777753) (lf 8781505956480817807402) (lf 1777753) (lf 1777753)) (lf 94567328645164) (lf 9150422829054728552500))) (node (node (node (lf 80999653353768227677749252) (lf 8412670160794827784246) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282290327) (lf 7010483398720960593928) (lf 12282290327) (lf 12282290327)) (lf 6913040483) (lf 8412535038512355262492)) (node (node (lf 188437) (lf 1035940071326974016) (lf 188437) (lf 188437)) (node (lf 125908377182403) (lf 7969786150348663422988) (lf 125908377182403) (lf 125908377182403)) (lf 202317723713584) (lf 8634112140179386712092)) (node (node (lf 11208532131) (lf 1144042956669141064) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 6493974574551758274586) (lf 14027448523) (lf 14027448523)) (lf 3391829) (lf 819749694476828716)) (node (node (lf 6862972516324592599178) (lf 9150639020528540401750) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510288969) (lf 7674728344649111994430) (lf 6510288969) (lf 6510288969)) (lf 1026920779659116598) (lf 1008905279020531764)))) (node (node (node (node (lf 1204359) (lf 8486511179185817124916) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 9371981940512506298464) (lf 3288719399) (lf 3288719399)) (lf 794715) (lf 1117004867103031372)) (node (node (lf 1695903) (lf 9150666024534118629430) (lf 1695903) (lf 1695903)) (node (lf 991297) (lf 7305766411889671651336) (lf 991297) (lf 991297)) (lf 16711999717) (lf 1053928081825726492)) (node (node (lf 8043618172539944263818) (lf 1117012562409111616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 40136939708425) (lf 7010483405318030360596) (lf 40136939708425) (lf 40136939708425)) (lf 2039929) (lf 8264961092519480180776)) (node (node (lf 6641602578041397330052) (lf 9150621000632472748108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1008921229322190992) (lf 7969930276531855818784) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3457387) (lf 8265096202707324796972))) (node (node (node (lf 11074117765) (lf 8412553067204515938358) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 9150666053121420951658) (lf 62126769446957) (lf 62126769446957)) (lf 69825364418639) (lf 6641602571436743295004)) (node (node (lf 11879587985) (lf 9371864826031473524794) (lf 11879587985) (lf 11879587985)) (node (lf 35738356244535) (lf 7010429357724455305228) (lf 35738356244535) (lf 35738356244535)) (lf 1630363545429098538) (lf 9150503880653881835548)) (node (node (lf 2080595991) (lf 981896874993221704) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 7969714098252183502870) (lf 120410282221763) (lf 120410282221763)) (lf 3293453) (lf 1053934678895493160)) (node (node (lf 8486322024707295297670) (lf 8634085149367948017748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232641372183) (lf 7305793448880598712356) (lf 52232641372183) (lf 52232641372183)) (lf 3219847) (lf 7896026217641687826484))) (node (node (node (lf 92368171745412) (lf 1008906378532159542) (lf 92368171745412) (lf 92368171745412)) (node (lf 3557072917) (lf 7010429355525432049672) (lf 3557072917) (lf 3557072917)) (lf 53332690018385) (lf 8412526031313100505116)) (node (node (lf 810733704834072708) (lf 112155286896704) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13356277955) (lf 6493974566855176880140) (lf 13356277955) (lf 13356277955)) (lf 132507192090799) (lf 8486484144393913319452)) (node (node (lf 6509830173) (lf 1008926169741606984) (lf 6509830173) (lf 6509830173)) (node (lf 44535388872717) (lf 8191210135125922136086) (lf 44535388872717) (lf 44535388872717)) (lf 3211569) (lf 8412724196293774934056)) (node (node (lf 11342766217) (lf 8412697199984778100822) (lf 11342766217) (lf 11342766217)) (node (lf 5973401685) (lf 8191327239711350259754) (lf 5973401685) (lf 5973401685)) (lf 981883684142137396) (lf 963869282075672628))) (node (node (node (lf 6346382602072256233604) (lf 9150539923744552026166) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 450613) (lf 7969714090555602108424) (lf 450613) (lf 450613)) (lf 195719848542276) (lf 837755296893321244)) (node (node (lf 2214764553) (lf 963886874261880896) (lf 2214764553) (lf 2214764553)) (node (lf 125908377182341) (lf 7453367388276404027404) (lf 125908377182341) (lf 125908377182341)) (lf 16174948529) (lf 6641602578033813061672)) (node (node (lf 1351717) (lf 8265096220299510841420) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 7231979445490303877146) (lf 13893198023) (lf 13893198023)) (lf 3178845) (lf 9371765739143089799212)) (node (node (lf 8633913991695749628042) (lf 8486511200076538052698) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136903762043093) (lf 7969885257028256448574) (lf 136903762043093) (lf 136903762043093)) (lf 1144014369970962486) (lf 9150503893848021368884)))) (node (node (node (node (lf 1597579) (lf 9371954894725486215220) (lf 1597579) (lf 1597579)) (node (lf 4228243495) (lf 9150666047623862812768) (lf 4228243495) (lf 4228243495)) (lf 794709) (lf 1144050654123114616)) (node (node (lf 5435957261) (lf 954865381221597242) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629402) (lf 8781505937789120135176) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16711999657) (lf 954848888547246108)) (node (node (lf 18143888236557) (lf 1053965465221333056) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852101) (lf 7305766418486741418004) (lf 48933703852101) (lf 48933703852101)) (lf 69826438225983) (lf 837761893963087912)) (node (node (lf 88858040197222780681601030) (lf 8265105231896812109908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 7969741127546529169444) (lf 5839167571) (lf 5839167571)) (lf 3457393) (lf 9150539918246993887276))) (node (node (node (lf 13221798021) (lf 918834384642506806) (lf 13221798021) (lf 13221798021)) (node (lf 91882494649641645491159056) (lf 5682227753418909384712) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 123710025195679) (lf 7527046286976412385308)) (node (node (lf 10403094675) (lf 9150539925943575281722) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705583) (lf 6272568601973985820684) (lf 69823216705583) (lf 69823216705583)) (lf 15973834922) (lf 8265096193911231774748)) (node (node (lf 10805829787) (lf 963886874261880904) (lf 10805829787) (lf 10805829787)) (node (lf 129206509461699) (lf 6493992586751244533782) (lf 129206509461699) (lf 129206509461699)) (lf 3195173) (lf 7822338313941447966760)) (node (node (lf 22542605918217) (lf 9150611997831264501844) (lf 22542605918217) (lf 22542605918217)) (node (lf 122610110881991) (lf 7231979452087373643814) (lf 122610110881991) (lf 122610110881991)) (lf 3408255) (lf 8486322028001467220020))) (node (node (node (lf 352267) (lf 8043699250522946633782) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 7010438362724686807048) (lf 1499191) (lf 1499191)) (lf 123710025179345) (lf 9371756723147742019612)) (node (node (lf 1237015) (lf 126450682888256) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 7010501415318493364236) (lf 1613893) (lf 1613893)) (lf 9372026984762366017742) (lf 8412724189696705167388)) (node (node (lf 88521290514576) (lf 1144037459110920264) (lf 88521290514576) (lf 88521290514576)) (node (lf 114362968260804) (lf 7674728322658879438870) (lf 114362968260804) (lf 114362968260804)) (lf 3391803) (lf 9150611973642008690728)) (node (node (lf 792726454291169416) (lf 8412724221582542372950) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8120901719) (lf 8781505959779352690736) (lf 8120901719) (lf 8120901719)) (lf 100059853537287) (lf 1035926877187342388))) (node (node (node (lf 1187979) (lf 8265123229802647207990) (lf 1187979) (lf 1187979)) (node (lf 8120705079) (lf 7231862342004387381256) (lf 8120705079) (lf 8120705079)) (lf 195719848296484) (lf 8264979100320919928860)) (node (node (lf 270345) (lf 1035944469373550656) (lf 270345) (lf 270345)) (node (lf 1026937276495052932) (lf 8191327223218675843084) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 203416228479026) (lf 8264916056523206393896)) (node (node (lf 55528894341157) (lf 9150539935839179931724) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714439) (lf 7969741125347505913888) (lf 16040714439) (lf 16040714439)) (lf 3391845) (lf 954857684640202796)) (node (node (lf 24741897609229) (lf 9371954915616207143002) (lf 24741897609229) (lf 24741897609229)) (node (lf 1117015867454570708) (lf 8191291221909447508030) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1053944576715079738) (lf 8412670159695316156468)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150666023434607001652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040468655) (lf 9371981942711529554020) (lf 16040468655) (lf 16040468655)) (lf 696349) (lf 756690503600504860)) (node (node (lf 5436219409) (lf 1035930175722225722) (lf 5436219409) (lf 5436219409)) (node (lf 1532085) (lf 7969876220142187741192) (lf 1532085) (lf 1532085)) (lf 16712081577) (lf 1053928081825792028)) (node (node (lf 88521223397525) (lf 1117018059967332416) (lf 88521223397525) (lf 88521223397525)) (node (lf 12101460473106039095364) (lf 7969876226739257507860) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1720444884026638398) (lf 92363809095720)) (node (node (lf 127004935774371) (lf 9150548947436481200212) (lf 127004935774371) (lf 127004935774371)) (node (lf 48933972254741) (lf 7010555471708161441828) (lf 48933972254741) (lf 48933972254741)) (lf 3506547) (lf 9150566939844758159404))) (node (node (node (lf 1237127) (lf 1008906378532094006) (lf 1237127) (lf 1237127)) (node (lf 797232803100295312) (lf 6493884492663606050824) (lf 797232803100295312) (lf 797232803100295312)) (lf 140202699612319) (lf 6715425576528734748700)) (node (node (lf 3557007381) (lf 9150566947541339553850) (lf 3557007381) (lf 3557007381)) (node (lf 1144019321196298398) (lf 7674521151578461880332) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1957999) (lf 8855392004271011168284)) (node (node (lf 10671579287) (lf 1080980466318344264) (lf 10671579287) (lf 10671579287)) (node (lf 8634004080183119200394) (lf 6494019608349008805910) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3227943) (lf 9150503887250951602216)) (node (node (lf 3288670245) (lf 9371981933915436531796) (lf 3288670245) (lf 3288670245)) (node (lf 119311441649815) (lf 7010555475006696325162) (lf 119311441649815) (lf 119311441649815)) (lf 1116978478823964700) (lf 9371765743541136310324))) (node (node (node (lf 1400971) (lf 9371864823832450269238) (lf 1400971) (lf 1400971)) (node (lf 30239992635415) (lf 7969669054559328321544) (lf 30239992635415) (lf 30239992635415)) (lf 123709958062240) (lf 7527091322972686172188)) (node (node (lf 963857191810515078) (lf 963882476215304256) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042054213) (lf 7231889365801174908940) (lf 55531042054213) (lf 55531042054213)) (lf 9372022478413690945710) (lf 9150593952646429409308)) (node (node (lf 123156108116112) (lf 1080990361923141704) (lf 123156108116112) (lf 123156108116112)) (node (lf 6376005711) (lf 7674755344256643710998) (lf 6376005711) (lf 6376005711)) (lf 3440961) (lf 7822230229749414133804)) (node (node (lf 90067113590792198824411146) (lf 9150611998930776129622) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526426865737) (lf 7969885249331675054128) (lf 66526426865737) (lf 66526426865737)) (lf 100064618414134) (lf 1144013269854847028))) (node (node (node (lf 1695889) (lf 8634085132875273601078) (lf 1695889) (lf 1695889)) (node (lf 4362510377) (lf 7231889363602151653384) (lf 4362510377) (lf 4362510377)) (lf 1612349146651181126) (lf 85766739329052)) (node (node (lf 50031738724379) (lf 1144030862041055296) (lf 50031738724379) (lf 50031738724379)) (node (lf 118211393151171) (lf 7674521155976508391444) (lf 118211393151171) (lf 118211393151171)) (lf 2039991) (lf 7822230227550390878248)) (node (node (lf 99517145063587) (lf 8412697194487219961932) (lf 99517145063587) (lf 99517145063587)) (node (lf 62128917192781) (lf 7231979448788838760480) (lf 62128917192781) (lf 62128917192781)) (lf 3539301) (lf 954857684640268332)) (node (node (lf 11611234469) (lf 9150639022727563657306) (lf 11611234469) (lf 11611234469)) (node (lf 1794139) (lf 7674737355146901635140) (lf 1794139) (lf 1794139)) (lf 117656804573248) (lf 9150539922645040398388))))) (node (node (node (node (node (lf 1204357) (lf 8634058110177997701172) (lf 1204357) (lf 1204357)) (node (lf 11611185293) (lf 8634112177562782056544) (lf 11611185293) (lf 11611185293)) (node (lf 122060489179290) (lf 8781623065464292442182) (lf 122060489179290) (lf 122060489179290)) (lf 139647037456448)) (node (node (lf 1433735) (lf 9371972910223507357750) (lf 1433735) (lf 1433735)) (node (lf 991285) (lf 7674638242969750470664) (lf 991285) (lf 991285)) (lf 1958119) (lf 1008892084880932892)) (node (node (lf 120409073901723) (lf 1008926169741606976) (lf 120409073901723) (lf 120409073901723)) (node (lf 8486466157489704943750) (lf 7969687075554907602964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1892535) (lf 819747495990444072)) (node (node (lf 125906229469349) (lf 9371954907919625748556) (lf 125906229469349) (lf 125906229469349)) (node (lf 123709085556881) (lf 8781505950983259668512) (lf 123709085556881) (lf 123709085556881)) (lf 3359083) (lf 9150503889449974857772))) (node (node (node (lf 11074084997) (lf 7896044233139708969014) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 9150639029324633423974) (lf 16040452263) (lf 16040452263)) (lf 69825498701915) (lf 8486258964412544385052)) (node (node (lf 10805715081) (lf 8043699252721969889338) (lf 10805715081) (lf 10805715081)) (node (lf 1417373) (lf 8191327221019652587528) (lf 1417373) (lf 1417373)) (lf 136355549839528) (lf 8412634117704157593628)) (node (node (lf 2214846491) (lf 1117024657037197376) (lf 2214846491) (lf 2214846491)) (node (lf 113813212455107) (lf 7010483406417541988374) (lf 113813212455107) (lf 113813212455107)) (lf 3318163) (lf 1008898681950699560)) (node (node (lf 8486285992611741450374) (lf 9150566961834990714964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295793812) (lf 7969849213937586257956) (lf 14295793812) (lf 14295793812)) (lf 3449251) (lf 819754093060210740))) (node (node (node (lf 756683911430455428) (lf 1116992771199598646) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3959857203) (lf 5534689829625983565832) (lf 3959857203) (lf 3959857203)) (lf 9371954918370892693662) (lf 7896017197248293535772)) (node (node (lf 117108525670533) (lf 9371981919621785370682) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362477601) (lf 7453178237092054122508) (lf 4362477601) (lf 4362477601)) (lf 132507192090855) (lf 9150548916650155622428)) (node (node (lf 14966841503) (lf 1053959967663112264) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921925) (lf 7305766419586253045782) (lf 44535388921925) (lf 44535388921925)) (lf 3457325) (lf 9371900844932887904296)) (node (node (lf 92919941079177) (lf 9372026969911710318676) (lf 92919941079177) (lf 92919941079177)) (node (lf 53332287348821) (lf 7305793452179133595690) (lf 53332287348821) (lf 53332287348821)) (lf 1116987274916986924) (lf 98960878862388))) (node (node (node (lf 81000834017446539126980612) (lf 8486457137089800208438) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104465886920854) (lf 7231844327605877866504) (lf 104465886920854) (lf 104465886920854)) (lf 7181475939) (lf 8633895967397272535068)) (node (node (lf 270359) (lf 1053954470104891456) (lf 270359) (lf 270359)) (node (lf 125908377247941) (lf 7231979437793722482700) (lf 125908377247941) (lf 125908377247941)) (lf 202317723467824) (lf 9150620974244193681436)) (node (node (lf 11476967587) (lf 1117024657037197384) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 7010483408616565243930) (lf 14027448519) (lf 14027448519)) (lf 3359063) (lf 819749695013699628)) (node (node (lf 8633859947400709554314) (lf 9372026971011221946454) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8120967257) (lf 7969876249829001691198) (lf 8120967257) (lf 8120967257)) (lf 1035927978913873974) (lf 1116991671688036404)))) (node (node (node (node (lf 1597575) (lf 8634085131775761973300) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 8855491120846208843872) (lf 7449485359) (lf 7449485359)) (lf 745557) (lf 1117012563684425818)) (node (node (lf 1695919) (lf 9372062982216054931510) (lf 1695919) (lf 1695919)) (node (lf 991273) (lf 7674701293364533772296) (lf 991273) (lf 991273)) (lf 15504023721) (lf 1116978477548437532)) (node (node (lf 8043618171440365453450) (lf 1144034160575987776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933703852103) (lf 7305631310497920057364) (lf 48933703852103) (lf 48933703852103)) (lf 25233924184) (lf 8855256902879259574312)) (node (node (lf 8412490009117514285188) (lf 9150666036628746534988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1080978823360118928) (lf 8191327234213792120864) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3375473) (lf 8412670155297269645356))) (node (node (node (lf 13221601413) (lf 8486340043499488362550) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672337) (lf 9372063010803357253738) (lf 62125695672337) (lf 62125695672337)) (lf 123710025195735) (lf 6715389547731715719196)) (node (node (lf 14027071633) (lf 7896161328929044070458) (lf 14027071633) (lf 14027071633)) (node (lf 69823350956091) (lf 7305577262904345001996) (lf 69823350956091) (lf 69823350956091)) (lf 1630361895557480490) (lf 9371864809538799108124)) (node (node (lf 4228112411) (lf 1008918473160097864) (lf 4228112411) (lf 4228112411)) (node (lf 129206375243971) (lf 8191075027137100775446) (lf 129206375243971) (lf 129206375243971)) (lf 3162383) (lf 1116985074618204200)) (node (node (lf 1384489) (lf 8855446078252865290324) (lf 1384489) (lf 1384489)) (node (lf 12617996333166656897094) (lf 7969885242734605287460) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3416479) (lf 8043600170231632674868))) (node (node (node (lf 92368641532038) (lf 1116992771199664182) (lf 92368641532038) (lf 92368641532038)) (node (lf 1387137825643986964) (lf 7674512142180183867400) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 53332690018337) (lf 8486313007608072929308)) (node (node (lf 954848892909928580) (lf 116553870278720) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624713411) (lf 7010483400919983849484) (lf 13624713411) (lf 13624713411)) (lf 131407411994799) (lf 8634058096983858167836)) (node (node (lf 6510092321) (lf 1117012562409111624) (lf 6510092321) (lf 6510092321)) (node (lf 114912724082885) (lf 8781505945485701529622) (lf 114912724082885) (lf 114912724082885)) (lf 3391797) (lf 8634085125178692206632)) (node (node (lf 11879653541) (lf 8486484176279750525014) (lf 11879653541) (lf 11879653541)) (node (lf 6510288983) (lf 8781623050071129653290) (lf 6510288983) (lf 6510288983)) (lf 1008905281906409524) (lf 981883680853590068))) (node (node (node (lf 7526974222789667537028) (lf 9371900852629469298742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120623157) (lf 8191075019440519381000) (lf 8120623157) (lf 8120623157)) (lf 195719848542244) (lf 7527109337371195686940)) (node (node (lf 270357) (lf 981901273039798336) (lf 270357) (lf 270357)) (node (lf 1026937276964839618) (lf 8781532961585907662860) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132507124760752) (lf 6715389554328785485864)) (node (node (lf 29140078370853) (lf 8412670172889455689804) (lf 29140078370853) (lf 29140078370853)) (node (lf 14966972619) (lf 7969849208440028119066) (lf 14966972619) (lf 14966972619)) (lf 3318163) (lf 837764092986343468)) (node (node (lf 1417261) (lf 8634085152666482901082) (lf 1417261) (lf 1417261)) (node (lf 136904298930389) (lf 8191246185913173721150) (lf 136904298930389) (lf 136904298930389)) (lf 1144014370239397942) (lf 7896161325630509187124)))) (node (node (node (node (lf 1335443) (lf 9150611980239078457396) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 9372026976508780085344) (lf 11879702699) (lf 11879702699)) (lf 794701) (lf 6346436651858344083484)) (node (node (lf 3288473609) (lf 963872580610555962) (lf 3288473609) (lf 3288473609)) (node (lf 12819325099) (lf 7305793433487435923464) (lf 12819325099) (lf 12819325099)) (lf 16712081637) (lf 963856087936204828)) (node (node (lf 15944730714125) (lf 1080987063388209216) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 7674701299961603538964) (lf 44535120437257) (lf 44535120437257)) (lf 210015244632158) (lf 7822257249148155150376)) (node (node (lf 88859811120682653817520134) (lf 8412679184486756958292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107619411) (lf 7010528450110397169700) (lf 6107619411) (lf 6107619411)) (lf 3482023) (lf 9371900847131911159852))) (node (node (node (lf 73735) (lf 954863182198341686) (lf 73735) (lf 73735)) (node (lf 132503030849705) (lf 5903588682303826657288) (lf 132503030849705) (lf 132503030849705)) (lf 123710025162911) (lf 7822194192156302082076)) (node (node (lf 10403111059) (lf 9371900854828492554298) (lf 10403111059) (lf 10403111059)) (node (lf 96111964126363120197550110) (lf 6493929530858903093260) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 130857655943338) (lf 8412670146501176623132)) (node (node (lf 10805829783) (lf 981901273039798344) (lf 10805829783) (lf 10805829783)) (node (lf 129207314800843) (lf 7010501420816051503126) (lf 129207314800843) (lf 129207314800843)) (lf 3309861) (lf 8265060171711282511912)) (node (node (lf 3288670247) (lf 8634112170965712289876) (lf 3288670247) (lf 3288670247)) (node (lf 14967054551) (lf 7969849215037097885734) (lf 14967054551) (lf 14967054551)) (lf 3441023) (lf 8633895980591412068404))) (node (node (node (lf 614411) (lf 8265060179407863906358) (lf 614411) (lf 614411)) (node (lf 4228309031) (lf 7231799291609604079624) (lf 4228309031) (lf 4228309031)) (lf 123710025113761) (lf 6863008536317934354460)) (node (node (lf 5838921751) (lf 136347495497792) (lf 5838921751) (lf 5838921751)) (node (lf 55530236715075) (lf 7674584201973245181964) (lf 55530236715075) (lf 55530236715075)) (lf 9372026984762366017710) (lf 8486511165991677591580)) (node (node (lf 123156108132508) (lf 1117018059967332424) (lf 123156108132508) (lf 123156108132508)) (node (lf 114362968260748) (lf 7969876227838769135638) (lf 114362968260748) (lf 114362968260748)) (lf 3473723) (lf 9150620980841263448104)) (node (node (lf 1400875) (lf 8486511197877514797142) (lf 1400875) (lf 1400875)) (node (lf 53332287332425) (lf 7305793455477668479024) (lf 53332287332425) (lf 53332287332425)) (lf 100064618348598) (lf 1053941275965259828))) (node (node (node (lf 1187975) (lf 9371927874227233570870) (lf 1187975) (lf 1187975)) (node (lf 450601) (lf 7969732104954111623176) (lf 450601) (lf 450601)) (lf 15369543845) (lf 8412553052910864777244)) (node (node (lf 729121) (lf 1053958868151468096) (lf 729121) (lf 729121)) (node (lf 8412670172895966150788) (lf 5903633724897170210836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2089209) (lf 9150359772062875484200)) (node (node (lf 88253503491431971867082756) (lf 9371900864724097204300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040845519) (lf 7010555469509138186272) (lf 16040845519) (lf 16040845519)) (lf 3424613) (lf 1008900880973955116)) (node (node (lf 26941055082509) (lf 9150612001129799385178) (lf 26941055082509) (lf 26941055082509)) (node (lf 136354006221012) (lf 8781587032269226901566) (lf 136354006221012) (lf 136354006221012)) (lf 1116994971498381370) (lf 8486457135990288580660)))) (node (node (node (node (lf 2483101701) (lf 9372062981116543303732) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 9150639028225121796196) (lf 11745452199) (lf 11745452199)) (lf 630813) (lf 7527028272577902870556)) (node (node (lf 9731940489) (lf 1053944574500143162) (lf 9731940489) (lf 9731940489)) (node (lf 1532077) (lf 7674737322161552801800) (lf 1532077) (lf 1532077)) (lf 136355549855972) (lf 1116978477548503068)) (node (node (lf 88521223397517) (lf 1144039658134208576) (lf 88521223397517) (lf 88521223397517)) (node (lf 12101460469257547055112) (lf 8191327227616722354196) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 17114718431) (lf 918826688061112360)) (node (node (lf 100617059377319) (lf 9371909876321398472788) (lf 100617059377319) (lf 100617059377319)) (node (lf 12544182333624451366932) (lf 7674638258362913259556) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3252619) (lf 8412724198492798189612))) (node (node (node (lf 1368199) (lf 1026920777310011446) (lf 1368199) (lf 1368199)) (node (lf 1080961229026328744) (lf 7231754255613330292744) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 9371954918371161194702) (lf 810733699129049116)) (node (node (lf 5704491029) (lf 8855446063959214129210) (lf 5704491029) (lf 5704491029)) (node (lf 1144019321196232862) (lf 6125012663782550487052) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 62129856929895) (lf 9150539909450900865052)) (node (node (lf 12819095707) (lf 1117009263874179144) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478226456714) (lf 7969759134248457289750) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3309863) (lf 8043735271623384268840)) (node (node (lf 26940786647049) (lf 8855491114249139077204) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564384919) (lf 7969786166841337839658) (lf 14564384919) (lf 14564384919)) (lf 819747500218302504) (lf 837768491032854580))) (node (node (node (lf 1663115) (lf 7896161326730020814902) (lf 1663115) (lf 1663115)) (node (lf 105015642742935) (lf 8191029983444245594120) (lf 105015642742935) (lf 105015642742935)) (lf 123709957996704) (lf 7822239228152575868956)) (node (node (lf 963870385950048390) (lf 981896874993221696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042086981) (lf 7453250294686092181516) (lf 55531042086981) (lf 55531042086981)) (lf 1974385) (lf 9371954881531346681884)) (node (node (lf 1335331) (lf 1144040757645852744) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 7969930271034297679894) (lf 7449747535) (lf 7449747535)) (lf 3547567) (lf 8264952087519248678956)) (node (node (lf 129205167038635) (lf 9371972927815693402198) (lf 129205167038635) (lf 129205167038635)) (node (lf 5973385289) (lf 7969930285327948841008) (lf 5973385289) (lf 5973385289)) (lf 954863185621057590) (lf 918833285130944564))) (node (node (node (lf 1302667) (lf 8855446061760190873654) (lf 1302667) (lf 1302667)) (node (lf 532533) (lf 7674611221371986198536) (lf 532533) (lf 532533)) (lf 1612349146651181094) (lf 918820090991345692)) (node (node (lf 120407194837147) (lf 1026938369496236096) (lf 120407194837147) (lf 120407194837147)) (node (lf 963883583311200390) (lf 7969669061156398088212) (lf 963883583311200390) (lf 963883583311200390)) (lf 2089191) (lf 8264952085320225423400)) (node (node (lf 125905424130211) (lf 8486484170782192386124) (lf 125905424130211) (lf 125905424130211)) (node (lf 62128917192777) (lf 7305766425083811184672) (lf 62128917192777) (lf 62128917192777)) (lf 3359079) (lf 963864884029227052)) (node (node (lf 95119232770189) (lf 9372026973210245202010) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376087579) (lf 7969885260326791331908) (lf 6376087579) (lf 6376087579)) (lf 126452897726528) (lf 9371900851529957670964))))))
set_option maxRecDepth 524288 in
private def p18571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a457b4b2b82b600f401d8b2b14b6039c5354b2b81ea03a45954421884230e265ec029009932ee167833a997300cc1794cb7851209fc3804cb5807e069c009809099670b74658c46708d932be16d846c995b115c22c8405023a0e92641c4b9190612ca655c33106b132a62338c7d98fa12aa653c4bf08d212aa60cc00718312ee601780709727158c2c94abd84b22e4a55ccbb9157a0d1c55c4bb986920d2c5aa4b4d969a096c5dc4ca598221462651c05f00ba12e2650c2b319192e761f583a495c707d40f88ae295ab2b540f98b9c993f017c02c838506ad2b3e233846e8c1301fc00880da8bdf18242f782af0bb5182615682b30c11102e02f805b0872102a561c05f00ba16b2556cac3155a2c3408b8ace95872b0c5b34c9d87220d5a5b7cb6f170604545744b0380be016c2044ac3960604645614aad822604545564c9b822e2b4a2f8c4270be1326610f8169034d2df627883ae96db2df408a8b6c992f0dd41824c9582ce07922c2c0a70b0916c62d885a09927119c2394c9189ca312629485a896af0c6c18b8b568a83082c11885411891323e09e80b701c50ed61da8c7f86e60c1214dc36d18fd090e09f829b04420ae211fc24300f608fa646c1db09822f12645c25916713226232846e990f14dc2b940d3816a042a068c0d3000e0342642c4c10a31320e11181fc99030fbc1d24c7f85a20c0263ec46d05f3158c2c542ef85de002c17c4c7b85ba11b263cc331042931de286849e98eb13a42594c7385ce0e9a638c331081131be173847898db0e142314c6b8662100a634c2d506a9319e1ea850e98cb16942c54c6388ce12ba630c05901420242037c02f00dd317e19f8343059e0d6a0acc0af02b1317609e80b7021508562178402823b02d409a811d021501ce201810c8073014c01c8215025e01ca62dc0ad02a9316615280ce8caf0dd418045b3828a036a2d7c0070a6116b626484b68b5700f432b45a7847a02b42cec08b02a9056622b81588b37132c0484027804e01322cbc0070091163600d82f28b0f049403644218ad610822c2c0270a6114ae05380250a61083610681b1012600840fb852a840f00b409282068b07142406e452b80a214aa0eec025009100de106803680ab01540ee406780a2019a032c05100c9065e01c8196864b015c19245778b4e166a2b8c5a70b0515a62d385688ac7169c2bb45338b5e14ca2afc5ab0ac515262af85488ad715c42b545618ae215822bfc5970b1915e62cb85848adf165c2bc456d8b66161a29bc5b30afd14d62b7853689eb16b429a44218b3a13d20b1c56d0841027e01c81628047027c011853098a700fc6294c3380ba30ca61ac05d186907f602e81fc8677017c19d407180b201c20d2c03f03490cf602f833c8683017c1a041ad807e06b20d4c03f0351069e01f81a6835700fc0d541ed80ba07b20f2c05d03c9079e02e81e683d301740f44c1580ba30520f5c05d03d50c06020830081b700f406d40e1807a0382071c03d01c5013e01d804e80df0164037406d80b201b206fc03d01bd037601e80dc8217016c085410f80b6043a181c04106050c16020830485ff0b4417f4c578156012a62ac0291849302e01f8c0a985304dc2ccc03d0b31151e2cb8546840f028402c820700d915066148540860f01041834877827611222cfc4090889156626485248a7b14f42cf8558905320a441d82af10ed306600c82f68cdb02a42984657826e024211ac0291831084632b82b10cd900de01b823482c708440b1433f80be0cfa1a1c05f068514e625f8964832b06541a14235837208d429c8162832b003c0484073832a01ca381c2af0e050a4603c823c83bb0a440ee4595807e1652624c05503b915562d785548a87150c2b7852c8407016405182031891314e10c81a4808f01e404280468b2b08642ca45a58b4e16922b2c5af0ac93146011809f0091313e12482b30529048e05081228b6316cc2d8851a989b00940264c47813e311a2a9c0a702a914be2d98552846714bc1194c4b982215ca29fc4f50a7e15ca624c02d00d9311e02c802300d931161b7844898830094612404b804e012a295c065046214ac614c5ad0a99011e0128046824701640918c408a6300ec0234195832a14c2086c05b0219166605980da8a7f16cc2cc452780be30a20cac1950a4e14fa621c5b50b1316bc2c4416382c606522a5c2310a5f01cc2a585ab0a5d3106015806c8b2b05940d2404d80760132294c5290b2930fe28c8c139826143a61ec37906a90af61b9845a85770af404582ba8a9f16bc2a74c3b893a08f261cc2fb075d166e2cd84f4986f02b411e45678b66159a2a8c5a70aa130d611081e49867087c0f34c3186620d521c9c51709c616c42d9858e87170e2c03e8392985f001c00c82f083fb059c0fe81e4985b017c1b682d1068514e629c85ab0a9530ae28283c300820db418042ff80820db417f4c2986de0d0a613c0a7026e0552612c0a7009300ec024415d8166033a0abc15d00f2055a025c03b03a2012a611c0ad0481308627b8c1f89fe127a60ec3c30a0a306a60bc05f059e305a60dc367088701041668300887f110c046843e983300ec0558048982f0d3c1b2833a982b05a40f245758b5e15d2609c5a1182316cc2d84c0f845a139a606c249055a0a4a605c169043e06b2604c37b06fe261218ec2fb0639) (ReplayFast.packedGroup 6 0x335c6ac8281136a05d456785730ada35144dd849304fa1d126b1cd610eba1fe43fa87fd0a1e168c2ba8589159e35140b887f709261bf26b0c7ff050227226aec96d053e0c844d98cf31aaa10644d689a90f1a05d4233849108de352c4d54cf392da33cc20c88f099e7355420c8cf29ab30a043ca4d5588321fca4d9c419136525b61d6896d05420ca466982a1083a356c4b684971aaa0a8420e841505021b726aac3ad12da0a8420e83291aaa334e1c2845f19a61014083815499a701ec0568cd309dd25b620e829f12da0a846ae8d590c7e18c40ba868d06422b3c2b9856d0d1e1a442488d450d1535761908d5d1ac209fc3284d6184fe35822d3c0ad0b4d358632986550c8235842c58563196535866a284910c9d357613f864c9a9715cc2b68d4492db10744b68d4b05020a843464d4b92da10741d6829f1a9635741c2845b05420f14344863102ea357e6ab8ace9abb352c20e82a11ab710543434d5985421a226a5c28112db10744b6841d075a352c6aa838508b60f146ab8cb3054219026abc56f0b52143a6aac2a11aa710543254d4b8542193269ec38508bd34d61c2845a991f08ec11b8090975334f43ee4783902a131440643ad875a140c15087831752197c34082690c892ea61d68783191e2ea2670c86904d223da647c503191e20dc137826b11f612743904c8f8a06107c134885292df107c4b74ba98f06107c3f44783875a10745d487828ccf199c134868c9753140c150896b083609a432e4ba588361a9a4b5c41b0cfd1e0e150841b0c850eb614f8d49053e0a8467087830c6e191435b81750d8234c434082810d7e1a9419e801b0016064427d84050d620a6427e83ad0cbd1e0e14f8d49053e338420f89770fd21e0c1508d3112de05d469a89751a1a1a9419e801b0016064427d840512d60a6427e8853075b323c1588b3717520eb45d24d3585023432670c2a1083610743218d490542107420d86ab06421a9c2338d350d5a13ec351839509fa13e432e8ce11a9535461bc8d4f897a13ba6a6c02d00e1352e3578d450d511a9603e86a49a9306346a3833c831b006c005818c9a8f023c03e8ced093208f26a2c469098a12aa6a1c0b1047934d620e841b1a6930ee150864492db0a8432846a5811e30ec676418d859e11e424c818c8d431a944b686a1082e1ad24b6c419083e25b2352c41b082a10743524d2d8d7e107c4ba4d0d91b6107c3404d079a0e1ff469688fa9a0f34346834d4185021afa695c2811a5534fe13488809a7b13143ea4a1194222454140880e99c7338c3fc4d3b84d2216a69cc3d90c7d34de13c86fa9a6b0a0433f4ced86ca33b2699c1090809251e1e583dd128d34c6168836d067934be5f98bed06122f9a696c26910d934ae13486688e031c0413887ba9a530a044f94d27845213ba692c34f0745348e2778239094534861b2845a9a3f2c2c6534d1d86860d941ad4ccf80be00740668cce9a3709fc48e4d1984fe24924e6c4291399345600582cf1a29345e2c58563196134561d380b50199344e08e845c9a2304fc15f4d0f85161bf2686c28104de20da487c281121d342e137883a9a1309fc4944d01801e3402683c7cb1a0b09d43d54cf999f21f42681c2750f5d3406044834283db0dc411181ed00360d0a67fc281121533f62618c3e99f70a0447a4cf984ea1ec265bccb70d1933de261851699eb26fc26189b692bb1304262895c941313042628a089373130426289b899e70a044d849d78856275a678c26910d133be1c28c5e99db0dc42774ceb897e26f2674c2fb08f9258615788c292b7256c4b04ce7898230fa60ac91d04d22212445c88b05023052445c92504d2222a672c57f0b721462671ccd711ed33861228cdf8aee162a66ec4c30a31336e09a80908e9f09f43a74cd98502245266bc28113812c2e632850e87b309d431e43d796160b0c58643c787ae0f641e3894899ab1f5c40d82750f6d334e24584dc996f0a043744c1584de210a571c22309b12b565718ad483bb02ac0ee4037812e00da033c02100cd084e1468cb680ab084c02a4bcb826e03720acc13b02b12f2610f8c1494ff2f2c5e4830d14fd334619e8ccf859e0e9a666c2f30745332e1bb8223012133260818404998f05c46444c9b843206aa102c219014608122c3c0a10b0d16560b281a8838b07142ca4a6b88721012523ca6b19362daa079c0f3148d257e2848507060514e64ad853912bd256e26184c112b5331614682870f8d0576012815c9987059c0c74c338282034a609cc130a2d2df60b48c328c770afc28182b88c4b0cbc25946178c2e189431681730c7518960b781710c99185e30b862502ea186226bc1430581135626a808f09ad2bfe017806c94a329440748afe96d30f341e78ad187aa26c2564c029009129ae08c811315910816102823c94d3299c535830914d12b161848a5a80cf07dc0334aa383b63032521c4c308f9153627a854c86972a8c1a58a4294c32df423e4a4b88ca11b2524ca4916d2045c5684a498232044c5624a37866212ca51ac2af0a3528ce51a8a4b146604545244a35946a28dc08b8a60946b04640898a348bc705d423a41b5836a178a2dfc2890b7d32fe01e803b197d06d61bf85e8836306c40da8a8894a703ac5294cbf95ee32fc0778cc181ce291a65fc03d15ee00ec61cca5301ca292a57bc0f501e2)) (q (ReplayFast.packedGroup 6 0x1546342840d0d0d122e08880bb09160f6614f83d8891702ec245453388562752245c4130832191a1ecc62f08be15dc14cc08d1309046e2a88563049e243c23940bb817627e414c80bb048a332417383a707b20a7c08d87f887b3091414c80bb053e0b9c1d38cc9023609fc164c91908321a3a14cc0bb048a0b2414382e707460f1424583a719920c8414f811b05321064327850f0b4616246a28b0b0c7d0a66406850f08d2168c2c48d450956205425e82988593091420281071a6633244d283d90591046e1c2845f02460d6a05dc245080a041c6998cc9017614cc08d8cc9090b09fc347411b848a02ec6648d33080a041c2998d1b06421064242811b04fe2462299c321102e14cc3fc811b88ce046a299c653090b26943ce40bb853e0a1c05d43d987b20a04321868687b3107c20c86668177091420281071a66332416480bb0c9a18fc32083d90caa15bc29983e3090915be66483d90caa0f1424243d98a060f62242c64d08ce0c8428785a50b46193c2ba846f0926185a05dc24519921014699810705920c8420c8c6508ce14cc1e280bb0fa20e1422f8155015a13bc28784bd090914ce1228d2508b60e8c16a846706421f9465885730ade15b42d484ab097a0a643c1850f07a2141440040bb88ce33242028107064202ec08dc38508be055405680a109de0d6c25e82d518f902ee20280fb0ebe0f1423383210a1e168c2ba85330b1211bc2368c6303ea0b541d380bb0296046a632c28d0fa50b264d282c898770e8c1d28c15859e32e2585c2750caa140c31e49fd84f61e924d2c985067a006c00789a18016333a4c2c07d06ca25b60aa845e921f0b5405d83a68ff3204c20c86528fe31e7435684170db91e7620f841913091e3632188e1083e1a1a321c417083219fa318c631130e107c36f4631882e1064357455b8b1615c423f42c985921fac20f864a8593105c20c8642806300d401883a6848b0b2412287f90c62156c47b463185920914671455b89fa33c2122c29f0ab60b2412282a10c6218b23c5c9a5082225c23a1c4c519ca3512352c29f0d491b26430840d10c51ad63c5840d0f191ace0b787428c5b18b420684130d6918b64d084190d65063614f818c8ab70b242ad862d050e23ea316c27f0ab5157620889748ab70b243fe87cb0ab60b242ae455b85921ff43ff82450ab618bc190845b078a16943fb82c90f96124c68745a5961635122aec5031a09156e16487f3048a125e20687f08923351462187ee85930b241228491092e1b22248c90f059309143ce849709220b2224bc2450c5e18b2164c2450f3a18bc24b829f08be15dc1b8852508b6117c1508ced055608ac1e281490a0627f4164855b081e24322adc50f0b4615d42078c3a85930b242ad855d0aea1694287896d1966103c4a749fd881e107432449f9853e35223cec2450542198e20e8662892f09143ce862f092e18b614f862c892f125c487c245081e201c67f89fc8f3b125c12286c88d9f103436746c9881e10544f74497892e1074122829f0c620a84331c40f082a1b2224bc24509220914331862f053e125c60a462f86ca18ba24bc32108be116c2bb83c5011e01f4676890f081e31943ce89f7092e131411e849313f1319628785a30aea0a0461dc8d119662422487c40f121e280260ac245081e30544044577868615dc62f4c15851a1f3a42fc28d0fb9124614f84908fdf131428b466785022382331c2450c6e103c3318415120d198e20a8d288c8f0a044834637881e105440246318d4a18b4317c385067d18b6352833f08be1a941a1857719dd1866050806c8aef002c2c34491831a351c1a1425d8852145a122c4910a060a6425e824504ba140467084ff0642186447a88cf0aee23b230cc4ff0a0609a4190886710be212c2bbc46905f612ac2c5857108f9125e233817509560be4567448598ca12aa12ec24509220a6425e84ff06421fe43fb84690956162c2b887e10a0233a43f742458922091412e84850a06125c44544858a061edc24b863684bb140414c84bd0542140c27f832104ba121420e86830d1619641ca8469182912161508503083a125c69543b3882a198a1d6c5370b4109762808299097a0a8428184ff06421074327863d0c82191c234839505f60f24255858b0ad215c42bb83b304ba12121cdc5a90af211f2122c3ad09220a84281829f083a09143338650848b0a6425e82a10a060c8430c862d08ce12ac2c585630c5e18c432c8175048a324c1cd85768c5f119c255858b0ac630ec134862e987705d4567462d8cca09a4344461989fe0c84326862d0c9e119c255858b0b4a158c6638619082a192c1c2845b078a143c24e8652982b091466f84aa8533149414c840492db0a0460a46378fae09d440d449192da334c24882a10c8a1a0424b8d408923334c4b6829f064230ec66b82a10d8218dc35d86b702ea119c248846f1a961ae266bc96d19a6335c150868099af25b46698c3b05020a8435f4cd3875a0ca40888cd719a633ca6aec469098a33a2679ccd7092e33ca6acc4191361335e4b683ad053e0c846ae8cd71ab223f43e5877511e623dc0ba8acf0ae612442b68d4511e9356613f875d0ff21ffc3fa8d5902e2127437e4d59959e15cc248856d1a8a1fda66bc38508b60f141908cd70f961dd4479817511ee2b3c2b785a90a1e23ea66bcd611ac6) (q (ReplayFast.packedGroup 6 0x24e25881ec80cf024c0334b8581662f2a4fec033185e033a022c2fb008a2a824f9c28d108526c6219845e8b6316c4287492980b2017c1ac46058a121a1a141c4990505174e302827f0ba51b3e5c28bd1058e2e0a1a0c34119f11a1e367868713f9223e143828d0f96103c3e7460b87ce0fa43054147828e0afa30bc617136227ca37dc88f12510a0e15282138506084c37d4bbd851e2e6e13d8704972f133467f84ee83f3076c0fc4b89885e10123a1c3230e852b965f08cec95b70b941d34ad595aa2ef456d81f7172d2b8602f8b888e8f10543a34ad995b22efc57281f517412b6656c81f103ee2b8256ccad903e62e6a3b1c2b1055e1d8a3bbc775082a1dda223c369088d340e03a808104793406080840497c3023c5f04cff842e087425a4cf1842e079209ec13d01b9334e13d88328523022c1484be180fa08f25edc16703d5294652880f101ca29725ecc13d016e036a5c4c2cf00392c7604781e481db2e2454e80ed1639232e03c8cd28df70a1c14786fa845308a426e437386e60c02447c8cb055a223a5e6c4b30972059c66f4bbb865a0d5201bcaa7179a2f8401b8bba8b07160c1334a879076109c41e48ab950e2f641868bda81ff03fc2024847855e22aa418c831108d208e15788228e3733c447d47158ada12b2389c7130e360ab439847038e2a1c0c3824cf1882a2462227c3e7089d2f0e5e88ba703e22f0a671c07b00f20afa66fc4b9099a0792402c03f010e201260ec4ef175301ec03e84dc871b0da41c6471585620acc38a41a7844e069a5b4c3e107ce24e2423c8a10566211a4d8c42913a51fe63fc8b69136123b65d487d68f1323b43c4485f983a217c66f4c1d92520a1c3ee485f8502217a413c2af0562209a5e9c04903a92e1616182c516f10f6e1ed8c1c96f72dec16182c717092dee5e982c516f50a0e671821305061cba388ccf104e60a243884cf384e621b2678c84704ee1cba677c895056620da62fc28d109120c615882af10612d5634686f904e61bea4cdc2af19b9201601e8085057e099a32ac7cf08561f32229c2850caa114a142c28510091e263c488fa91db0f84476475b85021d6a1efcb5507be0f344a44789879a240a193c35718be0c9c293477f8f120f741e5877e8f131e241e8877c928f251c49d83d1133523b646783d111d9264e4c983dd0796250a4c9c99307a224da5aac99d07a624fa3ccc795079a1e6252bcb5514ae0c445a84ce99086035c4804ce5850e27f614689fc99c7084c3ed4ce180f601e41604cdf9a12207a66cc2cd0605335e23384aa832b0dc40ca4c91898232442874cd5897e33a22a4c27f0ff907ee2a481fa99a701f4224455d99a6103c2ae4cd3934e106c4c04875881e21d2667c28d0b91331e17083a6997300d417988098036063a367c6870d9d13ce2798808996f05f40c2801c994b1c8413a870a98fb31f447446418c82204a64ecc9d0502340a64ecd0b0f9d31f669d87ec8467345c2be420f813a13841078232988732942c74a0986f20d5a0cac05f032926165048985142d14762be8c430a392746213842913a131a620a86b498c733942be468d84fe1a322bec467095915262a4857c892f105424b4c4986de110261ec175191130761f283cf126930561ef83cd12892fe603e844696d30f9449f4b0b8642329a568c321187928461b7833e93f30d9419f49d5864231a24e6c58f09c526962148cf6934308b427249878a6e163a4c2c4bf14191fa620b84150fd1222e1b7833c901f0f64624850e900f002400d82f0900b201413a8d36900b1be414587a4900305fc23c47f987b60f7c4a947bb985230723ceccc50fce09fc46b4783882a103c48346558caa09a4135872e850b0a04142826f0e091d3e02c805f00ea020c64e43c78e9e0f1c1f38b6913391d3e3ce87830e9d1e7656889948f070f2c1ee89448e9f254c1e489da8e0311a425f84ac8d9f1eec13987da8d4b0fe41d144538e021f6a227c3d507d22512226c44d17ea114c5c2444d889e11345c0445197062fcc2288bf88d1b09b414187048d0f09fc143826d108d199e1bf8c0e8cab1c4413e88468ca334741ac464f84da09fc41e464d85a60072323c2cf0679122e215851687db0fb41d143d98986138a1a0c2870c81091617d8a42831b0b3c1a040bb831a0f640c680bb048a201c206880e848b02ec122818d0c8e0a842bb8cd905331064367418d848a122c14c83ef1902116c1d18d25031a305214cc245091610140838d33199202ec14c89a5070a117c0aa807b015a13bc243864d09b9122e66480bb0916194420c880e8917122c66480bb0c9e09fc346464f8832245424e874e831b0d940c6833c8c9b140c4458cd4891702ec6648a110916106465b464b846e0752245c4190ca102ee24582450c8e02ea324c4271399191e68082a10d4a0d0c00d80191341122e1228cc90176101468a848b0d4a0cf2245c2450176332424582e91a66144406683a48c8705d40b986f4891714441d140bb81760f6424544f384fe2432127c4f3049d046e0ba811a89170a8424580bb0aed190669f89188c5f00ac051806c8c2f10ac21389da8aef15dc4f984130db915de20684190da1122e150848b01760f642bb864b082620122bbc40d083219222b7c56f081a105c4c1456f930e10444fa448b8176122c15083d9050215421ecc2a107b1) (ReplayFast.packedGroup 6 0x205e48e827f102d0ebe1cb842b075d0dc630b8a0086bf0cb458240a586e22b8a037c0a500dd083e1af820e8ba7172c2e943df926a0f7a4a8c44b18d1253616683a69287250c4a88429129929be2008a6e905b100429347818f0220b4189830f06162a6a3c0c781156a0c6418a8a9e956b2ff418d8a968f031e045ff4121881204841ab481b81ae2d7a3ebc4c315691ede3eb828d103609cc27e87b6967b04fc08647bb8f760e8a017c02f0b0d2cd62328c7a9667119423e47818f023012518c0af071e116a516c2f5005e0d5a514ca31145213145164a318982130c5134a2b945628c425f8a2e965f11a4262847e965b0cc42a6499f87c2267a594c46519ee33b45214b09897212cc11184da956b310c271493587d20f541f0893487b70f6c60a893907a62652458c033116129c65848a7115691eee22d87bb08b92c4611281ac8ecf1d9c3b9454f85aa0fb2127c1750aea153c127846e8c9b031c1d0864c83ff0ee468e41e7920e11e46558167005a07fc0f34a998912342a530c5670a6e298252dc36f14b50d2654d834915312c3e55c8b52961301845388b3303ee2cf2583c28904ee20ca57ec009002e033a2cec07b0b392b7e260857c91b30ab415988d8959b0d9419d4acb83b61c021cdc3d105f60e6c2874641904e20e21a0c3410c812b0641e84171069286630b8a1881ff10d407f4ab79aae11d2559c01b03ca07ac11186249563005c003818e83f707ec237459b899a166a555c2e9074d2a9e2bd8561063d2a7614e82be94b70b3c1a14a4f883a1a624ffc41b12fd033600c800b019927b64f68afd01e2296a4f6c0e501d2293a4f3c42513cd273e4e7842913d927c64f889d113fd29be0a08c4894bf297c59780e914dd297e07a80e714bd120e17d84828ab73514234855a8a2b2a9c554851515211e06416831715411d9e14682730f0213f43b34a7b88ca2e4a529cd3f14a5294625f84e292fb076c149496187f20e920efc1df0971078e00e81e3120f0cc425c41e780da01ec0528c3103cd231e483841d1ab123161aa8359113b02940364545897e11a42a240f394a203ac07c80f29137135426d8371097122260c98266910f13f425145ab88aa11021bac40506850c1e1ba8306815b02b42d5482f80160122323c34f0c8d20b64168a9d06223002416c309061a2a923fcc7f907d22da23f6c41312f91f263e4828704fe23a23e4c7c9051a1fb23bdc96112391dc644e88c7055a22223b7c887123e0ab4462476d8eda20fc159889a8edb0ac4157882c8ecb227415882af105d1d8e3b187650ede0acc3bd47638ec61db4156877094a7294c53680e91659294e07c8a52906303e453246fb90621bea539c465090129c653881f503e22ada538cab303e62cd2524c0f501d22ca2482c2cf05e9096612c8b4c91730abc158882a916f105420c862090470ac4411486f90de22dc15688fc90e722e443982ad120918ce3be841d0c6525c657b8cc1187117d617a82cf06ad171620e841f12e10c8e36785c481fb076c02f805900ba016c0318adf15820c8c07e85f4948f291c5584a3d8a1a084a2e5c28d050e172a38ac2a502a9176e14685da8a8b07e40ed87150a89045e566811716c928ee08b8aca9473292455546758cea28ec51c81f1147928ee0f981f514e522c61d082f48ceb28ec53881f714f519c64588675082a19c2458c419083a22c2582c0191603102468f840293eb23c420c868093df355c65849078d7e105436e48bb8832105435b480b901622ec20c86729017104c20686748f3f1b4c20c89f48aa3154420c8413120d0ca6194843108050a6614c86d9082627ba3a6c19303a9190e37f880b02e21d7a0b7c6430f3e05bc3a6453f8a7e11b21a9c7e10502233a037c35300dd2afe0d681d481831afc060865293c332146258ace8b1b0e942a6c4091866100a118c0090b19082e0158070812f0b9c1d1401f812e082c0b0801f03e206fc118854d02ed0a4e15982490525248e05a84048727130c1c94119870a0d52089c11902262afa1e6c9e1079a26ea44ec923113a0acc42041a5844a0692557c367060902be22d80af08b92aae5808aae8a6b14d45554ab195622c1c08a8b1096032c3c08a8b048a6b2c0408a8b088a5b14d42964d3f81ce03d407b8a5c9a77133c69bc1e109692c961b78cba825704ac5924d2b80f202341c7464786ca191a694c32108052bee1888afa9a43042c598c00716610a5612482949a3f05040854d1d828a0382660c0ef02922bdc660454182c207c42a04b3180320bca2cbc66108221972228c2571661113636b814f0d15087e2268450827b05a410f81a4808f02cc02380da816f02dc09e436d81c2037c03c859685a30db416883069a37346c48d814d0d21346e0a7814b0dbd345e167888a9a2b10cc2024d0f8166037a685c227035534262188d2108053416682883505021ea2682c27504de1f220c8c03503211e661b7833a8eff1dfc3cc4cf986f60b6c5c9c4e3172611b2676c5790b712b465688d1e999f0dec1ec454b99ba312c644435d835e1434252409d813a0d742a54c61806a2b8221cc4390805047e09a810a801b047c09a810b001a31820b2c16503492f2e25981e895c712c45714bbf899212d259dc26d04fe175a331c287199d096612c8257167518b60438085007e00f414e82670a060afa0f6c6630c59)))) (q (q (ReplayFast.packedGroup 6 0x1a761f083d513311a6e20d86a88d33198c57f4643851e190a34bc01b0016063a299c53313d50dbe202836f0a991a4e5e584b68cfb0e9c69084048cf714341fb466380f22fe232dc0cb0cb5043e1ea899e816b02d4087465b818a0072326c41d081e1b2a321c28d0e5118b60598a468c0f19f420f88cc8bbf02d40674407880e177a1d5c3ab0cb61a622f2c5e5145624aa2fdc931083e1a721f5c3eb0745175e5ce83eb0f75146e19c84b2852b250c213842b128903ee1598c110a5e146c211829501f610120f8cc9103e22b7a2e4c5d70b9117b62f6869487130e24419838911b222421c4c8a5055a208c42843538ae615b42be41e389ee078c30385fb0cfa18b41a9864d0cc60e22303c4f706a618b42fd828d0d3e190c3038663874a34542198d128cb71044349462d8bf60d4c31683ef0cc60d4c31683ef0bf6196c20c82730a06213232dc2730a06196a331c67d0c9b106446946438832254a316c5030465181e209894e846708cc66988d687ff0e5c1ff83b08c0702e4555801c8c03180420f8419125d180634d84170d250e2633e841311a10d3629281390c750d2e09b80e0868f01f4046815481130e24074808906960d1c1a68a408bf713dc2fd45ff84fe09cc3d345fb854a1e722f6c69f07961a5a001c0030cf5016e001805a8bd7000c64745e7800619322cdc0030b3517760018c608a7f000c5704451800632da048c00301210076001801c8723073c277435389ee0e4429f8c2108a20d4c34a85e7083224e21a9c93f054a0d4a1c8c53f184211441c885e7080d0e4629f845118420a942f385dd082a0e4446945e9899228da2f3c4330a020fdc69a42438ab2140c2028243177d179620e841b0d25178621985590a062efc1218d148bbf24e420c8694880f107420a869a80e701cc20345dd882a254a2e8c43318d5170621985d088a311442e088ce8ba3342451845c1925624fc2e08a2a88a317742e8841b08a223322eec41b1265174620e841b054a1a4a2e4c5c9126d161e1c28d3508c60c9c050858715fe002c293453f8ba2233c29f827f0fc114fe49b84130a7d17462e8840f11a209fc3f145d7881e293a2e8c40f054a293a2e4c4130d29170615282810fc116fe4ea8cd68a870a3c38e453f854a1a52228c2810fbd0eae20f841312590ba617082e9021100b60388bb9005a11e20f1c29d0f39042600182f318e204240f1439185021f9216fc2df119d0d261d58c2a852f10cc22e4161945a30c2032c2e10745015601081f502c201942a1805484670a34139884e836b02cc06e4089869228fa043c46919a9021655e8451166d01060c3849e807f076c119403d897e2682001c03f00060104316803c80ef0f4c17d8aa101d22d6a020c28d04e617aa01ec003007a198c2e8403d84fe00fa001c4fd000500ee1ca846505ba14fa001c5bf0005003e23282fb08da321c52140038bba13dc2f6803f0112021c0208297093a126c24a84db0bd2003c2f384fb098617841e982fb00060fbc603400f8bba02240428077072206d459540038bba1794020803d0076003c00182f50bbe0b7454b80e916a116fe139803e852f09cc2df403f807e0a5c3318602852f00fc2e484fd167500fe14b803f0b8217ec13b85d68bf713f428384a4807f00fc12885fa8bfb039c53345fb810a01dc38a8cbe807f0a5c0438077007e00ec0ea82a304810a5e32182970bfe141c2eb82790926170214bc643052e17f428486d4852f17ec321803f007a0f4445d850304ce181c40282ab187e12f42628601052e12d245dc6430dab09ec2eb46438c0612742e0827709fa175a0dfc1bf14f10be64c384e4858f0be466b41c7917626a420e86d482df05bc321405b80b6336a08bc1171559015e0e3802680a3014402b8ac6813701fc54e4095812a026c56942c5858a0b1c5a04ab995722aec32c82790d1d2aee138828b0cd12ae630d862b04ea18721c4cab9161e2aec1a68b5c8277118c09d845a8263023419d412f851a0a1c3ec412d871213ba095c92704fe2072094c3f91875049e093812d025204c45b341278256049c0978b26825704ac5914a0581d2039452643d795f203c452a4117858a0aac161811707ad21c64c28a0e8cf701746654605909a21ec17d887084230844302867a83e72e6456b81f3173d14ce2998a049297109c212894a817702ec2014abd84b62af2515c41f08361a5212fc25f16210f3e696841d08361ab21d5c3ab089e0f3c4a94a29945228aa615c44f12920f944ed4aff86ae2bfc1aa4c1589d612d2368c40f0da130062328cae8ca70a9c34782a30ca50c7617d85730af614dc2b08b331aa20c72452c82311492ffe20786848f9f0a1c3e74a018f5e104c31e4367857e086c69342bd86ce0af23e2c28d0f8924363478413121919ae209863e899f133c259421184221816335869105661962057c0af02aa1172060c413140102fe27d82a30c0902f606080bf017a1ff249ac3eb126a2e723e2c27f0f89194e13f865297fb09fc4094b93850e1f425b4c14f0db926ce4d986c08cd70abc156866a96cb10746a949f593ea10746ad4485890a194c146863e890b0a1c2424b05960a100a5a9cb3116012d366828c7c960b101462e8c2a95c7302c0d6822709692ad61dc8a9f98ba101254dc8170edf0a1c632476d8eda1dba055c0ab03a924d65c4842f1a25) (ReplayFast.packedGroup 6 0x29fc00f81f2915b2d7c5ab8a5c90370e2c40d484f95122f7c1888bdc90372524427837d103507a60f4816a86fb259c499837d12a522a623b83a6914f01f457f489f951a0c24547487f8cd2106444044898912075218dc31b06222bc225dc2ff09751b3617f8c97096517f64fb842b13b90f9653485fd01ce2b1452c434987ca0d2233bc3e90d9914e629c867687cb113c1f2487988f214fc25c44bb992e12ea111ccc3096906fe44d84b48373088c0f241b1837e06c453b81b9174106fe5d981bf17291486290850a90eb29dc5d88311175d21ae01982f48f8711dc3e1486590ca06dc0dd8a8890cb29e40e18bb290c3218412d8257169521866458bb69013325c16947c390120bd23c2c0190016033a254cadd15da12a45774295852a250c4a58954858f0b1c5674739860a1e02363ca8306122a1229cc5390d8d1cde53e81f514e91b4e07486d314ad17f62fe8a568da70c5c1868b588da303c40748afa8d9b0f4c3a443e587ca0f4c4ed46a987ca2852351c6a30d511b1e4ae89688d87276c0a686c68d6f076c3ca46af883a1b42354c9d9142e10ac4f846a393a2279c4f8468b936e152c4e14685806622c400c80ce8d070ed4169467792b62592339c3ab0d0219cc34186771aba104c357468392f2104c351452782320d0c29383471a791a06208841f0da61b0c6ae86cc8ce71ce43544607901a181c339841f0d0635743454677930624b46ae897e8ce723ac46e88cd1aba239231ccd35070a046409d8c448c6b18d420f84110c7118d631a84130f0919be337841f082219ca337c8a7082619ba326c68511be104c33f46239152107c33b45bf8d02104c477455f8aea16242df8cb0887319344d184130d6d0cb62118431086a304c2f58d4e864b1cdc20f862282c7058c2af8324820310e4535832d02020072238c16d08e11f0616184e48ed714a46074769824601b41c384628db31da420a876a87ff0ffc20a841d0db11d7e20e8bfe85bf0b6c16f4685883e104434246b98d72236c20b88f08d73105420d88e08d6331b409180528bdb143435883d10bd91a5635886b905f61a523aec75d082a1d7a3cdc7c1082a1f0a234c5eb09dd0e6e234839a845f08bc1f4879a8d8b1b1420989ca8f2f0b8c5dd422f851a09ec117828f0e09187630e85d7883a1c82194c659083e20d2117c27b0f2e0ca4117828d0cb2104c46c85d710751e5e13d8329051a20f420c8658807b1e5c01e89bc90ab1dd447c88f5159622523acc37f14a11a7614387588bb7078c4a0413781c2347409b845e8b2f21542cb422f845e0ca61528ce4845f08bc28785a90af2143411988b704f6176c1468841108620e42348087083e10641cd88cf106a104c41e84bd098a20ec1c288491a2a0ca44d884ef026a17aa21bc509086d014e1c2835a80a3014c028455b898a156a1e6c69d079908be1178ce487c319640a6883c87ab0f841ea88ae86df153419e808d01a60dba117c2a3045d0bde01982f68cfb023433e422f891e08ba42cc28d10692036348841f11d51fb6437828d19dd08be2498507045d1b6e36d886a845f08bc467479f90fe1054435409b8102026a3b1c9651abe2562117c507045d1aee28683c5074a0f7a1ffc9ad08321aea117c50509fe0a74286823307d206bc2be822f13e61e7c28785a10ace168c2aa8275189e03ec4808ce907fe242a2bec27b18bd15065098415138508be28785a30b12339c2608c910eda1d8c2be822f1abe08b40ed85408f3f09d444f46df8092294a330c79f081a104c36f465f8cbe107420786608cbf2184209865e8fd7219420a88788f270a342a84771855e339a364c6c9082a21d2371c98b083e1b8a3b2c80d082a1fda36dc9bf138e1e4c4be88b28daf343c1d246bd80320cf2353c6a7083e1fb234dc69b082a107436b469b9356106435c45c58fd6171434d46ab8d7a1aec20d86aa8d7b107420f89728ccb216420f86648c93192435e8419135d192620a841d0db514ce32485328a6b1d943b841138a6a044c51d8b6290fb244420a88f290bb234442e4427939e109c4eb486391c609d432e485d92de1ada3f5c5c50d711fa63f487f308361faa42bc86f0836217447582ad1159214e42988570836218a434c87d082a21a2429c417082a214a47ec91b082a23f2495c28110711b0649586c108361aba495c41d083e25da471cd0d083a25aa46cc659083a20da469c9f504ea0ece1d988630832197a30fc419082e187a468c41d174922de13d828d0cb1201620f8d388cbb1974429841f0cbd197620e841b0cb91886310841d10091cee471841f0d1118a639d841f0c51224644888b70e81175e21785d6919f09ec14688449177232c22f4437886e175a452c28d1735215620f841310a91b2e14086588d4f1b2c20886a69123107420a862290a3107420a86de876710741d94823820a102237fc4150dfd0e3603d838c8f3714341194735853a0aea35ac9510d6a103c3cd464596ca355432241898e6a1fba0bfc18902fe007239acd45084634a2310c735083e1882402c41b0c3d1f961a3845e8f4f0a1c3d347e3811a0ddc4b647e18a1a1f7e3e487bb883e121239cc413083e25fa313c627083e1ce23d3c28d0f951dce57a8b71022a2e3a0d3cc99034e12d2316c0b70c5911360a5844c8eb70a3c30e47298eb61dca38ac2870fa91b561ea83e1132d)) (q (ReplayFast.packedGroup 6 0x9ec14e82a3054a055c68783f315fa294c012804900f6228a021c3e104f600b414e82a3054a31bc06582410086083410fcc4703ba01241fd835700f201f433182e101a60dd2106cd0f02ae144452940439a1e055c15d83150086165c62381dd0092074c1fd835700f2198c1d0833101a6087c10685c3052a096442645c387a61b122cbc1570b2d010e68783890c821db429a83d305f6165c02183fb05aa2a9c525459794a607541d08cff00a10f8627d83e087f7311c0ee835a87c3165c152820f005a165c14e82a304f6170c23c82eb054a1afc1f0431598160c521f0c2bb02ae0fec3fc8afd019e228c57180b319fe0f822e1c27b093d165e13d802d18de13ec24f4315896a089c0df427b892a1414120c29d05760a940ab83f90692343c1208b8301ce2d2a120c1570576084437d827b14a6074c20c86cf1079083e11788c6824f18bc0ea40518c5e0904058835a805b094c152802d0d4100fe44f83050606023c03e801b0b8500b62cb802d092a0c5426a829d05760a940ab8d0f0c0200fc29c88ea807f180415282a3019601c42cb8d0f02ae03140168495062a135424d838b053a0aec0d78631121602d421f83a3024e087c16a8cd9046214fc01f81eb00a222cc0e9820e8c6314440164601853a0a9417e431584a60a9430086a0861f34bc18a8be5061e2f8a18ac30b062a2faa300c29d054a0a8c016849b092a165c17e82bb0c02032c1c58631003608c4181889f039a01240b5807b00f201f426d86631796034c202833a8c63032c65184bb1146196c03d808f116201240f9889e8b2f13ec016418d831a345c33e8cd0805b00b4129437d99fe075217ec2110f1a18c420c88b8805b0a94479802d05fa123c28542fd854a1a84151829d05760a94065815707f20d246878071121602d44668049015207342cb820c805b0a741518505005a127c23c803305e2201c167875e858b0a6c32b82fd161100b6282802d07160a7415d82a3054a032c062815700e2127c23c8ca305ca0e8432d865d058a01240e981cd00f2034c2cc820d11c20df460486a88cbb127c23c807102ae0aec162804903a6073403c80d3041a0fa411942c5857605a40f98b050b6603aa0b4c08f00fa06fc120816903a900b615182a5053a141429a86fb0712084424f8479005a197417283a1018a19d41f4850f0b420b1460883c3084610644678cf7104d0b160ab8bd90b661dcc20282c48d6f2c9c12d8b7287af28141eb465f969e03a454a461583ba22ea309c28d04f620d20facbc1174607d4573454b99e2075226cc4db043a170c11381d488130774231433989b2184a081c10306721022212c6a3084a152c299461380ba0aec30885c70bee185430986fb191911f65f88bf706222a52237c46508fa321c23743db87e60f6c5fd454182f610544388985115e15022edc9c10d6e22d20bcc179127905ee32f89b919e905e62ed877c800305e4000817a90df061c23c473795661cda413c8c112360ab4441475f9612023c45144db80f601f426d421d843a090236dc76d156e1bea345c1d1113d190643986410566209c44b465f938e33ac4e1461784ea197a212c4250c2d14be5498bef06222fd216cc92f05b226d201ec68b159e15cc2ba852f0ada164436d885513c200f2345c68b137d1afe108841d05611abe35789a708261afa2dfc75f0b7d0ac64378cef055e0ac4412493789aa14e43b38bab178a07d457541b9897206e425949319322018c37542d985b20b744c4492f85b60b744ba4333998e2344580833319a1249e45b841d19e623ea0a6c14d029624621f0c8610d9e0f845c1488d911a09cc49347ed84221bec20e87ec925b2ab445b44c7898e142a162c28d04f60b12106c6cf174e2ba45db8bd116de08322f7c2bb160617ba475cb8701ce2d3a472c27311d1215e47288e08b2f19bc32682ad0b2d1976471885705621972044c0890d5b23ac3564911845e0aec37d80eb81d62d2c0748a9091671b44075c0eb01f22952368cbf315220c445f646098576182437d8683940a27b43688a548c132adc35345f98bf2117c50886828bf32abc45945f384e6165a2f8c44908bd17be304808300fe055c22288df14be17bc2f985f10bf1242e61d854c92032a4407a8b8291e708bc3f848eb88262602472c8b711ca0c245b68ae691cb2dfc0738b4691c32d240738b80835b01ec0d64317862e2a4246fc8df01ea039c52a48df964e03a45324693893a0fea32bc3010cae0a6c047869291bb14fc46dccdf0965234600c884a919b0fe452948b7916e19a4139868e861b2a441868bec8b87090455f44e197920752162ca871091083e27080e714e22d045a78b49058a170c10744e196ee2e1c2708b8089770c1458e84ba917f134429248b393f20b4a458c3390a9922be2618a06914707940df484b86722c023d0c9c9083a1baa39bc32f0971109e0e38d5f07fd109621389fb084a278a30bc42714190dc630b8a1906e210944f445db9096176c49d8ca1114500fe5018871117e1e8401f8a0e87cb1b4c1f24113946606ec089431b86362bca08ac369071d025639b8a3e80ab298c5488aa5148a2a0453b8a6d012a045402a431797e60c5c5f3489f915e227c186831717d522be5f28a8b06222f8a33ac29b0cae12ca0f9ccbb1611007e33a81f3062e0c445eb8bc7003e2eb20f9c6751156) (q (ReplayFast.packedGroup 6 0x416129802d0096008414e82a3054a01c40cc810483fb3104012845f00921534465419983ba31042888462820b13ec35f82bb007e04140cc84b717922f2c10b81d483330dac5844105857613ec35f803f014a0d94058c4b5020a2f241c780b103a9041625a8bc903f9029605284d880e30fbc1d1404b804200b414e82bb009601c411786fb04a6135451482a3054a00cc0828199188e06740ee835713f9067662080330c8e0b3c231845f05e20c9c21783f6833313545148a950332067460d8bf106262fec22c80f5170d067623e82cd0602229c17841998536191c23e4105874206845fd80f9152901c61298021005a0a8c14e8071096612e458484db043a2f241b5837703aa310422f4071806601c4010802d05460a9414e82cf05e20d3c0828c4108c6117c1db83f6820b2bf412040a5814a226c0cc816a810b1cdc4354071804200b4151829d093e328c17382e504a6068432d81690a1624d40f9404b804211e424f4021892a08cc010822f092a0a9414e8071030e061408280850096096c17a404b854a0a8c24a802100e204140428185118a01c40168495053a008411786fb0576081c62b829d057600b40108495045e1bec0388207020a061c12882a506160c640ce82ff070e012a18ccb8918ba0f5a185cc2d13f20e1c282804a840f1a2c6988c2d05fe0d6c217820708bd041603881d1053a0a940168495004201c412883a5074e08bc37d82bb020a01bc22c8051058b2f644964105853a1254010807104a20e9411786fb0576041418583d6820b0a74152802d092a008415182c500e209440be8187030a04141d38b9d06322cc41ab8aff040e22ea18cc251074a0f141d382d5030e05b4152829d08a2037c4a68cc70c1104161d383a5173a08bc37d82bb0c8e0b3c29f82ff031a0b641858603020a20b422f85530d050c2e5ec81ff08090b66167864714b61f941a142c5845e0204041833884b70d7c3574071854a12540108071045e249a108c35b08be1e144454085845e0f3a038c021005a125403880850342094a106c8bb009106861d08c410811021604282528113037c1eb4085853a141468783a1122101c6010802d092a0a9414e83eb010a094c065854d00e20124620861480e30fac14e822f0df60a8c15d82a50196343c2a68051045e0d540388088810b00b41f58495053a008411786fb05460aec15282ff010a0e9c1f5836d188e0bfc11786fb057631040ee845f1866215a042c3eb113e0d940288bd90dae037c0ff801906e90146075845911bd008614e8495091e0084028850505460a940ce808506621abc30b85be81f70c641858a8c80970fdc1ef80fb00960c320cec6bf05de08cc15d803d01f50146129848f00420a7415182a5033a1cdc43583fb042206845e48051041908461fd81fd86fa07f20cec48f00420a9424a8863079d03ee1fb83df17cd00f616c885d05b6184a010c02d053a0a8c1528021173a0e9c01e817d010a1774598832b06620d3c0cb8c9501f5065e045859d0be103ee24384b4810b133c64a84b8807b094c010c29d005a125411982bb05460a9412885050196343c01e8d3b033a065c1188021010a199407d8211174503ee16d8329051a216a010c2a5054600b412884950a0a0a74065803d1a7606740cb8d0f08f60aec12581af01f60844010419783fa0e8424384b3146e0cac1a7817788b621dc231402182be01c41188ae7168a2ed4010825b032e14ec45b84f507b6018c0bb421184a2032c14e82a3007a067469d84950a0a343c11982bb054a084437d864107a2104c20f82c503fa0e844308487146e20a207dc25101960a74151803d033a34ec24a8233054a0b540fe8425088e0fa428786a70cca188c37180fb0b41111e44282731239109616d82d507460f141ed88e50a1e168413a864d101a03ec44943db90b2216a162c6130df507f602883fb03a900f624384b517920794678807b17a500b614e82bb05460a94016816d04a2061c0c281fd058a0f6c24a84d5084a1afc0e3803d03da15041af82f517d100f635f840705ba00f2212c51107490f6e162822f054a231c01682c5053a094415283a506220fe411786fb05762ad40ab83d710fe015c45b814d0d6d0c461178576858b07f40168185030e05f415182a5053a0b1418883db07c31cdc17a43db880e1afc13d82bb0d160c7e44e8cab03d90c4614e82a3005a05f40fe82c504f61d3c0c2818704a205b415d82a5198e0e9c22883a505aa0c4424f84fb062a10fc0c3815702da073c3308551084a2dea18ac33118d6208c223869886230f1410883890eda14d436d8c8909f615ec32081570ac20bec18f8af717b2038451c807900d90b160be829d05460a9424a850503720cc40f6843f05fe0a740c3823304a205b415d82a5074e0b541a783a5078a1b6c16283710cc22adc29942c583a214ba0fec2a50d4200b40c381fd04a20b141d28511093d0b1611782a5092a1fc20fec2a3005a061c152818502fa094414e81fd04b20e9c350427b858a12ea12ccb310a7e1d7a0fec187030a05f4128829d054a1a841d38b310a7e12e426781fc805b00b4129424189b2228c25a8cff09c1083624484b480872c5458b8311149900b613d820d09aa08bc02183e1005a0a7415d82a3054a090424d8a290df60f6a120c78507e6343c0ab886b07f6294a106c04307c2) (ReplayFast.packedGroup 6 0x1074373408f897a28da044c3a102f5021616c8aff06ae028445d407181821baa037c18d16a5012e18d8a4480870e141ad890515fd00f62cd8468805f0a6c32b801b11b500a60788a4d01ea2c32010c021093a010c0108499011200f415182a500960e140178c47005217d2017c02100e21264044804b070a0a8c021803d00de00bc1ab82cf05ea0614129406f98da34f41fb83b912e1012e14e804b008600840388499046603ec15d82a502ae1a4c058404380421274038804b00862e74285404380e2041414e804b004201c424c8233007a0b5404282a502ae0aec1d283f9007e023c1de806f008603c607880ef14c9022601e82d500e2012c010829d05760a9424e849904662cc4177808501f22e740448029046a315456482f308be0ccc4654089973a022207cc071007a008424c829d0546012c24e82d5046602141528bb90576055c047c2c5007d00f60108499093a0a74025808f054a008403880f9007a04160e88252807b08cc07d82bb007a0e1408c829b113d00f611980fb0576066401e823281f70ac43b682dd010903e615d81570d261fb4058c7f9163203bc5c1408f874e01c6010849d054a01c4010849902f6023c0d08021009601c424c808f053a02c207bcc2901d502c61d082d50a1608cc04282bb086e1664075408f80e20a940bd80710066012c01082a5053a0e840478235009201e403e823b01a6166422184ef1752131c1e1859f088a12c4483890a811f0a9414e82a3009601c41288021011e08c405884e909da0d3c0ea854d181612d418840b185aa08cc04283a101620aec07540b185760b5404281570b32023422186d101ee20c2047c5ef018a00cc32d853f05c2236c47940858a6a1bec3b68a4b07d2355a038c021093a021415280710f0a012c14e82bb054608cc0478c47004a31040ee815d0bbe117c1b986bf10ad023e14e8233010a0a94038878500960aec35f808f07ee0c0c07d408f8466023c028889f077603aa047c0b3185216cc1df845c810b0a94038802100960a74151878505761a4c24e87ed0466083c32b80fb03ba0c3a038c04b010a0fac038850a810b032c0258021010a023c0ee81d3183a0122047c29d00421274042822f05460a9415d86fb01ca08cc0ab80cb0096029405884ef113a23cc1ac8d25011e237a058c4ed0c5e0d6c47940858042127415282a3010a02c41fd87f08163008424e829d010a1bec07282510466012c15d82a3016103961e283a2810b008424e829d04660a8c15283e9010a0fec0ee81d309de12f417e8c3f0af9021614e8021093a094411983e900960aec15180850163029425a84b317920a6c0ea84ed113d0296274889f062e0eec64b4085854a0a740258021093a094424c823307d2143c2d4857902ae0a8c29a876d08ca021425a84b317920a6c0ea84ed0f020f94047c3bf07f1021625e84eb0e9a11fa025c493004100fe01f80ef01ce2be201fcb0d01ca2c9a016c13b02aa118a010c29d057600b4010803f0712023c025849b010a135429c80a5163613ec08240a589f6135429c82a3054a0a741288033014a02c4177886b0ed22acc49b40b1834206fa052c3ef0d09021624d82a3053a021405883a5014902c6042849b05460a741f780a584a6061403b408584a20212047c29d007e0e2401082bb05460a94025849b014a09440be8185074e03e404784d517b614e40bc8be916360e745fd408f874e228c03d808f00da02c41ad85e4820b06fc072836d169d03e60e8838905760f5c5ec81ff080a1722052c03f0546012c14e8389004200b415d82a5014a135429c8bab020a2fec3b380f9152a311c0e98aeb03ee2f52082c4d50a7213ec1f781bf06da084408241bf952a197c0788d0f1635029601f82a3053a008401682a5037e0e8c1298211014902c61c78cab0b91029612081691612029425a80b1179207842318c2303a908461fd85e4837f00b402583ef007e0a9414e82530b922cb42f2404b846600fe010829d05460a9401f8251030e0614025849f037e0bbc17a8019059e13ec35f82bb01be0f5c623823506ad06fe14e82a5004200fc0c3804b005a127c27d86bf057606fc0e880fb040f0af418241bf853a0a94010803f030e012c016849f09f61afc15d81fd0d16315c0df41fd876a2abc3f28304837f0a74010803f030e06fc24f802d054a0a8c02584fb0d7e061415d868b113a11540288bd901be038420280190ca234aa07dc20701f60c320dfc29d057600fc151817d004209ec0c38185009601dc15286bf0d16315c14e82bb007e0a8c0be802104f6061c0c2804b00ee0a94016849f09f61afc345805101c2022c4514199951603c4589407787c20bba025c03f030e0944010802d1902127a01fc253005a012c010803f09360a9403b817b8f0a21aa03bc29d09f6336415d83ef03421b5c03b80ea810b126c151829d02f60214177417b89360a8c152829d07de06840bd859d037e308c270417b88c611741b48b09069e30ea03bc53500ee190201fc03f04a504165a780e5163500fe082802d009613ec14e82a3054a01c401f8c4703ba310410881fc807f0a7415282a30042012c24d802d09f601c435f8105057600fc557819908b204740ac8405040e05ec21c420797c62a2c1898be682f7135407d82dd02f62fea0ccc29d057600b402584fb054a01c435f8d0f11bd))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc64f8253074e05b41c882d5010a12f43f184dd0b3a34f41968763156e288450e839b13bd01960fb80390562024c15280370a1a055c1fc850300ca0014008807500fe012406e8a5280cb0a941d280cb043e01940cd817d038f192c0f4406580ca196a049c1f7007200dc158850d038e0f1c1c285030125071e0fb8039006e0ac428683f7038e0e142818177054a00b20e3c2a5006e143c2d185750a1a0fdc0fb8039084e0ffc0f681c7080e05b4658835f0482094c16a830303260fec3c0829589da0752120c50f0b5215e42d1857507fe071c34d8cb314e61a5417d84191329010e051804302ef08ec07840a380da028c0784039856214240bb8039078a0a941d2890b053505de01b82bd054a143c2d485790b4615d40bb828d0e7505de0bb828d0c0d05de2fd8177051a239a0bbc41f18021b92087c28d0f1900e61588509054a00e2049c50d078a1e243bf83cd07aa251c08786d508b60abc26281db0846147201cc037007205b428683df0d56357c42e40398562142401b82bd04a60a94286809307be00e4190854c8127024c4c985e507ba104c2f640938d5619cc1d6850e80731aac2e285a50d8100de14e82b10a12024c01c818502fa00dc11a80c502ed08d665182fe82ef1aec28782bd007205b40be803703ee024c1d382d50a1a0e941fc8385072213340f28907097a168c2d0857518220a3423a891f1212122c47f4037857a024c01c81f7056200bc28681f7030a01dc1fb812702fa0a9401b4127870a30c431c403783a2073c0e4850d07ee0f7c12a84df02ae049c26684e903ca1e041ad8c31052a01b421f803719c61b3a093c31f072103b605c8b3d04cd024e14e8092816b06d45294093807205f404980b503ed024e1588509053a00e412881f7007205dc0b682b10a1a0a940e7802f07be024c0fb8ca30a1a05f415283f7024e074411a850d03ee05f415283f707be049c14c80ed096908d627482f081db353464a8c350b3a099c367862d0d1203b416f867e816b09441d38b31016905de0e4803882bf2cc446e4127983202d62ee88da8127143c2d185750872322411a4039856214240bb82b1054a0a7412982bd03ee049c06580c5194600bc18782ff016a057c0cd816b0072024c27584e9013307546238356807309540d780ab047618bc27681d306b60e840168157087e113c52982630072346c07a851480732e2c5b58b7514da2e345c18b8f06c6026401c412782ee0ac4152829d04a607dc57e815d048212d4274817b07f6049c1ad424195fa057425a826509d219ec0bd86b106b6055c6238a5282ef0ac428482b1053a094c15e81f702ee328c120830f0602077400d82fc83bb07742a5830c86032f24180430f84a60314152829d11a2196c0cd816b05ef07840a242418562094c0bb80c501960af4152829d03ee2e5c120801b033605140a382f719990c1e157864c85ef12f41e282f709d60c1c0ea414789660cec046863b0b0505160a3858304ce051454f424184a605dc06280cb19460a9414e801d11620902183cc2504190bde28785a11822202c2b7864d055e14620bbc2b1054a0a7412981f715fa1e140ae82f702ee00941868301060d0c3660a81d4860f1434185830707ee0bc63c085e482ef0ac4129829d054a2bf40ae8785057a07dc06782f102ee2b3427484b682ef02cc3c28afd02ee099c1b3813111b505de286830b09960fdc0bb86a08617072c277430189d212d2178c2b104a60a94067829d1246108c57e815d057a143425a84bd07be0bc200ac01505ea24a217fc73700390bf65668c7485e3304c360415d979230d4678815d04cd051e688814708090b3e25a805d0a36007215ec50305630a7411781f700421324158839102fa0bbc15e82f10a020b1446d82cf066a2efc64a8c3501160e8c2d58558857b07dc11782b105de0084264839102fa143415e82f18a020b3215ec2ef02fa008428082c5057a00645df80df192a074403d808b054a055452942ef84a200842f485e10a0213241c88ac3054a090c14c8d1d017210042d6838d17950ac60fb8021045e132414e8253054a0bbc25a8bc90966024411b80ab047618bc276835b074200b43c9423797921324055823719e2006c15840ab89de07740ea409189922b0c25984b5053a22c412183370cb610f40f085eb012202ac27742ef8a021e1457e822f0a1a0b4c16283f702f61ac40f642c589920b142778cf1177d0b4e6878ac309921784121815707ea10f421d85eb029613ba166c38507022efc64a8c35011611042ac42bd89920e4415e82cd058a236c5df8335192a022c2d58c350a490b361c283f0858b2b3446d42bd8bc20fc2158c79906761494046863a85370fa41d541f783ee141c63b4299909611420aec15d03a909ee28785a11822198414c880b146a1dc4351425b919600b2120c28d0c9908d63c5840f13fd0406205810084670a342df421d95a2294210bc46508fd08461bb8b08841f192434d867113ea266c42889b283ff215447b41fd874207f416941f78042143460f41d7852e094c08e8d14837f041460641999602005c0dc4179819215320a7c0d3023a34ac4d8414d9132105444a414b83ba294a08cc14f02961b72082c1d7120d03ee0a68b69016103e650f8989143628943a189f681e32ea409640c18536100c1e08c7e8163053434740a19376) (ReplayFast.packedGroup 6 0x94c0be8391012a132403c82d915fd02be00086ae814b00042bb402b988e18bc01581d5035a01b204accc701c204343014093893e1404005818718de024c00088c68127002c0c38c6f07ee00040eb86ae812310cc14b80af026a1012005c2a50015007651484d5155203a407a8b61170a2e42005c29d0016008427e801c8113008458188d1018a1144187401d803a002c028c5090041012617d846e803b00041e7801d0016008400080c100a20314065854d0112242c094809103920e840a2807b0116167402480d3036a101422a83e51266107c34f4091803a153400580c5019602440108089064200040498193033e0994130849f02ee02d40248cad012a029420f80f911bd0296373855b0dd102564c8841f0dd5024e0a2849f00f6012432540919606008414c830e8113007400580210546061c0b4836f05ca11e2028c01d0016094c04983a7030e01ba00ec00b00421424005802109fa00041e7801d04a203f200fc25b08b50076000801d0016007c24c8051014a02241b8843f07f2039460140898002002c01082a3003a024407e80cb003e12640528051041605dc02480890336067c1d180b513f213a422c8094811303f4065800b003a05dc0248295011200b2052c0a507560b6c35640f9908e23a204acb7d0c6a19bc32680f903ea097c524809481f304541578931095102d60bb80f90615022607e80cb001600740bb80490546071c32d81fd0bf20d1c19f405180021fc400580210002007415180fd003e1264118808903d605dc0d0802d052a09941308051022a18d433780b50756076c1e98b3f01d22a0208aca2f124a0abc464401f801603f424f800108f20e8400f40fd8016008427e8001079e002c00e8253008200040c383a7074a0b541e286a7075605b40e985730a6e02d40e78065063a1a044c640f98fc61372052c14f01f101060208252803f04543f8401d80160084000801d09fa0f3a00ec00b012609440058021054605a407e849d0126032c0628ca30416051c00e88dd11b60e8c19a83c507f204fc5e4830104ca098425a83ab05462f240e681cb00020a8c24e802f0496029400f82c311561b4c363401f803e1de20a7c77b144904fe0ee819703ca04fc1864147893a006c0cd823102d607840a383a309d213ac1fc81d5027f310410640fd801600841518169004213f424f40b18336067c451409380420a8c0b4825302fa06141d3815f04b1002e280800a806f230c1568884801713dc00087f1012600dc005818d136210cc202814f01a604fc2748524812713dc00087f1006e002c0c68253052e061c03383f6812318442de85f70b8e183407e860e806f140c2f9864c801713dc0498251006e002c0488093093e06741fa83c715862bf4151820b0002090c169843b087a05742f58ad90f0e106c3ca409389ee002c12982a30126140c1774093806e127c048c18710de00e64fe8252806f002c4688b03006e00e406284510a0613dc60f8bbf1816024201cc0370016234412983a7030a0bca01bc00b0546000424d818709321b34437816904a60e8468781d702ae22341a4838b103630246028b8d0d8602c417d844c801700e427b800b04a2002c151803709922efc11b84b2806f127c00580010936126401b886f0742024c0aa87f08017140c005803989ee00042ae400b84a6061c15180390015074e2398c9308ca289a0cec5e1031a0fdc14b418d88660d1c68a84030d7a047a098c2730cd1019e1d3843300cd002e00583a709720bcc19a8cba8073002c1d38b31046200e205ac97b0822274a033c18d0805019651389e5063a292a025c3f70b8100de172886e8017002c0498037096612d40198524806f002c00484d309a2079419d84b8806730d411082b9003604c2000c2a3006e123c01b818708f200dc24c850d03a600dc0c3806504a607a46378033054a0a7405a8afd03d6177c171834508d606bc125850912be0fdc1ef850f0b423044119854d080a083c3238351033a10d42318c5b15b218cc42788750096019c296800083db055c52941e9806e061c23c8037030e094c15289fd006e061c0328253016a0a740e982a505ca0e841b784990a120454227827b0f1904560aa88cb022a00b20e9c50300c902d601b818700ca094c152829d0a1a21bc24c816918de140c284803307ee2bf4451807b0116167402480b482d3061c129886f0a0600cc24c8ca3054a27f418782e50cb607cc03e804902d1019614e82a5006e08bc4378065030e31bc010850d04a62bf45968ae3037214041a783f703a612d467881e503aa01ec56441d38a3e116c0f64065853a0192042c2e50cb5019601082a50a0200dc0c3822f093221bc651802100ca0b94129865b018a0e8404285c101260556518808d015d024e28f87990965021606f83a105da055c04280790dbd0216117850d089e037c1d082e50216021404985211a6e0ae2049c157045e024c25c8c0b10c2294c0e986cf1581024e19d8b25117d021611784050a3e148c25a8c0b10c20a345604065806e061c117886f0042201c6178253006621e401cc53f03ca134c259403783ee124c14e80370a120ac201bc1f7007200dc15882a500ca0f1422783850a0631b409d817702a901960fb80390562024c152803700ca0e142818177005a021406580890146014a042c2b1054a07dc1c280370a06)) (q (ReplayFast.packedGroup 6 0x163420183c50846023c609405b8a1a016c1178513006614346838415068231e404883cb0d7e033e0478c3e819b331c1d38aab021103161c28d2281830e1419883570402241a05cc2e9186102d61b08162815f0cc40cc40a786620582052c2d508e1028e11881908127024c3f0800101430a34147871e81330fa43ce40938126000420f8095851a1d6a049c50d0f75023646a87c7187a1ca2005c63f00161a42019c033011a1434000880516990246048826f125502463e682750f5902361378281065101be232824480bb030c2f3405980b201bc02e4089850e1eda042ccfb0fed01de20d87c880e710c419b840280e3107c3e44065851a1c52031c2fb15e101761d38059819a0dba025c331146e077c5848377011a01ca01cc331146e2c2426d836b15fd005615182a50029008602c805d15b20c8a00ac01b0a0e0a7423c80150a12006a00ac02100e21434032801507ee00e428680430002018c025407186ba0192031c38518da00b42ce8c3701e1008600a801b004200042868cbd00ca005400d8253094a2bf428481a700c60fdc0d84065802a0004146861c8043143428483de802b11e414e80150a0e006a00ac01b05ca019c637850d00020054129836f0a121294010828b0c990086000850d004219dc1d540218002143c2d08c110c4e18a43f784c50a320084211840300e1005600d800118de019c2868043194614242528253018a0e840428065097a13a414780010a1a005433b828d0e3900560008c130846116c00a4065896a019464c82f680e30c1c3374065896601942778be11975019e286804300020a34147873080cb13a460b84b280c733c460a405b80022ae420e8ca5051609e441b40538dea105437940518c420a2c471404b851627d2021c50300150106315873d00c61bda005c29d001500de3888033851a2ef2015c353159d002e152800a80370a3c00088a48017140427f800a802b187c192400b8546002c00a88c700160054469400b8016005400d80010e2205e41178331021d006e00a80010f261c4200ac0150002128a00ac00b0002006c1288c6f15fa0054637800108f206e41a784a507ee118c09d802d0992316c096401b8036002c00e85e100562efc0198559164a094423c403182b211dc1ad402f882e263a015c4c909650086572833c803f1d1420e862a801700040058253003e008401580151562055c26485e90486353421e810b044600c41fa83c7148e2ae2015c253004200040c0818b002a2f342648243059e347453780b8804300042198021156200ac69e811f1a2900ae2f080670339008604884330806008463983f6804317840c6819d19a20e0c4d8401f84a60004005801f00420054558802b06622c02015c9610d41008600080210ba20052010c0010042218c388402199720e9a00fc2530002002c00f89610d4200541988c82803f000400a8253001610cc63588a90095002e000801500160004129869715b6006406f801d177e32541fb80270b3a294a00ec0010949002e005801b80020056117871080170004129800b094a0b141668bbf172e3252005c0010015003645482528017059c0c08bbf0941000600585070001002e00084ff0041000600084fd000213dc0104001853a0a9400680210a12005400e801b000200ac46382a3003e002a015c4990035005600a801d0016006c00682a30002094c24c81850086231a00ac01d002a002c000802a803f0fdc0bd86b0802b0074005801b001a0a8c0008253093205f40c28077002a0bfc1fb8127062a055c1fb83df087e0dc458f80ef171d007600e800d00a1007600f8251001a008400f801d0036072400583a705aa00dc0c282a300020e941e283f9070a05dc05181cf07222bfc25e87e306421374114859d04ce31740178ca900ca258a017c91d022e1b8200fc01d001a0084151801b0016094c06280cb003e00bc020819f04ca014c1af8b030cb5014e029830b070a055c4664053975213742748aff011a0652020c1d5052a08ec3178aff0a7e0d6a017c19b038d007e065821f03420fea00ec00d00420a8c00d800b0002007406280cb011208d40be819b02d600bc055862f09da0d6c1d0801f02ae0d2421f837101f62e3a017c4e9096213ac04c401d8016006c151825302fa007419888da803b0034010825302fa06141d2800b074e0b540b682a3003600bc01b8001046a0fe41c281d1072212f426581c901da03641b38449003a11d42b98c11121a01c428c82af0cf2104c45e401d944a053c4ab85fd0a5d006e0068051001a014c020800100360a8c02d8a2909aa2bf41ef83f703d61e845e785db0126009400e4093819e248c2a684230642028420e84910dd1016e05780538016127c01bc18718dd006e00580010082006c015cb2d0d5d006e00582a3018a032c11a817d18de127a006c2a30a061404000800d003603041a483f902ae0b2408c813117161064139860480370294006c0930016003400d83f70121006e1fb80d2801b024c0058385026e327c24c800103c6006c2f48433012226c42028403078a16741a38135069a003408e805b064217ac15c84bd06b6094c05382d502da0f5c01582c700c900ae01b891c8037002c04a82510196034c1d08053016a006c01540d3870a161c01684c9047604b205ac52700a61324317812d00d9025664f8385074e) (q (ReplayFast.packedGroup 6 0x14e235816f082a014c0b8807280a7014c0b9875c8133105447c407382ea1bf2001c0010006016627e85d2805712fc01540499416105c4c6402f805e285201ec17500910016002841511f209fc3fd400389fa000a002c81104fe245a001c0590a0201640028001007a0354001885f013203d40398117098a028a039c0050002000c01e80d500b2124c0394099800a000401e80d5019e00140008003007a035402c809900e7000442f8005025601cc07a84c1000a000407a80a3819e119c10a83210956162c2b18cb30f3901ce0028001019e31e403b40598a0600140008073022e046401e80d510be016407a879d1966321c6ae40598002001401e80d5019e00140018001007a035402c809988d6000420d841d0f92121406080a480e7124c02cc03d0a0e140c00280010256217c08b80d502320e543ce83df05ba01bc04c80a70b0100f62848503007a0014000800310be141c08a8059000203d408b811900e613cc209810880e7131400080bb0846145c2db85711aba1e7202cc00108d60a842428413083e13cc3e48385017100f6281800500020464001885f0a0e045c01e80f5098a043c02c84f3085610443f787c90b6a0e142af4059800203d42628465023a11ac03980e5054e1e7402c8d5d070a02ba039c1db095a318c2c582af0fb6091c08d403d88ca000442f8005023a047c095807309e610ac2098411072e12143e48385007a1e7423182fb078a0ebc210856b048e16ec51a87da80e7000403980a3070a0cc406081210551028e232800108d61f2420f84850ca603fc2f5879d05f60b6c6008573063a14dc1e28b3309020e941d184bd0326028c055411f8002217c002811f09e610ac59482fb0f39047e000885f09861194092811f0f91049642f8c6b0f3a108c17d8b28823f33e43ce40cf881e13ca001c005019e001400085070006045a08ec7c511410466401827f1205000e28485030002217c00280f9081a13cc20b87c90d4a0b545258573000630442b6818901e9045e490827f10310456283810f88d6127a084c2a1090903e65fe8918819f000406740f59a321eda072c76104fe1de206ac54911f5033e38d827f019b204c20a87fc816b15cc2ba8c110b22019a057c55f0b0102663ed881f01322062053c5750aca11d4126839e814b0e1405340a19886268204cc06f0af215c42dc859300cd021e043875880cf130c0334087930e021a033c7c119b900861bf84290725000e6358a37120e31c433181410005004e635833101c90016235850d014a019c0098005002202840c780210426024e62c82528043019c050846b0a1a008404c82a50126327c25340998b96019a010c46b014a019c00280130142063c040807f00ea143404c8043053a094c15282bf1a06056c04989290742182c010409980ce2c0c04c40a180ce143400085d281330a1c07a40698e8e1d4a033c0690002026404a828d051e175c28480a5051a01a4000828f0132025405a80670e46319c2d4841f082615e40508725015e1cb4283871d1aba1caa05ac0690002026404a828d08320a3c3934099854a01a6284828d0a1a01a424280f9014a107c20e84130f921e9c3e785030132143442f869d0426143c2d185a90b1215e408a87cd015e02246af8cc51aba019424981f1025d02be23580af18d631c406680b9016e115422b814a811b0fa466240698a120a34034850d0f12143c2d185650aea14343c480a50a0e0232034c50d0132140c150828d014a1a7428785a3022a1f3428685a10ace304442f821300d21f3c32a8397091616c41d884bd0556035413381a3179212d44764069851a029434e850f0b4604543df850d021e1f242c4885f0732044407c844b04260ff403480890212119c0ed8cc505ae12bc05a84ac80d303fc067833118d631c4155850700d202dc13383850161043e28785a30aea14343ce8c01021d04562ba824f121e178a07cc5090a0603e428785a118220a3402f850d082e10343e487cf00be0a1c286885f04261f3412e84bd022a04bc2498a3711d904564d2810f8a0e019206cc78301b1043640a84150ffd03ee6228afe811b023407d810f0fa903ee08682dd01f611d2053c0e9014d043e59a87ca821b021461e87748213143c2d1857513de178c3db410391ee105448a40fd8fa210543e540fb88da13c41408175049a0e7c3ba40f987ce017a052c2a3147a02fc15385070149031620e87a6814b0004286879d07d211ac24f80650472119404980f9018a12f4281885f0a1e30fc60985a30b520aac21185750af234d469e847f07ee064c1338c27170a0e9c05281d481f3000428684850832017a07ac5cf081a1732077c2e10c4a0cbc40440ed93ea0a04322405f851a2e4a01ec15102a604941ab805f065600f2034c357096612e4034800281d3040c39b40e5842212ca06cc8ef081a23c2048cc6b0a3e28da02dc637092e1fca019c1d5159231441ac400b8a1a016c2be804300660d04048826f04ea106400540918a1a016c2be8043006614341a080d908321b2a019c50d00b615f40218033012209d4137822f0ba23274209800a8123143402d857d008600cc11785d10121036631e84190f61034e31e841d0f55016e00d805b193a034c13782750cd5034e02d8091993a280420986ca80b7016c048800119c9024614e828480b700cc117833100b6) (ReplayFast.packedGroup 6 0xa0413e801d00be018424d87ea80c3000c031827d00be0a0400e805902ea018424a807680c30164031800300f21e7c116804b00a61b241508067191211942a2857503f621a42c880610662282427340798006012c031807900be09f4038c2a500e1018e001806280f3000c00080710502127400e40778006219c20a887a80eb1bfc37e40538096014c15287e880a71ae4001826910a500be02c81ef00a605bc20a802e80e31ec420a87aa80d71c6420a871680cf209420a882a80cb15540df405d80ba1e6a031c837082a20f202fc70b082a1c3202ec2690299016e06c805b000609a4364405b80b60004053800304e21b2202cc04b054e016400186d880b3012c153877700960a9c15282690eb9014615985190b6a15540828292809727d400183b3009609a4322404b80060ecc0008271112100660008036801b003466c8303155e006406f88ac808b01140258003009209b4419404d8986304429b8cdd04ae085a025c7c70093000c2ff4045800600040228b070e0d0116139800300022c1c38e404380061a32020c04308a500e615282a30b4d00de0018036800f000c0a48007189a00fa003c04f009a01e400380da8067038406f80790b5d00c627b8042805f1e3c35987f4805b0d5c1aa806b05e9007e0018686803b21b420a8880802b1c0c38940138dde09cc37840118e0a035c391400d860a0c0c03e882e8007003428380010006020c040807f00ea004465a85830a06026a006c059000714242838013054a00340098251001a004c001801d09fa00541e782a30416005400080cb009a11e41d08cd9003e00b4144803307a6240a016c289006624840228902803f1ccc3ab8749008219dc031401d8026000c00684fd18de010c151800108f232f417583f7094a024c2ef80b303da0e1469a8c6d005a04ec01c8c5b18e203c2006c02f0026000c129818b09fa0a8c00683a5003a00c4009800100a2004c0008253004e03cc0098001003e094c01383df1a9a02dc132804910ca16741a380ac806334d463686190061003627e800d07ed01260248289003d0036009800d0005012639781130d1d00be009800309fa258412982a300020fd401380f308ee0fd41e384a5004e055c1328263005e00cc36782910406037431680950d3d00ce2a188d6805f0f1c1fa802f10ca2242017cbe109da1ce2001c0130002000c27e86430eaa0a2448e40138156004c05f802f093200ca017c013054e00cc0178013054e00cc24d80130092140c242848f0096031404f404b891e012c44786ae8093004c0c18c6e8067000c27e8a9a805f126c3ef40138a06142403880130a1a000c3b782830026143401787c910be023428785a90a5204bc66280030ede14341098ccf017100be038801300061dbc2868283002604bc28680030ede0234109805d0f4e0fdc247802f081e03b2017c01300ee04bc001876f0a1a217c28785a1182216a429485790b4616240178071042606bc12a80650986019c67e8cf707b21394211813306f208ac1508d0100921e5c230808902fe054c19880b10065017600980030ede0234038850d0426025c173880118de123c1d3806500be030c05d805d02fe0cbc044407180261434242807100261434001876f0426021424c812e810b021400980030ede143424282130826107407687a705ce079c04480bb0171021600980030ede14341e280970f4e0f743ce4077851a1a72009c013015500e646580fa8027142406084990182123c28180c1093600e442f81190256035408b84c3081e13cc3ce83f707be0bec03b801300bf0b4455780848027301c00984d48073030424c80c1091e13f401c880310321f9c40e87610fb60f4c02f8503103d017e17d84fd098602844d082ab055e164c2c7811d0ad215c453083af0906108c2798193080a041c699858280730304247850304fe00bc27e811701821e74095885f0986046401c805f11d210441bd8ccf09e60e4c3eb859301fe108c15585711a02120c06e888880bf044427e839908960d141738c6f074e030c0bf82cb01de24946ae805f0b0210b4215858902c6329a01cc1170256217c2428413083e13cc3e48039124a357402f8581084616245858402813f0fdc05e83df01a228a426a8b2080932cbc38080490a7a027a05dc50f0b5214a410e404995961c040ec82b6805f00bc27e879c805f02ac0178499009100be001876f005d0126024812f005d021666c8354805f00bc042405f8fde33b46ae402f800613f40248415083200bc27e8003102e0a0c242402f944600bc4e2850901750126063804900bd031e024808589fa03e2024c4fd04260dfc27e840d0832105420b804907c6021406780e50f4e13f43e48c7305ce12140638801020203b614687ce81cb217c40780b9891e0192042c41709fa1f24072804909fa02ec24780ed07c610541bf84df010a143c2d185a90b1214a427184e714a212f405c82a1146e1e4433381fe81cb0124067c0030edd012628484fd0a060122060c4fd01810126060885f091e0122060c003102d012620b841506fe03041c98049017626ea060c42912f6267405dc2e70d4902e606c822d0d69000e283800308d6221a057c751082a1d12055c4fd0425029e0538741081e1d2a053c40d082a1cfa052c811082a1fea051c8f5082a244a04cc099122d01ce39084150e4d)))) (q (q (ReplayFast.packedGroup 5 0x1f4400182730f61009e0138c4d04a5003e16a800e806f130c037898709c500be38780010f7100b6001883705121c2a012c003106a09fc14487a900021c22011c00311b1007e13682730c7e10743e5401d8f5a1ef421587ae8033006400f400b853a002c020801d002a008c07b8041053a007400a800b1202008e020829d003a0054005852b000e2e0a00ec01d004a19b400480470a56008c5ba80e71671008e0db8b7901ce2d0a00ec009003a29e40e08251172900760d981bb04a229da00dc84509862102005c04105760a7400540178d1a2d5413b82890f49002e0208ce1009e0024005821b10ca2d52005c0410582135c01640098082002c67081a5044a0b040048531005d002e01b8053001604f4020801b002e0a7400a8bc30546004a00bc01b006e014c005813d003a2f0c025820909f613e40d481ab002e022c071802301d500760058041002a007400d803700a6002c09e82a1053e012c0048ad900da01ec27c81aa80971bb437782690de1007601b84f90351006e0258036801704f4020805108a61cd414e801b038a314c10c800b002e07041518205052208f46a18c37003a02a402a401b808201442298735053a016c00d81bd00ae002e22980410015015e09e804100a2114c39a829d02ca015c11380591521002e1528ba700161bea00dc04108a61cd414e8bd100361bea02dc13d008201442298735053a070c5e88a9900b31bec25a822e80a3014c02881c30382012c5d0405389f2326a028c05109f206a40d5800900f614c2028ca89037a29dc025c4f90b29010627b8040805f050c016c13914a500ae1d180d0803b0a9414e810a800b012c152802b000a007412a822f005a03f438d826b093a01ca016c02b003a09c4134802d093a0074134827100e900ae0258059000a0a8400e8051005609c4134802d0f3602943db822d1546155c2a3857f03f22b2c3b2848d092a00ba015c0510096016400282a1003a0954117814d013203f4081871b04d6076c039849b092a21f4051817500550146152804a805b007412a8005045e033400080ae800b012c01682a5003a001407e826f04d61c6c24d8072800b0014025805300b601641508a37097a0a9400e826913421e6c0328590800b012c029805100b617a41528004805b012c029805100b617a4152801d005a02941348098805b012c029805903de016c15082a5066203a400e805d04d21e6c0df802d0aae0de43b5405d80960a9400e826d01f9014602582a100b6007402f800100ba007402888fd04d2043202fc05f003a0534138806a80bf007402888fd04e201a2028c01d00a6023c028401d8096000c038800300c6) (q (ReplayFast.packedGroup 4 0x11400787d30f9a0f4c17d80d7001a1f2c00f803b04920a843df400d87de1b5c0068b5a801f00141368019092a09cc3ea4005800a006400e827f0006010c24a8840800b007413f8019000a006c088802309f6000c1f784f71092010c41c849d09360e8c0228845001e20fa00dc01b003a09fc00182a10cb1006e00c801d00b6005c00d827f000613dc424401b893a011424d827f0006008400d88448043000c41f401b898613ec0018051008e145c09988210baa176441c82b500de00f401b809d05f1001600e827f000620f400c8017093a011424d802508f6007413f8003108a20fc424801b06fe008453d88390a9e0012012c01700321274022801d04fe000c0258845082e103427d8025107620e404880871085007602d802b00061be400c87a5093a125424d8049005e1ed43d984f708ca000c3de80b500a2011c67b846d055e108c16a82dd0f461eac66483ed003900ae02d80030df200643d2849d092a126c01787b50f661194069805909ee1ef405a846d05aa00aa02cc63d07de016202dc1af002f000c00b40598832010201ac2a30069015e1398419054a186a02ac001004d014e1528156805700ac1d44051808e3372027c003160d012e001864e806b00d43e1404788ca130c2da85b70b7215d42b885291496290c18484e28083) (ReplayFast.packedGroup 3 0x79456a8012803f0a7400ec00300620004006401b89f6006200bc00100710056004870d04e61c9a007c01511bd003600a800984ee0022005c0310e6900260278005003200240d780268013003400483ef00060a9414488d88013000c27d800f035e00241d283d30015002600684f909f6003c0d78003005a0f24004800b10ca094c01a82a3040e1e04276823e801f000c1448838801b000c0068005051210641528658801b000c144883c800b005c00c849d008a0034002826d04e61f6400b801909361f4c00784f70fb9003e1bf800f092a1f52007c4c3009a2732006c017000a09b400c804109f609cc001849b092a))) (q (ReplayFast.packedGroup 2 0xfca006c01f000600c439a80030032003427d800104a2004e0098033069600a2009c3d70b0a00fa007cd0f04a5003600c8003053a00c415d805509f600341f786d7003a03aa006c003053a00c4000800d04a60a9400c800100aa000c14e8031057613ec6878009001e16740008afd00620aec15180170246) (q (ReplayFast.packedGroup 1 0x6c0058007003e00046878013001d001e004800d0002005400380570021001e00f800d0002005c0038053164d005e00f800d01d60f5c46f81570192) (ReplayFast.packedGroup 0 0x50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18571 : (runProg 6 (evenMask 217) (s18571,get4 s18571 0) p18571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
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
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h94 h96 h100 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s18571 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5383,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u94 Z1110 94),Z5837,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2336,Z7808,Z2336,Z2336⟩,(R Z4454 u96 96)⟩,⟨⟨(R u71 Z325 71),Z5492,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1407 28),Z6825,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R (R Z2637 u52 52) u59 59),(R Z4981 u96 96)⟩,⟨⟨Z632,(R Z5621 u96 96),Z632,Z632⟩,⟨(R Z1814 u100 100),Z7055,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u123 (R u121 Z3056 121) 123),Z5086⟩,⟨⟨Z899,Z5730,Z899,Z899⟩,⟨Z2059,Z7456,Z2059,Z2059⟩,Z3786,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5418 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),Z5859,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u46 Z2370 46),Z4911⟩,⟨⟨(R u71 Z362 71),(R Z5519 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6865,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u116 Z2714 116),Z5002⟩,⟨⟨(R u94 Z686 94),(R Z5645 u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1871,Z7169,Z1871,Z1871⟩,(R u123 Z3255 123),(R Z5117 u96 96)⟩,⟨⟨Z950,Z5761,Z950,Z950⟩,⟨Z2177,Z7518,Z2177,Z2177⟩,Z3858,Z5295⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5438 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1232 u96 96),Z6725,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2449,(R Z4940 u100 100)⟩,⟨⟨(R u12 Z456 12),Z5571,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1604 u96 96),Z6920,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2827,Z5020⟩,⟨⟨(R u71 Z746 71),(R Z5671 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1922,Z7239,Z1922,Z1922⟩,Z3519,Z5150⟩,⟨⟨(R u28 Z984 28),Z5784,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u123 Z2232 123),Z7652,(R u123 Z2232 123),(R u123 Z2232 123)⟩,(R Z4138 u96 96),Z5330⟩⟩,⟨⟨⟨Z247,Z5465,Z247,Z247⟩,⟨(R u123 Z1385 123),Z6764,(R u123 Z1385 123),(R u123 Z1385 123)⟩,(R Z2505 u128 128),Z4958⟩,⟨⟨(R Z544 u76 76),(R Z5601 u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1743,Z6978,Z1743,Z1743⟩,Z2888,Z5045⟩,⟨⟨(R u1 Z817 1),(R Z5702 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),Z7289,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3658,Z5206⟩,⟨⟨Z1062,Z5809,Z1062,Z1062⟩,⟨(R u12 Z2258 12),Z7727,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z4334,(R Z5353 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5395,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1125 u118 118),Z5844,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z4468 u96 96)⟩,⟨⟨(R u71 Z329 71),Z5502,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z6835,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,(R u116 Z2646 116),(R Z4985 u96 96)⟩,⟨⟨Z644,(R Z5626 u96 96),Z644,Z644⟩,⟨Z1819,Z7069,Z1819,Z1819⟩,(R u123 (R u121 Z3060 121) 123),Z5091⟩,⟨⟨Z906,Z5741,Z906,Z906⟩,⟨Z2076,Z7464,Z2076,Z2076⟩,Z3803,Z5268⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5423,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),Z5866,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2407,Z4917⟩,⟨⟨(R u71 Z366 71),Z5536,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6880,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2735,Z5007⟩,⟨⟨(R u7 Z710 7),(R Z5652 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1899,Z7194,Z1899,Z1899⟩,Z3335,(R Z5121 u96 96)⟩,⟨⟨Z967,Z5768,Z967,Z967⟩,⟨(R (R Z2188 u110 110) u122 122),Z7536,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3862,Z5316⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5442 u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u57 Z1248 57),Z6732,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2453,Z4944⟩,⟨⟨Z485,Z5582,Z485,Z485⟩,⟨(R (R Z1630 u30 30) u64 64),Z6928,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2853,Z5029⟩,⟨⟨Z758,(R Z5678 u100 100),Z758,Z758⟩,⟨Z1928,Z7260,Z1928,Z1928⟩,Z3534,Z5163⟩,⟨⟨(R u116 Z1000 116),Z5788,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2244,Z7662,Z2244,Z2244⟩,(R Z4262 u96 96),(R Z5341 u96 96)⟩⟩,⟨⟨⟨Z288,Z5469,Z288,Z288⟩,⟨(R u28 Z1395 28),Z6786,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u57 Z2518 57),Z4964⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5606 u96 96),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1756,Z7005,Z1756,Z1756⟩,(R u116 Z2910 116),Z5052⟩,⟨⟨(R u65 Z849 65),(R Z5706 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),Z7300,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3719,Z5212⟩,⟨⟨Z1073,Z5816,Z1073,Z1073⟩,⟨(R u12 Z2262 12),Z7775,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z4358,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5400,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),Z5848,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 (R u46 Z2356 46) 62),Z4716⟩,⟨⟨(R u71 Z333 71),(R (R Z5509 u96 96) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,Z6852,Z1461,Z1461⟩,(R u116 Z2697 116),(R Z4990 u96 96)⟩,⟨⟨Z652,(R Z5632 u96 96),Z652,Z652⟩,⟨Z1825,Z7078,Z1825,Z1825⟩,(R u123 (R u116 Z3105 116) 123),Z5100⟩,⟨⟨Z915,Z5752,Z915,Z915⟩,⟨(R Z2081 u100 100),Z7485,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3827,Z5273⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5429,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,Z5872,Z1203,Z1203⟩,Z2429,(R Z4924 u96 96)⟩,⟨⟨(R u71 Z370 71),Z5544,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1560,Z6897,Z1560,Z1560⟩,Z2761,Z5012⟩,⟨⟨(R u7 Z722 7),(R Z5659 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1905,Z7202,Z1905,Z1905⟩,Z3388,(R Z5126 u96 96)⟩,⟨⟨Z971,Z5772,Z971,Z971⟩,⟨(R Z2212 u59 59),Z7557,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3880,Z5320⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5453 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 Z1331 94),Z6744,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2463,Z4948⟩,⟨⟨(R Z489 u76 76),(R (R Z5590 u96 96) u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u65 Z1698 65),Z6939,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2865,Z5034⟩,⟨⟨Z788,(R Z5686 u100 100),Z788,Z788⟩,⟨Z1957,Z7265,Z1957,Z1957⟩,Z3566,Z5176⟩,⟨⟨(R u116 Z1012 116),Z5793,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2250,Z7701,Z2250,Z2250⟩,Z4306,(R Z5345 u96 96)⟩⟩,⟨⟨⟨Z298,Z5474,Z298,Z298⟩,⟨(R u28 Z1399 28),Z6794,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R (R Z2584 u52 52) u58 58),Z4969⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5610 u96 96),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R Z1760 u100 100),Z7018,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2945 57),(R Z5060 u96 96)⟩,⟨⟨Z877,Z5712,Z877,Z877⟩,⟨(R u71 Z2019 71),Z7392,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3763,Z5234⟩,⟨⟨Z1077,Z5820,Z1077,Z1077⟩,⟨(R Z2289 u100 100),Z7781,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z4392,Z5374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5410,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),Z5852,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 (R u46 Z2364 46) 62),Z4905⟩,⟨⟨(R u7 Z341 7),(R Z5514 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1476 94),Z6857,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u116 Z2705 116),(R Z4994 u100 100)⟩,⟨⟨Z663,(R Z5636 u96 96),Z663,Z663⟩,⟨Z1833,Z7141,Z1833,Z1833⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),Z5108⟩,⟨⟨Z944,Z5756,Z944,Z944⟩,⟨Z2136,Z7507,Z2136,Z2136⟩,Z3833,Z5283⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5434 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1221,Z6717,Z1221,Z1221⟩,Z2439,Z4929⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5558,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R Z1600 u96 96),Z6909,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R (R Z2770 u113 113) u118 118) u125 125),Z5016⟩,⟨⟨(R u71 Z739 71),(R Z5665 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1914,Z7223,Z1914,Z1914⟩,Z3498,Z5143⟩,⟨⟨Z976,Z5780,Z976,Z976⟩,⟨Z2222,Z7602,Z2222,Z2222⟩,Z3884,Z5324⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5458,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z1347 28),Z6757,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2498,(R Z4953 u96 96)⟩,⟨⟨Z531,(R (R Z5597 u96 96) u100 100),Z531,Z531⟩,⟨Z1723,Z6955,Z1723,Z1723⟩,Z2875,Z5038⟩,⟨⟨(R Z808 u96 96),(R Z5697 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7273,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3609,(R Z5195 u96 96)⟩,⟨⟨Z1027,Z5799,Z1027,Z1027⟩,⟨Z2254,Z7707,Z2254,Z2254⟩,(R Z4319 u96 96),(R Z5349 u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5488,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1403 28),Z6814,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z4977⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5614 u96 96),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1764 u100 100),Z7044,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u123 (R u121 Z3046 121) 123),Z5073⟩,⟨⟨Z886,Z5717,Z886,Z886⟩,⟨Z2030,Z7440,Z2030,Z2030⟩,Z3780,(R Z5245 u96 96)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5830,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7791,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z4420,Z5378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5388,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z5840,Z1114,Z1114⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7812,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,(R Z4462 u96 96)⟩,⟨⟨(R u71 Z326 71),Z5493,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6831,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,(R (R Z2638 u52 52) u59 59),(R Z4982 u96 96)⟩,⟨⟨Z635,(R Z5623 u96 96),Z635,Z635⟩,⟨(R Z1815 u100 100),Z7059,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u123 (R u121 Z3057 121) 123),Z5088⟩,⟨⟨Z903,Z5731,Z903,Z903⟩,⟨Z2064,Z7457,Z2064,Z2064⟩,Z3787,Z5258⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5419 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),Z5860,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2401,Z4914⟩,⟨⟨(R u71 Z363 71),(R Z5522 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6869,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u116 (R Z2716 u100 100) 116),Z5003⟩,⟨⟨Z689,(R Z5646 u96 96),Z689,Z689⟩,⟨Z1879,Z7173,Z1879,Z1879⟩,(R u123 Z3256 123),(R Z5118 u96 96)⟩,⟨⟨Z952,Z5762,Z952,Z952⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z7531,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,Z3859,Z5313⟩⟩,⟨⟨⟨Z141,(R Z5439 u96 96),Z141,Z141⟩,⟨(R Z1234 u96 96),Z6726,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2450,Z4941⟩,⟨⟨Z473,Z5575,Z473,Z473⟩,⟨(R u28 Z1611 28),Z6923,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2830,Z5021⟩,⟨⟨(R u71 Z748 71),(R Z5672 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1923,Z7244,Z1923,Z1923⟩,Z3524,Z5151⟩,⟨⟨(R u28 Z987 28),Z5785,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2237 u105 105),Z7656,(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R Z4201 u96 96),Z5333⟩⟩,⟨⟨⟨Z267,Z5466,Z267,Z267⟩,⟨(R u123 Z1386 123),Z6775,(R u123 Z1386 123),(R u123 Z1386 123)⟩,(R (R Z2506 u110 110) u128 128),Z4959⟩,⟨⟨Z545,(R Z5602 u96 96),Z545,Z545⟩,⟨Z1744,Z6983,Z1744,Z1744⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z5046⟩,⟨⟨(R u1 Z823 1),(R Z5703 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z7294,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3661,Z5208⟩,⟨⟨Z1067,Z5810,Z1067,Z1067⟩,⟨Z2259,Z7769,Z2259,Z2259⟩,Z4342,(R Z5355 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5397,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),Z5845,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2347 u105 105) u125 125),(R Z4488 u100 100)⟩,⟨⟨(R u71 Z330 71),Z5504,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1412 28),Z6848,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u116 Z2693 116),(R Z4986 u96 96)⟩,⟨⟨Z646,(R Z5628 u96 96),Z646,Z646⟩,⟨Z1820,Z7071,Z1820,Z1820⟩,(R u123 Z3069 123),Z5092⟩,⟨⟨Z910,Z5742,Z910,Z910⟩,⟨(R Z2077 u100 100),Z7470,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3805,Z5269⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5424,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,Z5868,Z1182,Z1182⟩,Z2413,Z4919⟩,⟨⟨(R u71 Z367 71),Z5540,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1553,Z6888,Z1553,Z1553⟩,(R (R Z2740 u54 54) u61 61),Z5008⟩,⟨⟨(R u7 Z713 7),(R Z5653 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1900,Z7197,Z1900,Z1900⟩,Z3373,(R Z5122 u96 96)⟩,⟨⟨Z968,Z5769,Z968,Z968⟩,⟨Z2189,Z7538,Z2189,Z2189⟩,Z3866,Z5317⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5444 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1288,Z6733,Z1288,Z1288⟩,Z2454,Z4945⟩,⟨⟨Z486,Z5586,Z486,Z486⟩,⟨Z1659,Z6933,Z1659,Z1659⟩,Z2854,Z5030⟩,⟨⟨(R u12 Z770 12),(R Z5679 u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1931,Z7261,Z1931,Z1931⟩,Z3545,Z5165⟩,⟨⟨(R u116 Z1003 116),Z5789,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2245,Z7668,Z2245,Z2245⟩,(R Z4264 u96 96),(R Z5342 u96 96)⟩⟩,⟨⟨⟨Z291,Z5470,Z291,Z291⟩,⟨(R u28 Z1396 28),Z6788,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2560,Z4965⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5607 u96 96),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1757,Z7008,Z1757,Z1757⟩,(R u116 Z2911 116),Z5056⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5708,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z2013 71),Z7303,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3722,Z5215⟩,⟨⟨Z1074,Z5817,Z1074,Z1074⟩,⟨Z2269,Z7777,Z2269,Z2269⟩,Z4362,Z5366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5401,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),Z5849,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 (R u46 Z2358 46) 62),Z4724⟩,⟨⟨(R u7 Z337 7),(R Z5510 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6853,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u116 Z2699 116),(R Z4991 u100 100)⟩,⟨⟨Z653,(R Z5633 u96 96),Z653,Z653⟩,⟨Z1827,Z7137,Z1827,Z1827⟩,Z3211,Z5101⟩,⟨⟨Z917,Z5753,Z917,Z917⟩,⟨(R Z2082 u100 100),Z7492,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3828,Z5274⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5431 u96 96) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1205,Z6713,Z1205,Z1205⟩,Z2430,(R Z4925 u100 100)⟩,⟨⟨(R u65 Z415 65),Z5548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1566,Z6903,Z1566,Z1566⟩,(R (R (R Z2766 u113 113) u118 118) u125 125),Z5013⟩,⟨⟨(R u7 Z725 7),(R Z5661 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1908,Z7203,Z1908,Z1908⟩,Z3452,(R Z5136 u100 100)⟩,⟨⟨(R u28 Z972 28),Z5773,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2213 u59 59),Z7584,(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3881,Z5321⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5454,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z6749,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,Z2472,Z4950⟩,⟨⟨(R Z492 u76 76),(R (R Z5591 u96 96) u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6942,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2866,Z5035⟩,⟨⟨Z799,(R Z5691 u100 100),Z799,Z799⟩,⟨Z1963,Z7266,Z1963,Z1963⟩,Z3589,Z5177⟩,⟨⟨(R u116 Z1015 116),Z5794,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u12 Z2251 12),Z7702,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z4308,(R Z5346 u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5480,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z6795,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,(R (R Z2585 u54 54) u58 58),Z4971⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5611 u96 96),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R Z1761 u100 100),Z7027,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2946 57),Z5063⟩,⟨⟨Z879,Z5713,Z879,Z879⟩,⟨(R u71 Z2021 71),Z7414,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3775,(R (R Z5235 u96 96) u100 100)⟩,⟨⟨Z1079,Z5821,Z1079,Z1079⟩,⟨(R (R Z2290 u76 76) u100 100),Z7787,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z4396,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5413,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),Z5855,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 (R u46 Z2365 46) 62),Z4906⟩,⟨⟨(R u7 Z343 7),(R Z5515 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1487,Z6858,Z1487,Z1487⟩,(R u116 Z2707 116),(R Z4995 u100 100)⟩,⟨⟨(R Z673 u30 30),(R Z5637 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1836,Z7144,Z1836,Z1836⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),Z5114⟩,⟨⟨Z945,Z5757,Z945,Z945⟩,⟨(R u46 Z2141 46),Z7508,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3837,Z5285⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5435 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1227,Z6719,Z1227,Z1227⟩,Z2441,Z4931⟩,⟨⟨Z440,Z5559,Z440,Z440⟩,⟨(R Z1601 u96 96),Z6911,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R (R Z2771 u113 113) u125 125),Z5017⟩,⟨⟨(R u71 Z740 71),(R Z5668 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1919,Z7224,Z1919,Z1919⟩,Z3500,Z5144⟩,⟨⟨(R u28 Z978 28),Z5781,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u123 Z2223 123),Z7627,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3885,Z5325⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5462,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z1349 28),Z6759,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2501 u110 110) u128 128),(R Z4954 u100 100)⟩,⟨⟨(R Z540 u76 76),(R Z5598 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1724,Z6973,Z1724,Z1724⟩,Z2876,Z5039⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5698 u100 100),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7274,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3615,(R Z5196 u100 100)⟩,⟨⟨Z1032,Z5800,Z1032,Z1032⟩,⟨(R u12 Z2255 12),Z7713,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z4320 u96 96),(R Z5350 u96 96)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5489,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z6818,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,Z2613,Z4978⟩,⟨⟨Z599,(R Z5615 u96 96),Z599,Z599⟩,⟨Z1773,Z7046,Z1773,Z1773⟩,(R u123 (R u121 Z3047 121) 123),(R Z5075 u96 96)⟩,⟨⟨Z890,Z5723,Z890,Z890⟩,⟨Z2042,Z7441,Z2042,Z2042⟩,Z3782,(R Z5246 u96 96)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5831,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7793,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R (R Z4422 u96 96) u100 100),Z5379⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5390,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z1116 94),Z5842,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7823,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,(R Z4464 u96 96)⟩,⟨⟨(R u71 Z327 71),Z5497,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z1409 28),Z6832,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2639 u59 59),(R Z4983 u96 96)⟩,⟨⟨Z638,(R Z5624 u96 96),Z638,Z638⟩,⟨(R Z1816 u100 100),Z7061,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u123 (R u121 Z3058 121) 123),(R Z5089 u96 96)⟩,⟨⟨Z904,Z5736,Z904,Z904⟩,⟨Z2070,Z7458,Z2070,Z2070⟩,Z3789,Z5260⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5421,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1172 71),Z5862,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2402,Z4915⟩,⟨⟨(R u71 Z364 71),(R Z5531 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6874,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u116 (R Z2717 u100 100) 116),Z5005⟩,⟨⟨(R u94 Z692 94),(R Z5648 u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1893,Z7179,Z1893,Z1893⟩,(R (R Z3261 u125 125) u128 128),(R Z5119 u96 96)⟩,⟨⟨Z964,Z5763,Z964,Z964⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z7532,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,Z3860,(R Z5314 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5440 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u57 Z1239 57),Z6727,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2451,Z4942⟩,⟨⟨Z476,Z5576,Z476,Z476⟩,⟨(R u28 Z1612 28),Z6925,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2836,Z5022⟩,⟨⟨(R u71 Z749 71),(R Z5673 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1924,Z7257,Z1924,Z1924⟩,Z3527,Z5155⟩,⟨⟨Z997,Z5786,Z997,Z997⟩,⟨Z2242,Z7659,Z2242,Z2242⟩,(R Z4204 u96 96),Z5338⟩⟩,⟨⟨⟨Z268,Z5467,Z268,Z268⟩,⟨(R u123 Z1387 123),Z6784,(R u123 Z1387 123),(R u123 Z1387 123)⟩,(R u57 Z2509 57),Z4960⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5603 u96 96),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1746,Z6988,Z1746,Z1746⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z5047⟩,⟨⟨(R u65 Z840 65),(R Z5704 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),Z7296,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3708,(R Z5209 u96 96)⟩,⟨⟨Z1070,Z5812,Z1070,Z1070⟩,⟨(R u12 Z2260 12),Z7771,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z4346,(R Z5356 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5398,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),Z5846,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 (R u46 Z2351 46) 62),Z4548⟩,⟨⟨(R u71 Z331 71),Z5506,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6849,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,(R u116 Z2694 116),(R Z4987 u96 96)⟩,⟨⟨Z649,(R Z5630 u96 96),Z649,Z649⟩,⟨Z1822,Z7073,Z1822,Z1822⟩,Z3071,Z5095⟩,⟨⟨Z911,Z5745,Z911,Z911⟩,⟨(R Z2078 u100 100),Z7479,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3806,Z5270⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5425,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1197,Z5869,Z1197,Z1197⟩,Z2418,Z4921⟩,⟨⟨(R u71 Z368 71),Z5541,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1554,Z6892,Z1554,Z1554⟩,(R (R Z2741 u54 54) u61 61),Z5010⟩,⟨⟨(R u7 Z716 7),(R Z5655 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,Z7198,Z1902,Z1902⟩,Z3378,(R Z5123 u96 96)⟩,⟨⟨Z969,Z5770,Z969,Z969⟩,⟨Z2207,Z7539,Z2207,Z2207⟩,Z3868,Z5318⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5447 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z1302 28),Z6739,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2459,Z4946⟩,⟨⟨(R Z487 u76 76),(R (R Z5587 u96 96) u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u65 Z1689 65),Z6935,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2855,Z5031⟩,⟨⟨(R u12 Z771 12),(R Z5680 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1937,Z7262,Z1937,Z1937⟩,Z3546,Z5172⟩,⟨⟨(R u116 Z1006 116),Z5790,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u12 Z2246 12),Z7682,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z4284,(R Z5343 u96 96)⟩⟩,⟨⟨⟨Z294,Z5471,Z294,Z294⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6789,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4966 u96 96)⟩,⟨⟨(R u12 Z557 12),(R Z5608 u96 96),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1758,Z7010,Z1758,Z1758⟩,(R u116 Z2923 116),Z5057⟩,⟨⟨Z864,Z5710,Z864,Z864⟩,⟨(R u71 Z2016 71),Z7362,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3742,Z5221⟩,⟨⟨Z1075,Z5818,Z1075,Z1075⟩,⟨Z2271,Z7778,Z2271,Z2271⟩,Z4366,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5402,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1146 7),Z5850,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 (R u46 Z2360 46) 62),Z4732⟩,⟨⟨(R u7 Z338 7),(R Z5511 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6855,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u116 Z2701 116),(R Z4992 u100 100)⟩,⟨⟨Z654,(R Z5634 u96 96),Z654,Z654⟩,⟨Z1829,Z7138,Z1829,Z1829⟩,Z3231,(R Z5102 u96 96)⟩,⟨⟨Z938,Z5754,Z938,Z938⟩,⟨(R u57 Z2086 57),Z7497,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3829,Z5275⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5432 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1207,Z6715,Z1207,Z1207⟩,Z2431,Z4926⟩,⟨⟨(R u65 Z418 65),Z5549,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1568,Z6905,Z1568,Z1568⟩,(R (R (R Z2767 u113 113) u118 118) u125 125),Z5014⟩,⟨⟨(R u71 Z733 71),(R Z5663 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1909,Z7204,Z1909,Z1909⟩,Z3489,Z5138⟩,⟨⟨Z973,Z5777,Z973,Z973⟩,⟨Z2220,Z7597,Z2220,Z2220⟩,Z3882,Z5322⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5456,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,Z6755,Z1341,Z1341⟩,Z2485,Z4951⟩,⟨⟨Z493,(R (R Z5593 u96 96) u100 100),Z493,Z493⟩,⟨Z1712,Z6950,Z1712,Z1712⟩,Z2872,Z5036⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5692 u100 100),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7267,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3591,Z5181⟩,⟨⟨(R Z1017 u92 92),Z5796,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u12 Z2252 12),Z7704,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R Z4317 u96 96),(R Z5347 u96 96)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5481,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1401 28),Z6798,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4972⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5612 u96 96),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R Z1762 u100 100),Z7031,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z5066⟩,⟨⟨Z882,Z5715,Z882,Z882⟩,⟨(R u71 Z2022 71),Z7419,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3776,(R Z5237 u96 96)⟩,⟨⟨Z1082,Z5822,Z1082,Z1082⟩,⟨(R Z2291 u76 76),Z7788,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z4408,Z5376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5415,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1165 71),Z5856,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 (R u46 Z2367 46) 62),(R Z4908 u96 96)⟩,⟨⟨(R u7 Z344 7),(R Z5516 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6859,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u116 Z2710 116),(R Z4998 u100 100)⟩,⟨⟨Z679,(R Z5641 u96 96),Z679,Z679⟩,⟨(R Z1839 u52 52),Z7148,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z5115 u96 96) u100 100)⟩,⟨⟨Z947,Z5759,Z947,Z947⟩,⟨Z2151,Z7513,Z2151,Z2151⟩,Z3840,Z5290⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5436 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1229 u96 96),Z6720,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2443,Z4937⟩,⟨⟨(R u12 Z452 12),Z5564,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1602 u96 96),Z6912,(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2825,Z5018⟩,⟨⟨(R u71 Z742 71),(R Z5669 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1920,Z7227,Z1920,Z1920⟩,Z3501,Z5146⟩,⟨⟨(R u28 Z981 28),Z5782,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2224,Z7634,Z2224,Z2224⟩,Z4116,Z5326⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5463,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1355,Z6760,Z1355,Z1355⟩,(R (R Z2503 u110 110) u128 128),Z4955⟩,⟨⟨(R Z541 u76 76),(R Z5599 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1726,Z6974,Z1726,Z1726⟩,Z2877,Z5040⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5699 u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u7 Z1986 7),Z7278,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3616,Z5198⟩,⟨⟨Z1044,Z5805,Z1044,Z1044⟩,⟨Z2256,Z7714,Z2256,Z2256⟩,(R Z4322 u100 100),(R Z5351 u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5490,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1405 28),Z6821,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R (R Z2634 u52 52) u59 59),(R (R Z4979 u96 96) u100 100)⟩,⟨⟨Z609,(R Z5616 u96 96),Z609,Z609⟩,⟨Z1802,Z7048,Z1802,Z1802⟩,(R u123 (R u121 Z3048 121) 123),Z5078⟩,⟨⟨Z892,Z5726,Z892,Z892⟩,⟨Z2044,Z7453,Z2044,Z2044⟩,Z3783,(R Z5248 u100 100)⟩,⟨⟨(R u94 Z1107 94),Z5833,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2295,Z7798,Z2295,Z2295⟩,(R Z4434 u96 96),Z5380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5393,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 Z1119 94),Z5843,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7829,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R Z4466 u96 96)⟩,⟨⟨(R u71 Z328 71),Z5498,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6834,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,(R u123 (R u116 Z2644 116) 123),(R Z4984 u96 96)⟩,⟨⟨Z641,(R Z5625 u96 96),Z641,Z641⟩,⟨Z1817,Z7064,Z1817,Z1817⟩,(R u123 (R u121 Z3059 121) 123),(R Z5090 u100 100)⟩,⟨⟨Z905,Z5737,Z905,Z905⟩,⟨Z2071,Z7460,Z2071,Z2071⟩,Z3801,Z5266⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5422,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1174 71),Z5864,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2404,Z4916⟩,⟨⟨(R u71 Z365 71),Z5534,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6878,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u116 (R Z2718 u100 100) 116),Z5006⟩,⟨⟨(R u7 Z707 7),(R Z5650 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1898,Z7193,Z1898,Z1898⟩,Z3326,(R Z5120 u96 96)⟩,⟨⟨Z966,Z5766,Z966,Z966⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z7535,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3861,(R Z5315 u100 100)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5441 u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u57 Z1242 57),Z6731,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2452,Z4943⟩,⟨⟨Z484,Z5580,Z484,Z484⟩,⟨(R u28 Z1623 28),Z6926,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2852,Z5027⟩,⟨⟨(R u71 Z751 71),(R Z5676 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1925,Z7258,Z1925,Z1925⟩,Z3531,Z5156⟩,⟨⟨Z999,Z5787,Z999,Z999⟩,⟨Z2243,Z7660,Z2243,Z2243⟩,Z4248,(R (R Z5340 u96 96) u100 100)⟩⟩,⟨⟨⟨Z270,Z5468,Z270,Z270⟩,⟨(R (R Z1388 u89 89) u92 92),Z6785,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u57 Z2512 57),Z4962⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5604 u96 96),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1755,Z7001,Z1755,Z1755⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z5049⟩,⟨⟨(R u65 Z843 65),(R Z5705 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),Z7298,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3716,(R Z5210 u100 100)⟩,⟨⟨Z1072,Z5815,Z1072,Z1072⟩,⟨(R u12 Z2261 12),Z7772,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z4350,(R Z5361 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5399,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),Z5847,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 (R u46 Z2354 46) 62),Z4644⟩,⟨⟨(R u71 Z332 71),Z5508,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z6851,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,(R u116 Z2696 116),(R Z4989 u96 96)⟩,⟨⟨Z650,(R Z5631 u96 96),Z650,Z650⟩,⟨Z1823,Z7075,Z1823,Z1823⟩,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z5099⟩,⟨⟨Z913,Z5750,Z913,Z913⟩,⟨(R Z2079 u100 100),Z7483,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3826,Z5271⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5426,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1198,Z5871,Z1198,Z1198⟩,Z2428,Z4922⟩,⟨⟨(R u71 Z369 71),Z5542,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1557,Z6894,Z1557,Z1557⟩,(R (R Z2744 u54 54) u61 61),Z5011⟩,⟨⟨(R u7 Z719 7),(R Z5656 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1903,Z7199,Z1903,Z1903⟩,Z3382,(R Z5125 u96 96)⟩,⟨⟨Z970,Z5771,Z970,Z970⟩,⟨(R Z2210 u59 59),Z7548,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3875,Z5319⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5452 u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6743,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2461,Z4947⟩,⟨⟨(R Z488 u76 76),(R (R Z5588 u96 96) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1692 65),Z6937,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2864,Z5032⟩,⟨⟨(R u12 Z777 12),(R Z5685 u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1951,Z7264,Z1951,Z1951⟩,Z3564,Z5174⟩,⟨⟨(R u116 Z1009 116),Z5791,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u12 Z2249 12),Z7684,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z4288,(R Z5344 u96 96)⟩⟩,⟨⟨⟨Z295,Z5472,Z295,Z295⟩,⟨(R u28 Z1398 28),Z6790,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4968⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5609 u96 96),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R Z1759 u100 100),Z7015,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2928 u118 118) u128 128),Z5058⟩,⟨⟨Z875,Z5711,Z875,Z875⟩,⟨(R u71 Z2018 71),Z7366,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3756,(R Z5222 u96 96)⟩,⟨⟨Z1076,Z5819,Z1076,Z1076⟩,⟨Z2280,Z7779,Z2280,Z2280⟩,Z4368,Z5373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5406,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),Z5851,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 (R u46 Z2362 46) 62),Z4904⟩,⟨⟨(R u7 Z340 7),(R Z5512 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 Z1475 94),Z6856,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R u116 Z2703 116),(R Z4993 u100 100)⟩,⟨⟨Z657,(R Z5635 u96 96),Z657,Z657⟩,⟨Z1831,Z7140,Z1831,Z1831⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),Z5105⟩,⟨⟨Z941,Z5755,Z941,Z941⟩,⟨(R u57 Z2095 57),Z7503,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3830,Z5276⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5433 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1215,Z6716,Z1215,Z1215⟩,Z2434,Z4927⟩,⟨⟨(R u65 Z424 65),Z5550,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1574,Z6906,Z1574,Z1574⟩,(R (R Z2769 u118 118) u125 125),Z5015⟩,⟨⟨(R u71 Z736 71),(R Z5664 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1911,Z7206,Z1911,Z1911⟩,Z3495,Z5141⟩,⟨⟨(R u28 Z975 28),Z5779,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u123 Z2221 123),Z7601,(R u123 Z2221 123),(R u123 Z2221 123)⟩,Z3883,Z5323⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5457,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1346 28),Z6756,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2489,Z4952⟩,⟨⟨(R u12 Z503 12),(R (R Z5596 u96 96) u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1715,Z6954,Z1715,Z1715⟩,Z2873,Z5037⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5696 u100 100),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7268,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3594,Z5185⟩,⟨⟨Z1023,Z5797,Z1023,Z1023⟩,⟨Z2253,Z7705,Z2253,Z2253⟩,(R Z4318 u96 96),(R Z5348 u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5487,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z6802,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,(R u116 Z2602 116),Z4973⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5613 u96 96),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1763,Z7038,Z1763,Z1763⟩,(R u123 (R u121 Z3045 121) 123),Z5071⟩,⟨⟨Z885,Z5716,Z885,Z885⟩,⟨(R u71 Z2023 71),Z7435,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3778,(R Z5240 u96 96)⟩,⟨⟨Z1088,Z5826,Z1088,Z1088⟩,⟨(R (R Z2292 u76 76) u100 100),Z7790,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z4416,Z5377⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5417,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),Z5858,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 (R u46 Z2368 46) 62),Z4910⟩,⟨⟨(R u71 Z361 71),(R Z5517 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6864,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u116 (R Z2713 u100 100) 116),(R Z5000 u100 100)⟩,⟨⟨Z680,(R Z5642 u96 96),Z680,Z680⟩,⟨(R Z1842 u52 52),Z7167,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u123 Z3254 123),(R Z5116 u96 96)⟩,⟨⟨Z948,Z5760,Z948,Z948⟩,⟨(R Z2160 u58 58),Z7517,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3854,Z5292⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5437 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1230 u96 96),Z6723,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2448,(R Z4939 u96 96)⟩,⟨⟨(R u12 Z453 12),Z5569,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1603 u96 96),Z6919,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2826,Z5019⟩,⟨⟨(R u71 Z745 71),(R Z5670 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1921,Z7234,Z1921,Z1921⟩,Z3505,Z5149⟩,⟨⟨Z982,Z5783,Z982,Z982⟩,⟨(R u123 Z2225 123),Z7639,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z4130,(R Z5327 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5464,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1384,Z6761,Z1384,Z1384⟩,(R (R Z2504 u110 110) u128 128),Z4956⟩,⟨⟨(R Z543 u76 76),(R Z5600 u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1729,Z6976,Z1729,Z1729⟩,Z2878,Z5041⟩,⟨⟨Z811,(R Z5701 u100 100),Z811,Z811⟩,⟨(R u7 Z1987 7),Z7283,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3620,Z5201⟩,⟨⟨Z1058,Z5806,Z1058,Z1058⟩,⟨(R u12 Z2257 12),Z7723,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z4330,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5491,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6824,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,(R (R Z2635 u52 52) u59 59),(R Z4980 u96 96)⟩,⟨⟨Z629,(R Z5619 u96 96),Z629,Z629⟩,⟨(R Z1813 u100 100),Z7049,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u123 (R u121 Z3055 121) 123),Z5081⟩,⟨⟨Z894,Z5727,Z894,Z894⟩,⟨Z2047,Z7454,Z2047,Z2047⟩,Z3784,(R Z5249 u100 100)⟩,⟨⟨Z1108,Z5836,Z1108,Z1108⟩,⟨(R u46 Z2299 46),Z7799,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R Z4450 u96 96),Z5381⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18571 ok18571)
