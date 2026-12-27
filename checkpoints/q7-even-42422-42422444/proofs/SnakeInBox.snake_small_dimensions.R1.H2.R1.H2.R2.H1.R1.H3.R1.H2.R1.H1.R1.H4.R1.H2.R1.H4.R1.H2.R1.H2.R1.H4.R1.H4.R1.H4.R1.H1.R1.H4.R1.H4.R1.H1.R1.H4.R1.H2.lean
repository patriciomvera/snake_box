import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s27914 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810733698323546123) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 9371900851529957670964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 134704133898320) (lf 56630687948871) (lf 56630687948871)) (node (lf 1666396739890462770) (lf 855780693203468336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552966797) (lf 774702703086764056) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 9150539925943575281722) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252525584) (lf 7453376393276635529224) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3252619)) (node (node (lf 1237015) (lf 8412697165899917639704) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1144040757645852744) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287405265141786) (lf 7010456383720266088468) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440941)) (node (node (lf 18143888236565) (lf 819749694476828716) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956079) (lf 1103478675661520916) (lf 69823350956079) (lf 69823350956079)) (node (lf 134155788124324) (lf 7674728324857902694426) (lf 134155788124324) (lf 134155788124324)) (lf 3391829))) (node (node (node (lf 1597603) (lf 981883680853491723) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 8412553067204515938358) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729259986953) (lf 7674512142180183867400) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023543) (lf 936849884542795832) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 8043591147639215128600) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 126450682888256) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (lf 3260685)) (node (node (lf 14429905047) (lf 8486313007608072929308) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 9371927890719907987540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 7010591491709087449108) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 103914386137229) (lf 963864884029227052) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362477601) (lf 1103472079396962336) (lf 4362477601) (lf 4362477601)) (node (lf 135805726941383) (lf 7674728328156437577760) (lf 135805726941383) (lf 135805726941383)) (lf 3375461))) (node (node (node (lf 13221568645) (lf 119852807749643) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 1116992771199664182) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 6789122469836043321352) (lf 1679437) (lf 1679437)) (node (lf 17114783959) (lf 1071978764487688286) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 9150422813661565763608) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 981902372551442496) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 6789122472035066576908) (lf 1761367) (lf 1761367)) (lf 3326231)) (node (node (lf 10330428900450345582600) (lf 963856087936139292) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136901614297269) (lf 9150621008329054142554) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827025) (lf 6789122477532624715798) (lf 1827025) (lf 1827025)) (lf 3326271)) (node (node (lf 1826967) (lf 7896026217641687826484) (lf 1826967) (lf 1826967)) (node (lf 8338874188302428700867) (lf 1103486373450989606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196222757368004680) (lf 8781478931584518651940) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342703))) (node (node (node (lf 9740205138888510980100) (lf 1144034160575987723) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550774955) (lf 9371981917422762115126) (lf 12550774955) (lf 12550774955)) (node (lf 990906280989769868) (lf 7010591485112017682440) (lf 990906280989769868) (lf 990906280989769868)) (lf 8523735135)) (node (node (lf 117108525670547) (lf 1116976278525247512) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387139475112755220) (lf 981896874993221704) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1761493) (lf 7231979437793722482700) (lf 1761493) (lf 1761493)) (lf 3244321)) (node (node (lf 32437539397651) (lf 8486457122796149047324) (lf 32437539397651) (lf 32437539397651)) (node (lf 855787295844221082) (lf 1103489669972656136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007363) (lf 7453367393773962166294) (lf 15504007363) (lf 15504007363)) (lf 3490121)) (node (node (lf 11208532131) (lf 1116991671687970868) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1103503966845255736) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503584176538181550126) (lf 855775195645329446) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 981870486713761803) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 9371909858729212428340) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 5682227753418909384712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007219) (lf 8191210153817619808312) (lf 2007219) (lf 2007219))) (node (node (lf 112161730035853) (lf 8043555118842196099096) (lf 112161730035853) (lf 112161730035853)) (node (lf 792728653582860428) (lf 9371909862027747311674) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 7674755336560062316552) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 10256632912558071889926) (lf 9371972893730832941080) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107957911) (lf 9150539935839179931724) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253801626) (lf 6789122476433113088020) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211569)) (node (node (lf 10477894764999764770828) (lf 837764092986343468) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11732696719620923899950) (lf 1103490770289606676) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 61029942616135) (lf 936833391868379162) (lf 61029942616135) (lf 61029942616135)) (lf 3539285))) (node (node (node (lf 1409359877) (lf 100059853537291) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 918834384642506806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 6789077433839769534472) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147447) (lf 882809987549134910) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 9371756720948718764056) (lf 5436219409) (lf 5436219409)) (node (lf 1369121227842879504) (lf 963882476215304256) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 8191020978444014092300) (lf 1744981) (lf 1744981)) (lf 3211535)) (node (node (lf 13745439023113) (lf 819740898383806492) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136309) (lf 9150621005030519259220) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364418639) (lf 828743702276407316) (lf 69825364418639) (lf 69825364418639)) (lf 3277113)) (node (node (lf 8117414157133615939732) (lf 9150539918246993887276) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 1103496268653133856) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846534) (lf 936836690403262496) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506533))) (node (node (node (lf 11074183301) (lf 139646432968711) (lf 11074183301) (lf 11074183301)) (node (lf 828759099600830600) (lf 8043735279319965663286) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388872717) (lf 7674566185375712411656) (lf 44535388872717) (lf 44535388872717)) (lf 16577650871)) (node (node (lf 29138736029715) (lf 954846689523925016) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282388627) (lf 1144031961552699456) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 6789140486433576091660) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162395)) (node (node (lf 12416393367) (lf 1116978477548437532) (lf 12416393367) (lf 12416393367)) (node (lf 16711622837) (lf 9371981942711529554020) (lf 16711622837) (lf 16711622837)) (node (lf 1712289) (lf 720658410730946582) (lf 1712289) (lf 1712289)) (lf 3359043)) (node (node (lf 35736342732825) (lf 9150404814656219037748) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042021443) (lf 134701315325990) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040878251) (lf 6789167522324991524902) (lf 16040878251) (lf 16040878251)) (lf 3424627))) (node (node (node (lf 10201669764) (lf 6641530511643681980440) (lf 10201669764) (lf 10201669764)) (node (lf 26941055131685) (lf 954865381221597242) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 7674674271766769500168) (lf 5436465223) (lf 5436465223)) (lf 140204310388959)) (node (node (lf 117108525703317) (lf 8043699234030272217112) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517816152213) (lf 963886874261880904) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761433) (lf 7674728317161321299980) (lf 1761433) (lf 1761433)) (lf 3227941)) (node (node (lf 10404369013426366930954) (lf 9150548916650155622428) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685107381) (lf 1103463281961631756) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 891795196571336726) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 11476983971) (lf 963869282075738164) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 134702925938750) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114718439) (lf 8191246172719034187814) (lf 17114718439) (lf 17114718439)) (lf 819738698689216523)))) (node (node (node (node (lf 548883) (lf 810742494416699403) (lf 548883) (lf 548883)) (node (lf 12148056197) (lf 9371972909123995729972) (lf 12148056197) (lf 12148056197)) (node (lf 126458200121538) (lf 7453115184498247565320) (lf 126458200121538) (lf 126458200121538)) (node (lf 1859795) (lf 7674728341350577111096) (lf 1859795) (lf 1859795))) (node (node (lf 385035) (lf 9371720692151699734552) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 9150620990736868098106) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 5682263784414951669772) (lf 5839151171) (lf 5839151171)) (lf 3211529)) (node (node (lf 10256777044238822162438) (lf 774704902646890524) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 8486529206778466173004) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 7674566191972782178324) (lf 14832853205) (lf 14832853205)) (lf 3375413)) (node (node (lf 1279039888305586188) (lf 918828887084367916) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 17114325179) (lf 1103473178237517846) (lf 17114325179) (lf 17114325179)) (node (lf 61029808365607) (lf 7010591498306157215776) (lf 61029808365607) (lf 61029808365607)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 102258876825611) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 1026920777310011446) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 7674521149379438624776) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 999903577860980798) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 7822239225953552613400) (lf 1812127763) (lf 1812127763)) (node (lf 1450157) (lf 1117004865827602496) (lf 1450157) (lf 1450157)) (node (lf 1531270608053633044) (lf 7010438364923710062604) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326223)) (node (node (lf 31337759301641) (lf 9150404801462079504412) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 9371927891819419615318) (lf 35737953542169) (lf 35737953542169)) (node (lf 17114587355) (lf 7305793440084505690132) (lf 17114587355) (lf 17114587355)) (lf 3473723)) (node (node (lf 1319067) (lf 8486529189186280128556) (lf 1319067) (lf 1319067)) (node (lf 13624713411) (lf 1103483074781839396) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720617126) (lf 7305658340891777351716) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457383))) (node (node (node (lf 188423) (lf 1117004865827602443) (lf 188423) (lf 188423)) (node (lf 101166882275464) (lf 8486466144289054965814) (lf 101166882275464) (lf 101166882275464)) (node (lf 114912724082829) (lf 6789149491433807593480) (lf 114912724082829) (lf 114912724082829)) (lf 1693419988264484920)) (node (node (lf 46731190542357) (lf 1035911484024553496) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 1144034160575987776) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 7674611223571009454092) (lf 14430134471) (lf 14430134471)) (lf 3326235)) (node (node (lf 10268876937) (lf 963856087936204828) (lf 10268876937) (lf 10268876937)) (node (lf 34638576050203) (lf 1103463281693196296) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 7010591492808599076886) (lf 6778806339) (lf 6778806339)) (lf 3162439)) (node (node (lf 10805813401) (lf 9371783757939645825076) (lf 10805813401) (lf 10805813401)) (node (lf 55531042086981) (lf 1103489672657010736) (lf 55531042086981) (lf 55531042086981)) (node (lf 15973761194) (lf 7305739406784581795878) (lf 15973761194) (lf 15973761194)) (lf 3375481))) (node (node (node (lf 614411) (lf 7526974227183351070744) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 1035930175722225722) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 7231979435594699227144) (lf 6375989323) (lf 6375989323)) (lf 140203706269886)) (node (node (lf 117110136348821) (lf 9371864807339775852568) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 1035945568885194824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711852185) (lf 936825695286984716) (lf 16711852185) (lf 16711852185)) (lf 3260711)) (node (node (lf 14698127515) (lf 9150620974244193681436) (lf 14698127515) (lf 14698127515)) (node (lf 12685058205) (lf 1103490769752735756) (lf 12685058205) (lf 12685058205)) (node (lf 1603338648727339076) (lf 6789122479731647971354) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490125)) (node (node (lf 15235113123) (lf 7822338320538517733428) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 1103503967650562116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15973613744) (lf 8781650069469870669862) (lf 15973613744) (lf 15973613744)) (lf 83567715745803)))) (node (node (node (node (lf 1335429) (lf 98960341893131) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 837769590544482358) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 5903624711100845686792) (lf 57729259987013) (lf 57729259987013)) (node (lf 2040053) (lf 891813888269008952) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 810731500642664472) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 116553870278720) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 6272559594774731063308) (lf 14295916739) (lf 14295916739)) (lf 3326217)) (node (node (lf 14429659287) (lf 810733699665920028) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651925158) (lf 8043744303011894837332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810637) (lf 6789149498030877360148) (lf 1810637) (lf 1810637)) (lf 3506485)) (node (node (lf 103914386186381) (lf 1026915279751872556) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356228129) (lf 1103503964563554326) (lf 35738356228129) (lf 35738356228129)) (node (lf 108203214782563847118798886) (lf 828750299346173984) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539291))) (node (node (node (lf 4630814725) (lf 1144016568389681163) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 918834384642572342) (lf 11208532105) (lf 11208532105)) (node (lf 13758980291) (lf 6272586614173472079880) (lf 13758980291) (lf 13758980291)) (node (lf 16712130791) (lf 936856481612562500) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 8486322012608304431128) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 1026937269984591936) (lf 3557187603) (lf 3557187603)) (node (lf 14295916693) (lf 6789095450437302304780) (lf 14295916693) (lf 14295916693)) (lf 3211543)) (node (node (lf 31338296188937) (lf 9371783744745506291740) (lf 31338296188937) (lf 31338296188937)) (node (lf 11511056563710617616408) (lf 9371981935014948159574) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2089183) (lf 7674737328758622568468) (lf 2089183) (lf 2089183)) (lf 3211583)) (node (node (lf 1269911) (lf 819754092523339828) (lf 1269911) (lf 1269911)) (node (lf 14161600707) (lf 1103496268921569316) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 7010591500505180471332) (lf 66527500755017) (lf 66527500755017)) (lf 3342697))) (node (node (node (lf 40133852209157) (lf 1144030862041055243) (lf 40133852209157) (lf 40133852209157)) (node (lf 90067113590792198824411146) (lf 9371927874227233570870) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 747672311913824264) (lf 121510062301325) (lf 121510062301325)) (lf 2007229)) (node (node (lf 83417800140907063963435012) (lf 954846689523990552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387139475112869924) (lf 1117019159478976576) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16577650887) (lf 7305739392490930634764) (lf 16577650887) (lf 16577650887)) (lf 3490077)) (node (node (lf 12416458905) (lf 8412634117704157593628) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 1103473177297993736) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876195) (lf 8191183113528157863958) (lf 1876195) (lf 1876195)) (lf 3293511)) (node (node (lf 1335331) (lf 963869282075672628) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 1103486374658949176) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69826438291535) (lf 828753597881057318) (lf 69826438291535) (lf 69826438291535)) (lf 3506553))) (node (node (node (lf 81000833945388945089052676) (lf 8412417942723020161048) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1144016568389795898) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 7305793433487435923464) (lf 7449862223) (lf 7449862223)) (lf 3162371)) (node (node (lf 7822230220957885309074) (lf 8486457120597125791768) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499191) (lf 1144034160575987784) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 7231799298206673846292) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 14698373275) (lf 7527082324569524437036) (lf 14698373275) (lf 14698373275)) (node (lf 35738356244535) (lf 1103464382010146836) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727093284) (lf 6789149501329412243482) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244369)) (node (node (lf 55528894275619) (lf 8043735278220454035508) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 1103503967784779846) (lf 47834058006599) (lf 47834058006599)) (node (lf 974899) (lf 7010591507102250238000) (lf 974899) (lf 974899)) (lf 1116976278524854279))))) (node (node (node (node (node (lf 155653) (lf 819740897712504843) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 8043744285419708792884) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 134705073422430) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023669) (lf 7231979461982978293816) (lf 2023669) (lf 2023669))) (node (node (lf 94568470126724) (lf 774702703623634968) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915728511117) (lf 9371900854828492554298) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513254010252492816) (lf 7674737322161552801800) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3260675)) (node (node (lf 47830433718291) (lf 9150566928849641881624) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104730989123407855654) (lf 1144050653250650184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245001371) (lf 7231817312605183361044) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 18143888236557) (lf 819749695013699628) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148527) (lf 1103483073708097556) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 882790196339834906) (lf 1892455) (lf 1892455)) (lf 3424597))) (node (node (node (lf 106663500726404) (lf 1026919677798285323) (lf 106663500726404) (lf 106663500726404)) (node (lf 56628540203047) (lf 8486340043499488362550) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 666607518621007880) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523817079) (lf 1071957873766760504) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957257) (lf 8412526029114077249560) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 136347495497792) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 7305577262904345001996) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 963870386017198226) (lf 9150395794262824747036) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1515577) (lf 8486529211176512684116) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 7231952420594004721684) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 121506572181645) (lf 1116987273641525292) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238511067168) (lf 1103473178908606496) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 135805726941351) (lf 882793494874718240) (lf 135805726941351) (lf 135805726941351)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 125351036977159) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 1144014369366540342) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 7010483398720960593928) (lf 44535388921925) (lf 44535388921925)) (lf 17114783927)) (node (node (lf 14161240211) (lf 9371783742546483036184) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 1026938369496236096) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 7010483400919983849484) (lf 52232641470535) (lf 52232641470535)) (lf 3408153)) (node (node (lf 10268893333) (lf 981870486714056732) (lf 10268893333) (lf 10268893333)) (node (lf 12416639129) (lf 9371981937213971415130) (lf 12416639129) (lf 12416639129)) (node (lf 1826977) (lf 7010483406417541988374) (lf 1826977) (lf 1826977)) (lf 3350935)) (node (node (lf 1827007) (lf 8043600170231632674868) (lf 1827007) (lf 1827007)) (node (lf 1613893) (lf 1103489671985922086) (lf 1613893) (lf 1613893)) (node (lf 1621361843598311496) (lf 7305766427282834440228) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3482023))) (node (node (node (lf 9740205143286557491204) (lf 1117018059967332363) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550758563) (lf 9372062982216054931510) (lf 12550758563) (lf 12550758563)) (node (lf 990904631520952460) (lf 7231952413996934955016) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523735103)) (node (node (lf 117110136283283) (lf 1143997876692123672) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 1035940071326974024) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711868629) (lf 7305766414088694906892) (lf 16711868629) (lf 16711868629)) (lf 3277089)) (node (node (lf 50031738724379) (lf 9150539909450900865052) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844155546) (lf 1103490769484300296) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504007331) (lf 7674728322658879438870) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 11476967587) (lf 1144013269854847028) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 134702523285560) (lf 117111747289221) (lf 117111747289221)) (node (lf 1958119) (lf 7305793449980110340134) (lf 1958119) (lf 1958119)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 1026906483658555403) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 9150566944242804670516) (lf 12148121765) (lf 12148121765)) (node (lf 127008023044291) (lf 5903588682303826657288) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023651) (lf 855785091249979448) (lf 2023651) (lf 2023651))) (node (node (lf 918828892453707908) (lf 8412490000317058220056) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 846773498580123788) (lf 9150566947541339553850) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107603027) (lf 936823496263729160) (lf 6107603027) (lf 6107603027)) (lf 3514795)) (node (node (lf 10256777027746147745798) (lf 9150620972045170425880) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107859607) (lf 9150548943038434689100) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 7010483405318030360596) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337)) (node (node (lf 1279039888305635348) (lf 9150422824656682041388) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732696719070832541742) (lf 134700107366420) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 61029942616103) (lf 6789149504627947126816) (lf 61029942616103) (lf 61029942616103)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 954863182198259723) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 954863182198341686) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532530700077023300) (lf 7010438362724686807048) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8523800679) (lf 7674737351848366751806) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 6863008534118911098904) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 981896874993221696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 666609717644263436) (lf 46734814781461) (lf 46734814781461)) (lf 3244303)) (node (node (lf 31337759301653) (lf 819740898920677404) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 9371981933915436531796) (lf 35737953558553) (lf 35737953558553)) (node (lf 1576312102422495310) (lf 7231979442191768993812) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3359035)) (node (node (lf 8117414157133615939724) (lf 9371900847131911159852) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 1103503965234642976) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 1071944679627227168) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539301))) (node (node (node (lf 13221666949) (lf 139646432968715) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275492) (lf 9150539923744552026166) (lf 101166882275492) (lf 101166882275492)) (node (lf 1495239061920104516) (lf 8191075019440519381000) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 9372063017957162926262)) (node (node (lf 29139004465171) (lf 963853888912883736) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824099) (lf 1026940568519524416) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672278) (lf 6789149493632830849036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195163)) (node (node (lf 88520954912905) (lf 1144000075715313692) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 9372063007504822370404) (lf 16711622809) (lf 16711622809)) (node (lf 122060556337312) (lf 6789149499130388987926) (lf 122060556337312) (lf 122060556337312)) (lf 3195205)) (node (node (lf 10625612834976674545680) (lf 9371765743541136310324) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 46734412161093) (lf 1103512761730449446) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040681643) (lf 6789194543922755797030) (lf 16040681643) (lf 16040681643)) (lf 3506547))) (node (node (node (lf 106507) (lf 6715317487938654404632) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 963872580610555962) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 8191183105831576469512) (lf 6376005711) (lf 6376005711)) (lf 140204243271902)) (node (node (lf 99516071190661) (lf 8412634115505134338072) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 1117009263874179144) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868569) (lf 882782499758440460) (lf 16711868569) (lf 16711868569)) (lf 3162407)) (node (node (lf 10404369013426299748362) (lf 9150566931048665137180) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12685107373) (lf 1103475376589717516) (lf 12685107373) (lf 12685107373)) (node (lf 57731139264581) (lf 8781541974282720559126) (lf 57731139264581) (lf 57731139264581)) (lf 3391821)) (node (node (lf 12013854883) (lf 1026919677798449204) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 1103490773510832196) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040730801) (lf 891803992664358950) (lf 16040730801) (lf 16040730801)) (lf 837753097467133963)))) (node (node (node (node (lf 548899) (lf 819749693805658123) (lf 548899) (lf 548899)) (node (lf 15369412773) (lf 9150620987438333214772) (lf 15369412773) (lf 15369412773)) (node (lf 15436792007) (lf 7674476113383164837896) (lf 15436792007) (lf 15436792007)) (node (lf 1859763) (lf 8191237175415384080440) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 6715425574329711493144) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 9371981919621785370682) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 5903624713299868942348) (lf 5839151123) (lf 5839151123)) (lf 3227913)) (node (node (lf 100615582834835) (lf 8486276978811053899804) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 9150611993433217990732) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853197) (lf 720657311219318804) (lf 14832853197) (lf 14832853197)) (lf 3391797)) (node (node (lf 88521223397525) (lf 954857684640202796) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325175) (lf 1103483073842315286) (lf 17114325175) (lf 17114325175)) (node (lf 56631493189671) (lf 7305739403486046912544) (lf 56631493189671) (lf 56631493189671)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 954865381221548043) (lf 4630618117) (lf 4630618117)) (node (lf 126456052375714) (lf 1035927976698970166) (lf 126456052375714) (lf 126456052375714)) (node (lf 99739700883462732043010058) (lf 8191029983444245594120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798647) (lf 7674737355146901635140) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 7896026202248525037592) (lf 5570224147) (lf 5570224147)) (node (lf 3691421747) (lf 1144026463994478656) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 7231799293808627335180) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195157)) (node (node (lf 18143619751945) (lf 9371765730346996776988) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023605) (lf 9150611998930776129622) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 7674728321559367811092) (lf 1827035) (lf 1827035)) (lf 3506491)) (node (node (lf 1319063) (lf 9150611975841031946284) (lf 1319063) (lf 1319063)) (node (lf 14161584323) (lf 1103486373316771876) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 747687705076613156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539303))) (node (node (node (lf 319495) (lf 963886874261880843) (lf 319495) (lf 319495)) (node (lf 101166882259080) (lf 9150548930943806783542) (lf 101166882259080) (lf 101166882259080)) (node (lf 112713566560397) (lf 7231871349203642138632) (lf 112713566560397) (lf 112713566560397)) (lf 16712130745)) (node (node (lf 46732801155093) (lf 1116976278525181976) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 1035953265466703936) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134423) (lf 6789194529629104635916) (lf 14430134423) (lf 14430134423)) (lf 3375389)) (node (node (lf 12416393365) (lf 1026906483658915868) (lf 12416393365) (lf 12416393365)) (node (lf 1414164371814629418) (lf 1103464381204840456) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6778806307) (lf 7231952421693516349462) (lf 6778806307) (lf 6778806307)) (lf 3211591)) (node (node (lf 1319069) (lf 98960878862388) (lf 1319069) (lf 1319069)) (node (lf 97926090784102505085681668) (lf 1103496269726875696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15973564586) (lf 7453313359374526644262) (lf 15973564586) (lf 15973564586)) (lf 3408249))) (node (node (node (lf 1155085) (lf 7822122132363240767512) (lf 1155085) (lf 1155085)) (node (lf 1351106279510409228) (lf 1116994970222854202) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 7305766411889671651336) (lf 7449731147) (lf 7449731147)) (lf 1040505)) (node (node (lf 117110136283269) (lf 7896161310237346398232) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 1117010363385823304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2039961) (lf 5903633724897170210836) (lf 2039961) (lf 2039961)) (lf 3309863)) (node (node (lf 120407060603027) (lf 9372062967922403770396) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992669) (lf 1103496267310956556) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727339044) (lf 7010483408616565243930) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539277)) (node (node (lf 8338730055520019054755) (lf 8412634130898297126964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 134703328591940) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1704112) (lf 6789194546121779052586) (lf 1704112) (lf 1704112)) (lf 954846689523597323)))) (node (node (node (node (lf 1597573) (lf 98960878764043) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 837769591081353270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 6789068426640514777096) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 8781541992974418231352) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 7527082313574408159256) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 117653516124224) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 6493920523659648335884) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 118209782161559) (lf 7822230220953321111580) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 9150548947436481200212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810589) (lf 7674593213570546450452) (lf 1810589) (lf 1810589)) (lf 3522869)) (node (node (lf 88521223348365) (lf 1035922479140831276) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 134700241584150) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214755541699262988326) (lf 7231979448788838760480) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 112155286831115) (lf 9463472261) (lf 9463472261)) (node (lf 12416589991) (lf 954863182198407222) (lf 12416589991) (lf 12416589991)) (node (lf 14698520779) (lf 6789095448238279049224) (lf 14698520779) (lf 14698520779)) (node (lf 16712130775) (lf 936857581124190278) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 9150404799263056248856) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 1035944469373550656) (lf 3959873587) (lf 3959873587)) (node (lf 14832803989) (lf 7010456379322219577356) (lf 14832803989) (lf 14832803989)) (lf 3227927)) (node (node (lf 10330428900450345598996) (lf 85766739329052) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11511308769138242404376) (lf 9372062999808240975958) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 140202699612375) (lf 891794097059708948) (lf 140202699612375) (lf 140202699612375)) (lf 3244351)) (node (node (lf 1564827) (lf 819754093060210740) (lf 1564827) (lf 1564827)) (node (lf 15235342531) (lf 1103503965503078436) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 7305739405685070168100) (lf 66527500738633) (lf 66527500738633)) (lf 3162479))) (node (node (node (lf 40133852274697) (lf 1117010363385823243) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994466657705893576714) (lf 9150611981338590085174) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793800333) (lf 8781397851398063046664) (lf 121509793800333) (lf 121509793800333)) (lf 1810621)) (node (node (lf 83418980732527781374738436) (lf 963853888912949272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387139475112869908) (lf 1144040757645852736) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430036119) (lf 7453313345080875483148) (lf 14430036119) (lf 14430036119)) (lf 3522845)) (node (node (lf 12416393353) (lf 9150503880653881835548) (lf 12416393353) (lf 12416393353)) (node (lf 103916399648939) (lf 1103475376321282056) (lf 103916399648939) (lf 103916399648939)) (node (lf 15369789635) (lf 828744801788035094) (lf 15369789635) (lf 15369789635)) (lf 3342663)) (node (node (lf 2617548835) (lf 981883680853590068) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1103489673193881656) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438291503) (lf 8781478932684030279718) (lf 69826438291503) (lf 69826438291503)) (lf 3539321))) (node (node (node (lf 81000834017446539126980612) (lf 8486204919017992585240) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 7822338323837052616762) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 7453367386077380771848) (lf 1712209) (lf 1712209)) (lf 3187075)) (node (node (lf 7822230218758660702340) (lf 9150539907251877609496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 1117018059967332424) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297154224275530) (lf 7674521155976508391444) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244331)) (node (node (lf 120409073868947) (lf 9150395803058917769260) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 1103469879568367636) (lf 69823350956091) (lf 69823350956091)) (node (lf 134155788370116) (lf 7674674281662374150170) (lf 134155788370116) (lf 134155788370116)) (lf 3260753)) (node (node (lf 29140078338053) (lf 8412670159695316156468) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630151028807) (lf 134703462809670) (lf 56630151028807) (lf 56630151028807)) (node (lf 811091) (lf 7305739412282139934768) (lf 811091) (lf 811091)) (lf 1116976278524854283))))) (node (node (node (node (node (lf 286725) (lf 85766202163211) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 8412679166894570913844) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 134706147213416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007267) (lf 7305766438277950718008) (lf 2007267) (lf 2007267))) (node (node (lf 112160656171140) (lf 7822194189957278826520) (lf 112160656171140) (lf 112160656171140)) (node (lf 103915460010125) (lf 8043744288718243676218) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712333) (lf 891787499989942280) (lf 1712333) (lf 1712333)) (lf 3293443)) (node (node (lf 47832447000599) (lf 9371927857734559154200) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 8412670172889455689804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999920078253867210) (lf 7305604288900155785236) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522861)) (node (node (lf 15944730714125) (lf 9150404810258172526636) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 1103486372243030036) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616163) (lf 7674737332057157451802) (lf 61029942616163) (lf 61029942616163)) (lf 3473749))) (node (node (node (lf 1089541) (lf 1116991671687872523) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 9150422830154240180278) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 5903633718300100444168) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147495) (lf 7305793463174249873470) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 8486313005409049673752) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 139646433034304) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 7453151215494289850380) (lf 14698569875) (lf 14698569875)) (lf 3326221)) (node (node (lf 1253401) (lf 9371756723147742019612) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 9150611997831264501844) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232909938767) (lf 7305739396888977145876) (lf 52232909938767) (lf 52232909938767)) (lf 3178809)) (node (node (lf 6936696433977169445004) (lf 7822338316140471222316) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1103475377931894816) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 7674737335355692335136) (lf 131407143297191) (lf 131407143297191)) (lf 3424613))) (node (node (node (lf 11074117765) (lf 125351036977163) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 7822338321638029361206) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 7231844327605877866504) (lf 44535388921869) (lf 44535388921869)) (lf 16577781975)) (node (node (lf 7748434236364146507923) (lf 83567716073496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1035945568885194816) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470487) (lf 7231844329804901122060) (lf 52232641470487) (lf 52232641470487)) (lf 3490073)) (node (node (lf 10805780631) (lf 1026906483658850332) (lf 10805780631) (lf 10805780631)) (node (lf 16711622839) (lf 9372063002007264231514) (lf 16711622839) (lf 16711622839)) (node (lf 1810641) (lf 7674566193072293806102) (lf 1810641) (lf 1810641)) (lf 3522881)) (node (node (lf 999903581619568790) (lf 8412535051706494795828) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 46734143692867) (lf 1103490771497566246) (lf 46734143692867) (lf 46734143692867)) (node (lf 1621361843598295112) (lf 891802893152731172) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3359091))) (node (node (node (lf 9740205143287027277830) (lf 1144050653250650119) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102266125508770) (lf 102259413745722) (lf 102266125508770) (lf 102266125508770)) (node (lf 990906280989720716) (lf 7305739390291907379208) (lf 990906280989720716) (lf 990906280989720716)) (lf 8523604031)) (node (node (lf 86321931657349) (lf 7822338305145354944536) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996995749) (lf 1117004865827602504) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430150809) (lf 855760901994168332) (lf 14430150809) (lf 14430150809)) (lf 3326241)) (node (node (lf 10404224881745549475850) (lf 9371900838335818137628) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 846779546229620890) (lf 1103496267042521096) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859779) (lf 882787997316579350) (lf 1859779) (lf 1859779)) (lf 3195211)) (node (node (lf 12013838499) (lf 918833285130944564) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1103512762938409016) (lf 125907840311429) (lf 125907840311429)) (node (lf 2089199) (lf 7674728331454972461094) (lf 2089199) (lf 2089199)) (lf 702645106632753163)))) (node (node (node (node (lf 548875) (lf 1116978477548142603) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 9371927873127721943092) (lf 11611185285) (lf 11611185285)) (node (lf 14362927298) (lf 7231754255613330292744) (lf 14362927298) (lf 14362927298)) (node (lf 2023635) (lf 7305793459875714990136) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 8486276976612030644248) (lf 385041) (lf 385041)) (node (lf 846773498580074636) (lf 9150611983537613340730) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5704933443) (lf 1071931485487693832) (lf 5704933443) (lf 5704933443)) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 9371981900930087698456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 8412697194487219961932) (lf 135802102669463) (lf 135802102669463)) (node (lf 999919527894007962) (lf 7231844334202947633172) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260721)) (node (node (lf 1279039888305635340) (lf 9371783753541599313964) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325111) (lf 1103469879702585366) (lf 12819325111) (lf 12819325111)) (node (lf 65427989127207) (lf 747685506053357600) (lf 65427989127207) (lf 65427989127207)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 981884780365135883) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 963870381587300406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532526851584983048) (lf 7231799291609604079624) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8523800663) (lf 891817186803892286) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 819738699360550936) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381430800) (lf 1026932871938015296) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647172) (lf 8781316788803793485836) (lf 186922681647172) (lf 186922681647172)) (lf 3260687)) (node (node (lf 18143619768329) (lf 7822239228152575868956) (lf 18143619768329) (lf 18143619768329)) (node (lf 66524816023607) (lf 9372062998708729348180) (lf 66524816023607) (lf 66524816023607)) (node (lf 1576329145188302926) (lf 7305766418486741418004) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3391803)) (node (node (lf 8117414155484147122316) (lf 9150548925446248644652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97322144410151951708749891) (lf 134700912672800) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1071983720075411622) (lf 6789149506826970382372) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359079))) (node (node (node (lf 13221798021) (lf 125351037042699) (lf 13221798021) (lf 13221798021)) (node (lf 96768164659336) (lf 9371900852629469298742) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495237412451287052) (lf 720650714149552136) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2039929)) (node (node (lf 46732801122323) (lf 981868287690801176) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 1035947767908483136) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 6789167508031340363788) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244315)) (node (node (lf 10805780629) (lf 918820090991411228) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424628740248) (lf 9372063008604333998182) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1859683) (lf 7305658333195195957270) (lf 1859683) (lf 1859683)) (lf 3227973)) (node (node (lf 1297054836503805968) (lf 837768491032854580) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55530505183301) (lf 1103496269324222506) (lf 55530505183301) (lf 55530505183301)) (node (lf 15235375275) (lf 7010591501604692099110) (lf 15235375275) (lf 15235375275)) (lf 3539315))) (node (node (node (lf 221195) (lf 702645109048705048) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 981886979388473402) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 828737105206640648) (lf 7449747535) (lf 7449747535)) (lf 140204243271870)) (node (node (lf 117110136316053) (lf 8486421091800106762264) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 1144030862041055304) (lf 103915996881045) (lf 103915996881045)) (node (lf 2040021) (lf 7674737324360576057356) (lf 2040021) (lf 2040021)) (lf 3211559)) (node (node (lf 10537361555) (lf 8486529180390187106332) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 1103483073171226636) (lf 12685107357) (lf 12685107357)) (node (lf 55531981545509) (lf 7674755344256643710998) (lf 55531981545509) (lf 55531981545509)) (lf 3440973)) (node (node (lf 15235080355) (lf 1116991671688036404) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 1103492972534120516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1949904) (lf 936839988938145830) (lf 1949904) (lf 1949904)) (lf 83567178874887)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94562295316491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 9371981916323250487348) (lf 15369281669) (lf 15369281669)) (node (lf 126458200121538) (lf 5534689829625983565832) (lf 126458200121538) (lf 126458200121538)) (node (lf 1728691) (lf 882806689014251576) (lf 1728691) (lf 1728691))) (node (node (lf 9961593105863934033926) (lf 6862999526919656341528) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 7449485359) (lf 9372062984415078187066) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 6051198665889813790732) (lf 14430150867) (lf 14430150867)) (lf 3260681)) (node (node (lf 118207768879251) (lf 6715425576528734748700) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 9150621000632472748108) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 6789140490831622602772) (lf 14832853149) (lf 14832853149)) (lf 3424565)) (node (node (lf 88521223397517) (lf 963864884029161516) (lf 88521223397517) (lf 88521223397517)) (node (lf 139650796044470) (lf 1103486372377247766) (lf 139650796044470) (lf 139650796044470)) (node (lf 61029808136231) (lf 7674674284960909033504) (lf 61029808136231) (lf 61029808136231)) (lf 3473755))) (node (node (node (lf 2483200005) (lf 981886979388424203) (lf 2483200005) (lf 2483200005)) (node (lf 11879637157) (lf 1116992771199598646) (lf 11879637157) (lf 11879637157)) (node (lf 12175202411205714526218) (lf 675614717875765256) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7986667575) (lf 891820485338775620) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 8043600154838469885976) (lf 3422773267) (lf 3422773267)) (node (lf 3959857203) (lf 963886874261880896) (lf 3959857203) (lf 3959857203)) (node (lf 186922681532436) (lf 7453160222693544607756) (lf 186922681532436) (lf 186922681532436)) (lf 3227925)) (node (node (lf 31338296188949) (lf 837755296893321244) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524279119897) (lf 9371972927815693402198) (lf 66524279119897) (lf 66524279119897)) (node (lf 17114587351) (lf 8191237155624174780436) (lf 17114587351) (lf 17114587351)) (lf 3522875)) (node (node (lf 1564833) (lf 9150620983040286703660) (lf 1564833) (lf 1564833)) (node (lf 15235326147) (lf 1103489671851704356) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 6789167521225479897124) (lf 66527500755045) (lf 66527500755045)) (lf 3228009))) (node (node (node (lf 581639) (lf 981901273039798283) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 9371909859828724056118) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 7305658325498614562824) (lf 121509793849485) (lf 121509793849485)) (lf 136905708437688)) (node (node (lf 46732801187861) (lf 1143997876692058136) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579221) (lf 1117018059967332416) (lf 31339638579221) (lf 31339638579221)) (node (lf 14967038151) (lf 7010591487311040937996) (lf 14967038151) (lf 14967038151)) (lf 3391773)) (node (node (lf 101715631349897) (lf 1116978477548503068) (lf 101715631349897) (lf 101715631349897)) (node (lf 1414164371814629402) (lf 1103469878763061256) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024035) (lf 7305739397988488773654) (lf 6913024035) (lf 6913024035)) (lf 3227975)) (node (node (lf 1319065) (lf 918833285130879028) (lf 1319065) (lf 1319065)) (node (lf 97926681079912863791333380) (lf 1103503966308384816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15168258218) (lf 7674674288259443916838) (lf 15168258218) (lf 15168258218)) (lf 3424633))) (node (node (node (lf 42334217805837) (lf 7895909108658213191704) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 1144016568389730362) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 7674701293364533772296) (lf 6375989319) (lf 6375989319)) (lf 1040449)) (node (node (lf 6641530511650192507012) (lf 8043735262827291246616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 1144031961552699464) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136353804877976) (lf 6789077440436839301140) (lf 136353804877976) (lf 136353804877976)) (lf 3326247)) (node (node (lf 120409073885339) (lf 810742495222071340) (lf 120409073885339) (lf 120409073885339)) (node (lf 851282596235411612) (lf 1103503963892465676) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 13134550210374361710628) (lf 7231844337501482516506) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3178833)) (node (node (lf 1351717) (lf 9150503893848021368884) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1103512763743715396) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 7010591503803715354666) (lf 974947) (lf 974947)) (lf 963853888912556043)))) (node (node (node (node (lf 1335443) (lf 954862082686615563) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 7822257256844736544822) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 7010429355525432049672) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007253) (lf 7674755362948341383224) (lf 2007253) (lf 2007253))) (node (node (lf 5435957261) (lf 7822230218754297856024) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 119852807815232) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 6789068428839538032652) (lf 14698602707) (lf 14698602707)) (lf 3195149)) (node (node (lf 12282159251) (lf 8043591149838238384156) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 9371909876321398472788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 6789194534027151147028) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 121506840682645) (lf 1116987273641459756) (lf 121506840682645) (lf 121506840682645)) (node (lf 35737953509409) (lf 1103489671180615706) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407143526599) (lf 7305766425083811184672) (lf 131407143526599) (lf 131407143526599)) (lf 3342687))) (node (node (node (lf 10000343173) (lf 116553870213131) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 963870381587365942) (lf 11879637129) (lf 11879637129)) (node (lf 14698504387) (lf 7305604282303086018568) (lf 14698504387) (lf 14698504387)) (node (lf 16712130743) (lf 999907975907491910) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 9371765728147973521432) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 1117009263874179136) (lf 12282405043) (lf 12282405043)) (node (lf 14295802005) (lf 7231817308207136849932) (lf 14295802005) (lf 14295802005)) (lf 3277079)) (node (node (lf 10330428896601853558792) (lf 918820090991345692) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416639157) (lf 9150612001129799385178) (lf 12416639157) (lf 12416639157)) (node (lf 17114587355) (lf 7674755343157132083220) (lf 17114587355) (lf 17114587355)) (lf 3277119)) (node (node (lf 1826971) (lf 7527091336166825705524) (lf 1826971) (lf 1826971)) (node (lf 14161633475) (lf 134701181108260) (lf 14161633475) (lf 14161633475)) (node (lf 1621361843598311524) (lf 7674674287159932289060) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 1144031961552699403) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 9371972910223507357750) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989769924) (lf 7305676339897124077576) (lf 990906280989769924) (lf 990906280989769924)) (lf 16376365244)) (node (node (lf 86321931657363) (lf 981868287690866712) (lf 86321931657363) (lf 86321931657363)) (node (lf 11363446580124630417428) (lf 1144050653250650176) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16577650839) (lf 7674674273965792755724) (lf 16577650839) (lf 16577650839)) (lf 3178785)) (node (node (lf 6789122479188201341064) (lf 8043735265026314502172) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399583387) (lf 1103478674856214536) (lf 103916399583387) (lf 103916399583387)) (node (lf 15369789603) (lf 7231979443291280621590) (lf 15369789603) (lf 15369789603)) (lf 3408201)) (node (node (lf 2885984291) (lf 1026919677798383668) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1103490772705525816) (lf 125907840311491) (lf 125907840311491)) (node (lf 1648378493358686254) (lf 7231979452087373643814) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 9150287705672744402968) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 8412634134196832010298) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 7674728314962298044424) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 9371900836136794882072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638441930775) (lf 1144039658134208584) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224275482) (lf 675621314945531924) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309867)) (node (node (lf 981886983818403986) (lf 9371756731943835041836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738356211759) (lf 1103472078591655956) (lf 35738356211759) (lf 35738356211759)) (node (lf 134155788370084) (lf 7231979445490303877146) (lf 134155788370084) (lf 134155788370084)) (lf 3342673)) (node (node (lf 55528894341157) (lf 8486457135990288580660) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 1103512763877933126) (lf 56630687899719) (lf 56630687899719)) (node (lf 811059) (lf 7674674293757002055728) (lf 811059) (lf 811059)) (lf 1143997876691730443))))) (node (node (node (node (node (lf 548869) (lf 954848888546885643) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 9150548929844295155764) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 5460866824533992112136) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007251) (lf 7674701319752812838968) (lf 2007251) (lf 2007251))) (node (node (lf 112161729912964) (lf 7895981166252251250712) (lf 112161729912964) (lf 112161729912964)) (node (lf 846773498580123812) (lf 9150548933142830039098) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1728595) (lf 8781541966586139164680) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 47832446984211) (lf 9150611964845915668504) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104703966975552176150) (lf 8486457149184428113996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999920078253867162) (lf 6051252713483388846100) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178801)) (node (node (lf 18143888187405) (lf 9371765739143089799212) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893935570990) (lf 1103489670777962516) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 57731273482279) (lf 891797395594592282) (lf 57731273482279) (lf 57731273482279)) (lf 3490133))) (node (node (node (lf 872488965) (lf 1144013269854748683) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 100060390490166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 6272568599774962565128) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147479) (lf 7674728344649111994430) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436088337) (lf 9150395792063801491480) (lf 5436088337) (lf 5436088337)) (node (lf 1369129474381430828) (lf 954875276826345536) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8043744303020015894674) (lf 7674512144379207122956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162383)) (node (node (lf 18143619768341) (lf 6863008536317934354460) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813337) (lf 9371972926716181774420) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825364451415) (lf 7674674278363839266836) (lf 69825364451415) (lf 69825364451415)) (lf 3227961)) (node (node (lf 8117288054694580748428) (lf 9150503889449974857772) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 1103489671583268896) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 891800694129475616) (lf 135805189808295) (lf 135805189808295)) (lf 3457381))) (node (node (node (lf 13221601413) (lf 136347495432203) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 9150503894947532996662) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 7305631303900850290696) (lf 42336231399437) (lf 42336231399437)) (lf 16577781943)) (node (node (lf 1220629) (lf 918817891968090136) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1117010363385823296) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 7305631306099873546252) (lf 52232641372183) (lf 52232641372183)) (lf 3522841)) (node (node (lf 10268893321) (lf 1035913683047809052) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 9150621013826612281444) (lf 12416622745) (lf 12416622745)) (node (lf 1810593) (lf 8191075027137100775446) (lf 1810593) (lf 1810593)) (lf 3547567)) (node (node (lf 1318945) (lf 8486322028001467220020) (lf 1318945) (lf 1318945)) (node (lf 55530236715075) (lf 1103496269055787046) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040878283) (lf 936838889426518052) (lf 16040878283) (lf 16040878283)) (lf 3391859))) (node (node (node (lf 10268778629) (lf 1144050653250650123) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 918836583665762362) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 7453313342881852227592) (lf 5436465227) (lf 5436465227)) (lf 69826438225983)) (node (node (lf 99516339658901) (lf 7896125281440327368728) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996995733) (lf 1144026463994478664) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040023) (lf 7305793435686459179020) (lf 2040023) (lf 2040023)) (lf 3195173)) (node (node (lf 10404368996933625331722) (lf 8043744272225569259548) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 855786745484361882) (lf 134699302060040) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859747) (lf 7674737329858134196246) (lf 1859747) (lf 1859747)) (lf 3244363)) (node (node (lf 15235063971) (lf 954862082686779444) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1103489673596534846) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718439) (lf 7674737338654227218470) (lf 17114718439) (lf 17114718439)) (lf 774702701744422923)))) (node (node (node (node (lf 286739) (lf 1144000075715018763) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 9150611980239078457396) (lf 15369347237) (lf 15369347237)) (node (lf 15436669122) (lf 7305541231908302716936) (lf 15436669122) (lf 15436669122)) (node (lf 2023603) (lf 7453367412465659838520) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 9150359763266782461976) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 9371972912422530613306) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 5534689831825006821388) (lf 6107619411) (lf 6107619411)) (lf 3178761)) (node (node (lf 10256777044238889312262) (lf 9372062965723380514840) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015642841239) (lf 9150566957436944203852) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810651) (lf 7305631310497920057364) (lf 1810651) (lf 1810651)) (lf 3309873)) (node (node (lf 1279038238836817932) (lf 94562832351276) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866551) (lf 1103472078725873686) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731273252903) (lf 7305703374689027883040) (lf 57731273252903) (lf 57731273252903)) (lf 3490135))) (node (node (node (lf 1409392645) (lf 1026920777309929483) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 981884780365217846) (lf 12282290339) (lf 12282290339)) (node (lf 12101532530700077023240) (lf 7305586267904576503816) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8523800631) (lf 936853183077679166) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 819738699897421848) (lf 1812111379) (lf 1812111379)) (node (lf 1369129474381414416) (lf 1035940071326974016) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 186922681647124) (lf 6789077436038792790028) (lf 186922681647124) (lf 186922681647124)) (lf 3293455)) (node (node (lf 31338296188951) (lf 8043600157037493141532) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524279136281) (lf 9150566962934502342742) (lf 66524279136281) (lf 66524279136281)) (node (lf 14967070935) (lf 855765300040679444) (lf 14967070935) (lf 14967070935)) (lf 3440955)) (node (node (lf 8117414157133615890572) (lf 9150566939844758159404) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277955) (lf 1103478676735262756) (lf 13356277955) (lf 13356277955)) (node (lf 1108012517094375590) (lf 7231871364596804927524) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408231))) (node (node (node (lf 73735) (lf 136347495497739) (lf 73735) (lf 73735)) (node (lf 101166211170440) (lf 8043744286519220420662) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724082885) (lf 6125057697579801018376) (lf 114912724082885) (lf 114912724082885)) (lf 8121032761)) (node (node (lf 29139004497941) (lf 1026904284635594776) (lf 29139004497941) (lf 29139004497941)) (node (lf 6863008549520194945170) (lf 1117012562409111616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038389123694614) (lf 7231889365801174908940) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3277083)) (node (node (lf 101715094446217) (lf 954848888547246108) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 1103458883646619656) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 747680008495218710) (lf 6913040483) (lf 6913040483)) (lf 3342661)) (node (node (lf 1297071879269580816) (lf 9150422829054728552500) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 55531042054213) (lf 1103483075587145776) (lf 55531042054213) (lf 55531042054213)) (node (lf 15973761226) (lf 7231952430489609371686) (lf 15973761226) (lf 15973761226)) (lf 3252619))) (node (node (node (lf 352267) (lf 702645109585575960) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1026922976333267002) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 8781478916191355863048) (lf 5302214727) (lf 5302214727)) (lf 140204243140798)) (node (node (lf 117108525670533) (lf 9150503878454858579992) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 1026938369496236104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1745049) (lf 891789699013197836) (lf 1745049) (lf 1745049)) (lf 3227943)) (node (node (lf 12550643867) (lf 9150611967044938924060) (lf 12550643867) (lf 12550643867)) (node (lf 12685058221) (lf 1103489670241091596) (lf 12685058221) (lf 12685058221)) (node (lf 57731139018789) (lf 936831192845123606) (lf 57731139018789) (lf 57731139018789)) (lf 3457357)) (node (node (lf 12013887651) (lf 1144013269854912564) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 1103496271069052996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1949872) (lf 999890383721447462) (lf 1949872) (lf 1949872)) (lf 83567178874891)))) (node (node (node (node (lf 1204357) (lf 1116987273641295883) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 9372062981116543303732) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 5682263782215928414216) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108019663920054450) (lf 7674737348549831868472) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1140957193) (lf 810731500105793560) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 112155286896704) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 6124985642184786214924) (lf 14698586323) (lf 14698586323)) (lf 3293449)) (node (node (lf 12282175639) (lf 810733699129049116) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 9372062994310682837068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810645) (lf 7674584206371291693076) (lf 1810645) (lf 1810645)) (lf 3473717)) (node (node (lf 103914386186389) (lf 981879282807078956) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356228145) (lf 1103489670912180246) (lf 35738356228145) (lf 35738356228145)) (node (lf 108203214782563847118798918) (lf 8191183119025716002848) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 1116994970222805003) (lf 4630683653) (lf 4630683653)) (node (lf 12416508069) (lf 1144014369366474806) (lf 12416508069) (lf 12416508069)) (node (lf 12175256455500754599946) (lf 5903651732698609958920) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114800375) (lf 8781541999571487998020) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 8412535036313332006936) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 981901273039798336) (lf 3557187619) (lf 3557187619)) (node (lf 14295916741) (lf 7674521151578461880332) (lf 14295916741) (lf 14295916741)) (lf 3162391)) (node (node (lf 31337759285257) (lf 9150422815860589019164) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 9150621006130030886998) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 882786897804951572) (lf 1827031) (lf 1827031)) (lf 3162431)) (node (node (lf 1826977) (lf 9372062976718496792620) (lf 1826977) (lf 1826977)) (node (lf 13624729795) (lf 1103490771363348516) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 6789194542823244169252) (lf 57731273498697) (lf 57731273498697)) (lf 3309929))) (node (node (node (lf 1122313) (lf 1117009263874179083) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 9150566945342316298294) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 7674593206973476683784) (lf 114912724033677) (lf 114912724033677)) (lf 2007261)) (node (node (lf 46732801122309) (lf 918817891968155672) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339638464533) (lf 1144039658134208576) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038103) (lf 7231952416195958210572) (lf 14967038103) (lf 14967038103)) (lf 3440925)) (node (node (lf 10805780617) (lf 1144000075715379228) (lf 10805780617) (lf 10805780617)) (node (lf 1414162721943142426) (lf 1103472077786349576) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 7674674279463350894614) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 10805813401) (lf 954862082686713908) (lf 10805813401) (lf 10805813401)) (node (lf 97926681115941660810297348) (lf 134701986414640) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 8191183122324250886182) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 80999653353768227677749252) (lf 8043483061248158040088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 1116994970222919738) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 855758702970912776) (lf 7449731143) (lf 7449731143)) (lf 991297)) (node (node (lf 7822122132367603810436) (lf 8412670144302153367576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424645268) (lf 1117012562409111624) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1794139) (lf 7010438369321756573716) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 14698111123) (lf 810742495758942252) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 134699570495500) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 7305631313796454940698) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211601)) (node (node (lf 29140078338083) (lf 9371864822732938641460) (lf 29140078338083) (lf 29140078338083)) (node (lf 47833655337027) (lf 1103496271203270726) (lf 47833655337027) (lf 47833655337027)) (node (lf 974931) (lf 855777394668585002) (lf 974931) (lf 974931)) (lf 1026904284635267083)))) (node (node (node (node (lf 1597587) (lf 963869282075574283) (lf 1597587) (lf 1597587)) (node (lf 30239724199971) (lf 7896044233139708969014) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453641) (lf 7305577260705321746440) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007221) (lf 8191291218610912624696) (lf 2007221) (lf 2007221))) (node (node (lf 2214731785) (lf 7896017195049270280216) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 125351037042752) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 7010429357724455305228) (lf 14430134467) (lf 14430134467)) (lf 3244301)) (node (node (lf 118209782145171) (lf 8412526031313100505116) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 9150566961834990714964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 7674638249566820237332) (lf 14832803997) (lf 14832803997)) (lf 3408183)) (node (node (lf 121506840682637) (lf 1144008871808335916) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543137) (lf 134700510019610) (lf 4362543137) (lf 4362543137)) (node (lf 127008828350631) (lf 7305793446681575456800) (lf 127008828350631) (lf 127008828350631)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 117653516058635) (lf 11074084997) (lf 11074084997)) (node (lf 12416508041) (lf 1026920777310076982) (lf 12416508041) (lf 12416508041)) (node (lf 119860459299010) (lf 693629116385280008) (lf 119860459299010) (lf 119860459299010)) (node (lf 17114783975) (lf 8781650087062056714310) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 837753097870065688) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 1144030862041055296) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 7305604284502109274124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293463)) (node (node (lf 10330428900450345598984) (lf 954848888547180572) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101717107974297) (lf 9371972930014716657754) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 936830093333495828) (lf 1827037) (lf 1827037)) (lf 3309887)) (node (node (lf 1564823) (lf 7822239241346715402292) (lf 1564823) (lf 1564823)) (node (lf 15235375299) (lf 1103483074916057126) (lf 15235375299) (lf 15235375299)) (node (lf 1621353597059760200) (lf 828752498369429540) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3309935))) (node (node (node (lf 79791760533807327459983364) (lf 1117012562409111563) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234467) (lf 9150620988537844842550) (lf 11611234467) (lf 11611234467)) (node (lf 936861435992506508) (lf 765686710423339016) (lf 936861435992506508) (lf 936861435992506508)) (lf 2089087)) (node (node (lf 99516071190675) (lf 1026904284635660312) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387137825643986964) (lf 963882476215304264) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 828739304229896204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211553)) (node (node (lf 1269787) (lf 8412670146501176623132) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 1103483072902791176) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1892579) (lf 7305793441184017317910) (lf 1892579) (lf 1892579)) (lf 3457353)) (node (node (lf 2886000675) (lf 1035926877187342388) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 1103496270263746616) (lf 125908377182403) (lf 125908377182403)) (node (lf 1648386740299874350) (lf 7305766428382346068006) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3219847))) (node (node (node (lf 112710479093893) (lf 9371648634557661675544) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460059277) (lf 9150503897146556252218) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396576851988690042896) (lf 882780300735184904) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227907)) (node (node (lf 7822230220957885309060) (lf 9150548914451132366872) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772698647) (lf 1117019159478976584) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558295504352788506) (lf 6789095454835348815892) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375405)) (node (node (lf 1286173) (lf 6863008545114027376684) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 1103473178103300116) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099004218327990436) (lf 7305793443383040573466) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375445)) (node (node (lf 55528894275589) (lf 9150539922645040398388) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687883331) (lf 134703731245130) (lf 56630687883331) (lf 56630687883331)) (node (lf 679987) (lf 7305766433879904206896) (lf 679987) (lf 679987)) (lf 774704900767711243))))))
set_option maxRecDepth 524288 in
private def p27914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8e3de86e28cfb1f7c33e474b8fbe1d2a373c7df0dcd18063e686008e931f2c30046858f8a18021d6c7490759005634280148d071a0c00a467f8cfe005233ec67d002919e633c80149e0b027c0278f049d77014c75d4f898162042602881089e67011c7994ea386d23a8a73fc0491cfd15f630d857c85e7187c17942f58c3e0bd22bdc61b0af5160630d85808aff186c2bf44bf8c3a12fa178c61f05e10bde30f82f685df187c17741e78c3e079a7c3c3b708193e160208e68850b0a1432e46f78dee096a782cf0500b9059603680af030205927c1c56500453e0613887038e2e069e3e18702834b069c32d81a485570a4c05282aa9e373c6c0e54f7f8a32117278fc05306023c7a155c39b05551dd63ba84809dbf149c2928edf07153df62f286709e6f3bb439fc79b0e7d1bbe14e80530dde3cda7bdc29101423c660988ecd85fe3b323b4c7430ed11b263ee86c88de7005478c86f29ef3007c1f84f778226031237cc6f904b93dd60208068844f014c1134f7389aa1032356c39b1d71025635680949ee313a40344f6f89aa104a7b6c3af1ed7136c2064f6980a60c047714927924e0dfc49a46ef8dde1cea7b3c04f1d6d3d963a8868e9ec70e5c1564f618b2e1ebe3e387ae9dc73b8c04a4ebb852e3aea7afc7530ecb1f7c3b246a7809e025435387dd0d1e01840028ebc9ebb110423f4ee5812a3b940854f5b8a8217ca7acc42508f93d5e24285f29e9f01b47a74f55873624ea7a9c4c11e053d461808ecc9e9f02c41808f029e9b009c03d46af812a1abc3cd87bf0bc13d2e776870f8f361c3c15646b18d6202527a4c4c108193d1e333838a9e8b025435387dd0d1e01827a1c04f025a042a7a0c1b50386152a79fc6930ef13cf6210867b809e19ea79dc41f09053ce6333839b09f22b4275ecebd044d3b7e76f80948f8f1f843e386008d6f1adc3ee86dd039d3cbe0278f2e9e6f0d441c34f358d261c2a799c45701093cc61d7840c80cb013c0324f2f80560172796c5a508253cae027802d084e017a794c39b05593b360278eed0f361bcc112800f000a3b32776c04f0d2e1afc7764ee39dc608aa793c5eb0a953c960bf81cc9dbf1ab439ec7bd0e791aa600a80950d5219f23a6c7cf0e991d6e3a1875a9d5b3ab47884ed39dbe0252730c351012a3b4c0b246b3812a120c73086a681b300a4027809f0302017c35980d89e4719dc5374f059e0a072a790c6930d3d3c7e058810884b30d4412c4f1d836206ba396c7e10e593c6e35d86e09d5f0ad475746fd8efa1d0c35246a38dfa1e6c3514efb85023bea78cc79b0d091f563eb87d49e2f1abc04a47818fc21e0278ac2b505b539e615a83548def1bdc73c82a48ddf1f3c3778eba9e2712142f84f11856a0b62787c12500d13c3622b80868d671acc3ef86909e1706fc18e46f9812a1aa437c4f098cee267a783c7cf0ddd3c1637086938f9e1a4a781c051012a3b940884f01852a0ab2395c7e30e5539ce01e8e728d3b1f7c34e4eff8d4e025277ec5731d83180476087a09df701140414ef9807601a2771cee30ddd3bc60298ef09dbf1a9c3ee869a92db026c13782a8922700ec0414755922624840fe896c8d5700ec01e81ac8d131d6c04a86890d611a0635580948cf7025435386ab0cf61a0434787551dbe018277bc095080a1aac77ac7cf0ea93bce379879b0eb13bc60ef82269ddf0254353867b0e0e0aa2776c05d00060422775c69d0fbe1c22774cee501293b8677080948d771f3c35d4ee7814a0e7475c4ee58d763b8e3e786aa9dc31ab473781088d0f1a1c3874edf800e101276ec19b1d693b6e3ee86b69d930144015809f025a3ade02e80951d6e1a3a367c7bd0d9d1bae76486ea9db30e741524ed78fba1baa365c7df0d951d463ee87509dab0254353867b0eea11f2769c6cb0d531f7c3544ed1812a1a9c33d8ecf8dba073235ec6bd0f7a1bc2766c10900ba3b2e35b8ec98fba1a3a763c6df1d8b1f7c3594ec3807639a2760c7e30f893afe34386f29d7b1bcc04a86870d5d3aee0ef82249d730a9404a87071d6f1f743534eb58086020a391c5e70cd91a3634687229d4b3a9439541eb83d607b430b4eb382360c72758c16303153abe16d8ead8fa61c4e3f087129d53187c7544eab8c620ff42644ea9857a0bc2753c1e500451c763f1871c9d4b1f8c3884ea38c3a0afc07682f09d43122c2574e9f820a0c123e4c7c90c013a7636b87838fae1e0a3c8c7910fc61b4a74dc6370cd91b1631b86558c321952345c68b0d893a663bf8e978fc61e4274ac6010f261f5c3e44e9389923a463bf878b8fc61e2a747c2db1d1b1c643458787095d3a2e36b87158fae1c52744c10509953a1e289843b08b93a1624484ac9d07005c00f83ea9d03078c13d82649cff0ba405d80f49cfb0edc21f4e7b85521bac73cc7dd0e0d39de1b583648e6f1f7439b4e75881e19142064e73829601a2738c7571cdf1ef435e41e786d20afc17741e583ca079c30b4e6d8a321182735c467090139a60ab80689ccf02dc07b4e658a321192731c99d06d629ca730c7dd0ee9397e30f82130b01396e1d88e5a9cbb0ebc2074e5b889e10fa72cc5211caf0dcc32e4e558a421972729c1e904c939463e987a38fc21e8a727c5190cb939362d28e469c97126424d80229c930aec1bc83529c8f07a41194e45891e13ea721c3fd0855) (q (ReplayFast.packedGroup 6 0x15dc2fe82dc8bef17dc2fc8e8ea153146c2a55043867e410a853c49d0a0a0fcc26f50a5879a16ec2b845fb8bf612ac2bb4fa99d023ea2851c5570af51dc62db854f0ae2112c3b887a8a14315f42bd804d205d427e1b98081051542760c88e9d09653de600b8f78a137011c045509998a2373c20d8dd0a05740ac3d546eb8dd6018284bc0d120751c8e31f8722a12b18ec32a4cb78e5e0d52659d095196e110c6595095888a111c6b150938c721952848c7490f0e12b2847c52108c142362f185ee99ff342467f81831939422e2b990898f4e1c5a843c2b3019e0b6a842c2b305b5420e3898f10a10318d474f507f8c6a041406884cb1d2212ba83ec48b01a63a3a83dc2db20ef1c6c3c44fef8a4619ba6b9c7a70ae1330e2378fee997732ec83b8d0b030a330a65dccbb1ae541e634687da9a0317942f84cbb9a02061c65d50778302060c64f46898d12100a83ac6410cdd41ce7958ecb021141c6023808683df07bc0f88616a0df021c1b98084a0db11bc1d584091ebe10da835c0b11dc941a603884710f3d419e14e8680a0cb03ac17b50638086418613c8086a0bf349c2128d22a0bb09d482dc1e304c9416601f8068a0af19cc82ac67715b53f762228443194135ae7ee84029a9b35a46b5858b1a99414e234841f1fda101a828c4f90865413e02480faa09b1694119447f9e7e11fa825c0ad01623242824c67d0d213b960288ee4a08f0134011425b851e0774134825aa08b11dc2c484049dd33ba40875043857a0dc4178504189c20faa81fc521010206ba81ec54f0ae540ee24484aea0731eb43d04efd8a9e3bf281bc5170cb940d631e865481ff127428340f981fe005c07c50339d3a063a1f9c3b7081d0fa61f4801b07e540c60238453205f0ec41f5502d8c1615f2815c71b05b140a63ca876f0899409e21d8fd4a04b1e043d18571204717ec256502187a21132280c5270a01407e24b84bea03b192426f501b8c920c6a1d9c6110afa15ec02683b307d5406615e82f2a02f0f842bf50159d4a3c52809c64902360c6a808c7830e5d403e2ac85cea01b144c21d8504a0171574011500980da01c47fa848b0f271e4c3c184ae81df03bc25f47dd8aba1f72803c36b0cb905c60b88506a00b19040dd866ea00703540c747738ee61c14138500186ae3ffe39586d29ffb09842e84ffb84c20d7a7fcc76f0f293fde15a83569feb122c27f4ff380a61d6477a8ebf0d02002c11347af8a26142a2ccc7af0b313fc6023808487170d441c54fef875610842028fed9eca01827f5cedb0d353fa6149839b070d3f9e01680a1084e01827f2c55f0b9d3f8e149839b1e2e1cfc1c34fe18a3606ba7efc02d083610147eecf6500bd3f6e01d80848bbb16242ee4fd985fa04227d7c0771f5e07327ebc30102113f5624e850f0a5e14127dfc281010d3e0e2b38f828b4316742d0861684bb077c14b835104ba1bec7838fbe9fa7147c32e430989b6048c2068309061a1be61dd83b90c2d1ac603782990df21ac4009875b0805398603782991cc13f461b882ee8df301bc14c83510df11bae37582269e3f0c0478f86bd04493f3e26d81229f9b0af41774fcb8c8214d43374fc9804e1094224805f1f8f3c8403c4fc583060732767cedb1d9d3f0e2ac857a9f8317942e94fbf86023aea377c2fb0ddd3ef62a785769f77025c013805c9f733e5402e4fb781ee03fc05d82ee9f6b0e9c2014fb3809a0faa7d8c1cd00f23ebe34e86de9f5b3b8c1f74fab85fe3e227d4c5590ba93e9e35a869e9eb33d6475d4fa5856a0d4a7d1c44900f13e860858e6f0d053e567ca86949f3f0ebc1f54f9d80420fb27cdc6190cb93e6626381109f2f1cd43004f958dc607327c9c18103993e461d784149f1f147432e4f8d8c3e18641a64f8b8d0a1c423bac79f0ee93d66378872906711e3e3c787489e9f3b6c7c44f4d8d26019277fc18100523c12779c3af07dd1bde037826903ba1bda771c3b50766185a75ec05d1d963e223f1c6410a6a19aa3f0c71d0e211f7e24583cb09591f762ad80228faf04b47c4431f89b6104a18bc3170c1e0c7a3e7c22b0f9b3bcc20246f7851e1bda3e5c0531d791f260298ee284b301bc12c47c581463d623e1c46b09051f061498f288f7f0a747a740d9815e03623dec06b1e990186027806080bb013c02e4063809e018a02fc04f00bd0896029822480f701ac03d425b80de096a0b3c06d02cd05ae036816a880b0154202407780d601da21ac0710869100e02a840288130154204440780aa101a0b4c06d02d108a60298228845b014c116422b80a608aa088c0510221042e028810a821b0144086410f80a2043a219c071086501e6035807884bb01bc12e443780e210da3ddc7d70f911c863eb87208f4b1f5c3d2476b8fc21daa36ac7e10da919fe3e7867e8f6b1f3c3da47278f9e1c9a374c7cf0dd11ad63e786b48f3f1f7477f46798fba19e23b1c7dd0f751d1e3ee87628e8b1d1c3a247358e8e1cd238dc7470e351c163a387048db71d1c36d46c78e8e1b1a3cbc79f0f2d1e3e3cf878e8f0f1e7c3c347718f3e1dc23b0c79f0ec11b663cf86d88f631f0c3d8476f8f861dba3afc7c30ebd1e9e3e187a68d0b1f8c34243ad8fc60eb23d6c7e30f591d0e3a187c08f731d0c3dc479d8e861e723bec7430ef91d3e3a1874e8f371e6c3df47b78f361eda394c7bd0e51) (ReplayFast.packedGroup 6 0x47a615982d8a3cf075427a51e5858a191c18e51e381a621ba8f0c0d505c243c438c83c30db211940398190a0f741ec86351df890a152a8eec1050d8f1e24363813aa3b718dc33551d985660c9416c51d785660c940fe82d8a3ab0e448b051d388f6175c2f851d1808a022a8e7c2b306520b628e6c50f1f3542c61de90b0a397471416d51c982be141a8e3c6731e1147168da8718a387296c1928ad4a383277433a8a10a37f01d422651bd8e360b7a8a8c64722a146ee02280848fc30c0c3f09084a36346c48bbc67722ed46de3d487ab0e361e1c8db82dea3730ac414351b78bfe12ca8dac787096946ce3138ac8a36325cc33a8948a35f2ac433a8b16a35b094c8d5cfdb051946a61c786430cdd469e15885f2a34b0f4474251a38c82185a8d0c2b10be1467e13b85f0a33b0384011519b8a4e13ea8adc02301ea456a077c51d07c603ba8ccc4850bd946568ca91978cea19cc567519595a219dc5a25167a32a19d48b35195957e19dc5965193a326457e33b915ea327285c33a89e0a323007c00d80faa31f0ccc1948a30a31b14647cd518b8f0e1ea28c4c3bf076215ea8c3c1f103c615f28c2c1b90635460e3e987130f020b6c2ff84aea303083c2c0517f871a0c6a8bec6390b5145ee06a80d310fd45e625086169d33122c7fa8e99095945de339894aa2eb0354069886ca2e702a476a51718c0619728b7c6750cee2a52752cff71d4a3c4258ec675163945b61e78e84a2d70c9484251698652421210cc2190afd3ba60288ee886af1cd41ab50f1a1e212d28b3c673157945963398ad6a2c717ac2d551618c6e19ba800c2b52002063a8afc67313c53ebe04c8fae8613052418450fd813243f2003c0a3000d3d8e1498f628ee30f343b8514181520ab2833c05320cd414e05190529db3029476c438b85320e2a2eec4770bb93c7e14e8f1ea26711ec8a05101805244ca03dc03100f543fe0299100a1cb108487244958c3a12527d1c09d1f4541fe244907e8a03123c2804fc9813a3f2277fc1331dfd096614c82588f87029c3e147c1814a1f0206cc13301b1410e01790fe982f148460b47bd812e1ef2073c0e720854576022821aa2b70ec425f51598a0e18541b2515780da01bc7fb515589aa3cc28a9c1fd04e145461628318a29f15642be514d825a3d428a5c61506394526765805ea28f09a415551458a7603fa44ac337066622528a1c6310c4e18b45a65141883e38ca89fd13f13a60cd4462513f86660cdc44c513d96520f4458a513b828e3be278dc12f0162060c04c8f1aa273076c14e8224a26f143c24b8506a26b158c0115133826e0172883c139220d0f5601c84230ade0f5278dc3991e363f62898c51b1cad44be0f082329a3b09841434d159a3a306c1218d14a25b011c041512b80361032861c595218544a629081aea24f147425f51258c0e180c26f5123832a0212890c5352159447e24584aca1fb00bc87e511d8dda089a372c1cd0dca446e3be8480a2333afc11351178a8a197288ac3591d01444e0528ee4a223106c71c4fb9813e00a47dc510f88820faa10fc02f00d602b487f80990d3e1a6c35d867f0f3e087c084510d898e042a719ce33084a109c71d510b848215f2884c42717d5441e04f805ca20b144c2305103813e3ee287fc18721fd440603781df0cf943fe04c80788d6b1ad436650fd830e3ec2663c02f0132331a87dc611097d10262c78291014a3fcc204800d0026431287ccc451892105c62350f7882e30c2872c41d21c93ee60968fb89c6b1a3c02e407b84de01ea719ce33085238d287ac781096143ce0ed8224a1e31e2438d82e0a1df306c692841f1a4d43b60fe82e121d742242bc4ef1852e3bc2644cf511bd51c263738708982732242238c12a1d3367c20f8da0a1cf194434287d0a1cb106463e50e38aae15f272ac61f1ca943863b087d89ea30a747a845b18e260b822d6c5b10c1616b27d3c0271d6d35de20d8e10998f061c7d34cbf997e35dc0c28cc6997f061c0c08cbea1bf17fc2fc84c8a1bb186c32e4c3786020a747744c1781021192605c1db218910ce1d584329813302460c8c070306305a604cc091816061461b4c09830e060460450db83fa15e27d3c0791f4e036a86cce4118c9435e1a29034a057153c2b84fdf89123aaa720c41f084a38326a0c68f0ea2100a67ac3a71fbd33ce815903c982b04bc60a4c29824e30a235ec6bd027204b40998cf48d7b1af4684813119e51af609481371a81044611686bd022138fe61881271841365e0968d969be317ac1284de99c7e37bc6f485891be138fe7208e3d0b1638fa720c58f0b2a390281fc373207d435638982daa1a704b40998cfaa1a30da432e4e5586e23952867c5150cb9433606990c7219741dc78a50c98aae16ba3c7c6310f1e3aaa863c0d3207517060ed87530eb21b9c75f87b7040608a419485c0800f1a543ab841f0806001c02f45cd8b9617342d450c585221f2a861c29f044d430643e886d066621a285fc453217b0ec421f50bb815e06140b350b98c8619b285bc36d1ca93d1e1508f46a16b02c408850b380a23c5a858c3bf0c2d257e0e990a8923f247c858887901a6257a858c0cf01aa23da48fc8a3123e03444fd50af917216d445b47918f22063284ec075213942b62f3863f0cd5125624a90ab8c92185a16ec3cf096a1e143c487a70e36))) (q (q (ReplayFast.packedGroup 6 0x5ce2878172a65b012c74180f68a6f072429b532b819e3c52994c03d00d14c9e1b7820b05dd4a0e9418722a64b035478a532386de1972990c04b07d54c7e29c854aa59b3ac47458f149d3b06d43374537891603442578e9d1d6105ce298854a81bb05cc06e83730102083c91240dd82e63f0c1f081730a4212141f2922d07ba008c06e853709e9037630d92d903ae152c06e8533217e4b3229bc1d30a6d4c5e96392d0a61b4c3451b832913c54c5698a931713b54c76089831ca63706ec18d531984720c7298bc329145d4c56199832d13854c4e306860f01890f961f2924882e705cc988c20f229d4c3e323823124714a7e5318add064a285a2adc55b07be15ea4e6c6491399490e3399288a4774a7c91d9242a61b0cb419989caa48f491c91e530b87ce4922984c1bb062d4bee309860b06354bae034824e82e74c2497d85590af615f41f39071040e4bac96d851f20fa12f48ac8173036e0692984d2fb25fd4c1e3658690a54f188c9535305891612ca981c15302a20942980c11702b922ae1bd88aaa5ff156485092cca5fb438c2ab823125fa08547cf52fd8c8e16ba97dc61b25b14be602580faa5bb4b7456e52578aba15f2620c64924ad03fe29780fe98531af46208c2918354bde1fe8b3aa5eb1c6c979c7db0ca145e62f185d09be719148bc4db59ca616b2666cdf31b6a09bc66652f1837a070c1b052ef86fe0dec4bf52ed86f2272a2d6c5ad255e3e1a8acc17322b142ae24e90aa9bf337e466a826f1b713e8e0198fa2a5d74b9496d52e9857e0bc283ec3b100451d0615a907c8bbf177c3a18740a5cf02b408552e5a31210fa1dec3bd087d4a9e8a192a6a5c7121404352e182420c7296fc4c720d54b7654a837914c54b6e2ac85d503c64b2a90fc2bd215547ce8f9921f163d4b661b692b2a5af045c0e252c58c8e4b1c30b4a25944a4b1250dc37b14354b56014805ea5a710742148c64a5a319248bc52cf8afa184c17752cd8ab217548c392cb84ca1752964c2c10586008a963c2c7258d3c360238f0c8a6f14dc2a552c78592008a962ca73070a28d2785cf0b06314b0e0da81bb035105b6089831681bb05b406e81d103494b0632484a10592185a755c48f0a4e3aaa95fc6491d65423e040908ea553185418c5289a57e4aa49448a16a57f235456e833513c54aa619992a8943f0dec1bf8a1ea57b0de446152bb8c96185a95cca69070a28aa512c37f06f62892836c4f920d94076090901ca56f146c7cd52b5817602f430b52378a42118a8acc4a50a0d273629b812109bd0d8e4dc8385139905d61b98261246e05d428a915903860d8a91bd2370ab209842ea843f0762083c2bf52b38a361972923d2470c9a0ca491e52b18cee2a6a957c6450b5543ae87582d8a55b19cc45e4c2d9ac630b420f8d5ea5572a6c5138105118904f620d813ca553278c19b88a8a48719349218337065e26e2953c62b166d4a964da81fd14254a8e2a78f8a8eeb119c3ba529fa4764a7a950c25120b2092a94fd24313c20cac4e44e898a4e3a2294ed28505dd4a6e245848915813a262478e88a51b0f44946529987223f2a94bc99d0cea26da94acb03252719d4551529193e20f344f3434186821952947c70504e54a361e78ae49f1718d47c591d6a4fb05bc93e51f38916123c58d51358a3614c48f945618c8a185c2b09134a5170f6c25f528995ba0cc448752758f4a1c5417082d9018e17f493a84bea50f2b3c1928a56a50b081410880228dfb1bf423e5283838642b2940c7470d3549fe2fa8572a4fb0db41c88360a4f741dc2595255a4aa1c4293cc2b3064e41ea894c7a90f0e447a16ec0d305b93e2e1598f8a80ff01fc8945277856618d43dd5275878615da138c1fd04e21c0c17047058e0a1eaa939c7130d8549c600c801d01f549be01084a6a4db16dc81e526b83fa47a2934c3cf13c9499e1a486c4a4cb1be420a526387a2447c930d18b0af13a3e159848b1d1d497e159925d8c62496e2449090a4b3127c8d15257893e185a92ace9709f9494e3c1911ea4a30d2c32a4af18c562bc283dc0d320f5493e1e58e84a49b1f4c328524b803200841f55249842a1602923c3331455491689f89ed11c20cc45515243a476224c44b832d114d48f64ff89d7065a26fa91dd23b247e48f2166c6230c52189453042cb85960b3401152418c52189c516523f86660c9419888baa47b28d419388d2a4770ca419a833311593b1e06d8ec7039948e620685aea46f186c85b523582be13fa8cdc48f233548ce1b6816f06c148c6162838f06c1158e32385630c2d48be159832705b139467288650a45b1574103857ca4572acc03a899ea453123c87352278fa21942912c2b10519488e33b89fea44307f48f0521f89122cba90ec0d52139486e198888ea4330f4474c421f80a6087a90bd1fb235d3c2678489b6a42b034c257521389160f3c25652119696483e33a8ad4a41b01341f7520b87a240928a8c23122a1482603a8190a40f034445452058c0618142d452038cee264c55c8abb145607f42da82b3065233ca900c4c7195147fe8bb8972a3fb1edc3ac51fb8cee2aca8fcc0d3236947168e29084a36b46d43d451f78cea277a8fac675142947ce0bc83910a0e183433751e7a3ce152a8f8c54f0c6647be1598f8b22d547b615986330d0947ae0da8670a01716042be83e52015) (ReplayFast.packedGroup 6 0x1544382888f207e0a0403e83f117691c1613987050aed2d5615180730c321fe43fd861b120e187447d861f17522e84121828116aa223c8ae8bad014609cc0ec84290e0241243d28551079215da5aecb55073a2d7279dc31b025604d45c6913f06623cea89fc6570c32187c503910189ae152a829c619274e034c06a887c9e77186430e88d301a62af2790cf210f792f06213842908422fbc9dd8bf6976f107c2128bc086370c6c2f948938cee225a435c61b0c3e21ac4678333114521ae30d861f066a0cdc4ee464f912622c406a886a8637193c30c861d06362edc069833115792ede32782d70c32187c5db82f91e76051491d4f3b836a2e4411a8b8f05fa2eca5dbc31b0c9e0b5c19186030c122edc0a28157021a08d418e8f3a821b2d5c5dc8b8f014644040568ecb02193cee30c861d149603540e8893097834ef45fd4bb78c32187447d80d503a621f25a9c41f17f50c6e18d864f05ae0cd41948333176e090c11e8b5317792ede3278329066a0c6c5db8c0116ce028c880868f0d323b6c3be93cb1736135c26d8c0317f611ac79d4bb78c9e0ccc194833506360b5c30d8b53046a2d5c5dc802901464404214868f1db64f2c5c7814509b6237c5db85b520a52d4e191860916a62e5495f8a26972b187c89f4b538c36180c30485bb14623acc467464f96a6193c6008b95024a05140ab8b9b16ce028c8808a05940a1a3a5cacc010636195c30d861f172a2d9c7c28ef917e62ddc2329291089249a44f94b958c3e04dc051910111321a3c20f8edb17f6136c9d64b538c32187c18d8b53026e13a44534b53863613a419186030c12186430f88a7247604ac0d9831d047a2d4a502cedb25cd0c6e30c861f0636281c5028bc1113d281630c861f0636281c092814502ae28146008b9b16ce02b401480a300ba1a3c76d810d065a2762502c61f0c32281c30d8a050b7627a218dc6190c3a0c6c58d924701a6075c47f431b866a2e5419193cd036a0c6a9e7c67315910c6e3018609028a0c6a9e6c329066628b25e0c33713b12e5630c861f113e23fc19988ca97232e445e082ff17292e4617e82fb17214f2e056810ca793076c11453c78cee2b0a9e2c5fd05b14f0e339887ea78319d446953bf9d8215c29decbf3277701349d553b983b60a4411353b788ae0fa29dac54f23d94ebe06a89f4a663028c99852478c32187c9d7523da48e48f4525832515794ece33a8972a76303544aa52918c36187430f929113f54ebe50386190c3a2c6c06a8968a75b4b9c5cd53ab8c36187477953a9914e07f448353a78c32187430f89ff11f6033c4b153a592c6034c49153a38cea2cea9d0c6190c3e242c0698a1291e7227c43a80d511e54e7e30e861f156a276406a8940a73b191c1904e9b8bca3a6a9cdc61d06e63f4a9ccc4d51f0d1ebe3d79397837a14129cac5e90b513e7600c8f9ca727010c045420f841e15f298bd31700454e4624e83bca71b013c9c6538f856e0b6a9c6c05100aa30ba79acf351e5d476e30e85110cb93a6e8ed81c31d353b1e0568ec6a70700ec0434e939d0a12247495179870a0aec1a94d718abe45e265cd383197206146b84e7b84de026c73d40bd817202f4283538b8a3e12fa7e6c33d1f994e262428f7ea70f178c7f253858cb2195c0d45383830e32e29c0c86d10fa0cb4435537f853a08aa954c60d25514df6133834f04c91f3e2c7829d0f9d4dee56d8a71070a28ca6bac09700c133161e68570997b32f40c28181198932f665e81871ae933066608ca29a0b340c0c18d0c9983343c0c18d04997333040c08cb8a6f302c408553778162059a9bac4f7217907be0f782649e6b3cd41525373804e017a9b8c075111d4dbe00b936ea6c30aec1aa4c15826a071c35e8c1518510f7e026802307be4d8237bcc9b192a1bdc64c536f803e0fb235bc6b702113ae6093812f1939370e037828f04d23ae2696c28f05591d3e3a786a499c70dcc95b48699b8636746968e0519c60b5c09a818710d14db601e80faa6d7048c00b8068a23b0edc20a45c18b1e17042024ff39fe6101400680130f9543fe87f911ca6d310ec3d753678a1e14c42835365816e048a86ac0d321a926f69b28a29066626f29b2c32d065227529b1c0d521094d76159832920f5269e9ae89a6a6c3013410d50f58f1a0f0c87a502d8692084c81643b5868e0ed29afc36905e90ed6109922d1cbe15f417983b50096037c011535d8cee26429adc55f0b554d662948094a6af09547d2502da05a19529aac65b0a954d4e026907ca6a316542c58e18a69f297c56c832514253d160278f44a69b00a40578181013e059c983805ea69711bc1d58402a69302bc0b341f184ca07c42e7534788a2021400d843ea68b15642e853438bca17ba9a0c5e50ba13fbe3c0875c9d170ddc7f74d979d16062a6accd591b2e31aa99fc36d06c11f3623b81db0f994cf621885cea67712242645339898e375a99bc129024e313299ac2b50d09412682480609ff70dac7fd46f383b61bcc89c400788d2001a8a0c29522814cce09392e6a46f020491b4d1d86d6347203dc09b00f503fe28780fea2b314548ac52e986d24ba261bc053186d3b860288ee0a1870bec89c4f1785263c5c7b1c6871ec51f362ca87cd21854cc6212802d00bd35ae0968007083e39bc7a18011000635aa835c06d20d54cbe158820b04a5)) (q (ReplayFast.packedGroup 6 0xd0643485ed0be606dc1e1825d0bc6148c74d84f309ce13b45ca85330382070c1a0877591c619d446243419d361dd433a8a990682195435e83170c42031c25a877f0f162a6c5138e8915390d061918653153a2a6c88f862d0efe1e2c7448a2706820c8416289d3219a29923bacaed15f22c0457a848b223e18c43bf878b09960414521863d06820c5c19082c513de0c8c8668a788d7b1af46148c15183204ac612425d8eea0974434c04110d1097627685ed0bc63dbc12e8e9b03862e8c5d28421083a31d42f98775172a315c2c7830121ae298433a8a32974707042f685e31ede09745d18421083a30c25d1c1c10bda178c7b7825d1746107c61a4ba58bda178c7b7825d1746107c5d281c318ed2e962f685e31ede09745d1841f0be62e9418082fd18b208ec6364ba58bda178c7b7825d036e2e8c20f8c4d014e11a45d2865518da18f409781bd187e01b40588ee105320a7462f8e4718b12e962f685f30bc63dbc12e81b71746107c62680a708d208ec62c81bd187e0a7403687bf07fa1f225d1c5f3036e322c6d4809f1746070c0e081bd1c5e35bc6c4812d174a09046e3802b1d792e962f98301047637b25d1c1b71b52388409c809f038607040de8e2f1ade36241cc82fd01621ada3bac5ed0bc63dbc12e877521ca2e3471c841b19152e3620f841718fd1dd62f985ed0bc63dbc12e82470eea21a627980688eeb00ec0db81c3038206f43ba8869082e359470a8e2919d6368c78d8d8290d336247178e211ade36a478d8cf08eeb106420e8e111c4e358c6d08d811e3633a212ec5ed0bc617cc12e8e3b0eea321471980a3036e21a409284f1172a37ac0e081c31ad238b414e8ecd17463862434c25d1c761dd464280a30be607040e181b71ad238b46d3812d171a21a25d1c0a31c5a369c0968b8d84763222434cda7025a38b432a8e190c7a0bf41cc88ac8eeb09742f984f31df233bc12381c31c3206dc0e08e2d1b4e06f46b48f1b1b0d09762f981b704ba070c0e081bd09e6090c0348247007a010432a860f05e63be443487751b4a108c6cf48699b0a108c6bf4775834a21a43ba84231ace33b478d8e168eeb38346738f1b1abd09762f685f3036e178c5c68c83188e108c0538c790a7e3e6c29984ed172a070c0e081bd18aa31cc9c68c2f187a0a740368775181e3c6c632824104ba453c62e83e90b9611823bac283217e011c0438c8108821dd25cfd0a107d12e362f685f3036e10a46d28e330bc613b45c68de7172b08d48a790d7046600645c8c02107dd2e36214809f0382070c6b3914d1c552d6e74682de96b301d406a819096ab122c06884ae96a7138498748a38692424a2e2c0270b8a35d43dc8698913f36440968d5090d7123c8f647f9884238ca3d2d1170be505860b086a88e0b163c643470182b601a22fdccbf1981163664a856f1941161e25e83ee8ad71cac73c45538c7e157c9ca43c98bca467c9a0431b8042007c16742d78562423215cc51d07c243ec80b421983760d92086c3e70431035e1b7820b050d032e15c80cb05b5033606b810d0666033418d80c709d24e7c9c28657037a152a086c10d019a18642748ac6821b0c6c0638323019a035c2a9810d07924e142b582d717420e640dd8bb28ad7043418d80c7064603342a9824326010f2606383c9248d04362a980d705ae033418d810d0ad60c8c06386190b0e2bcc2c68b5d08522eda2c6c6030c12051c98c45878c061824759811b047205722b5cbaf073a2e822a9c0d7064a033430c84e914a5035e06686190c3e035c2748a068793180c3048eb3023608f40ae40d781ae17ca086cba9073a2f4a06bc6770636043406b42d596ce2d4c600410d819a0c6c19180c7021a0b5426b815c85ab0c8c304861f0386404c4dc823d028e2e42140c2791225043630f89d8819b0c6c066812b026a2e340e080d78cae152a066c5f301ae0334140810d0052187c44f831b0cae2eb4883868f1db64ccc8808b9a821b186c30f810d11450a0630d861f01ae228c44f80cd06360c8c30c923b021a195c301860916ce08f4880831c81af033416b80d705aa0a045de42d584862d9c140c86b021b16ec5ca40d7819a0ccc194831b01ae00a45d68eff220e2e7c3478edb279606e45cd40d7819a186c30c861d0c3e035c48f85bb2489035e02b80cd06520b5c18d80c7270a035c11a81b90219035e32c831b018e195c0d7817f0052015c066833306520c8c30d861f049e0a048ae81e31782018c3478ed701ae3c145d140d79d763c145d240cd8636031c32b861b0cb2186430e861f1e76229c47d89070ff61fe416b82d520a6035c06681af00e617cc1518b551df215ac04f855317720a04447915d03b207840f18273178e2f3402e8c010e021a3c3d286790792161a2b5c2a30cb2031c32b861f0c32229c82981af00e6187447d80cd01ae186c4838b570502223c8ae81d903c2078c1398b5916b62d9c38082970f4a17ec2c383c90ad643fc2c687ba8b0f0a5c30c861b120e41242bb858721fd154e18d8f3b0c3e186445382d70c3a23ec06b80cd0cb2031c32b9053035e17cc5aa80a70c32154c21288e08aa7187c30c88a70c3a23ec06b805d0d1e0a8c32c80c70cae414c0d78073019a1fe43fd861b120e412433c85530e0a223c81f828107d22ed2824c2a30cb2195c0d780730c32186c483861d074a) (ReplayFast.packedGroup 6 0x13042638f2d19451f5e3eb8c908eb307b46568c07013e327c64d829307361d6417c8f4a8eb3301c64f839b0526027c3ac8c9500563cd41348c991c9a391c65185830b96330c65241ed980e027c64f85bf03da32440de8ca90cce31fc64d8b050f820be438587590d263cbc64a4c7f980e027c0f68c91037a16fc64f8c7f17970bf45e54c7f993e32a4333809f1dda1cfc1c48399179708ec64e4b05813e0e6c79b83888f6f1d6417c8c07013e327c11a8237193632747b18eec83db16fc603806d03da328c2c484771e7907b62eb87b703da07a42e847b78162327c2df8c070eae11cc65287b7192a00ac75e805d05fa1a5c64e86870f9f08ec7948c9a8f6f0edc6038b690eb20be48398ca1009a397483e92c70b3e4b442064759838e040464f8235046e326c64e815d07360bf44564757816201b47708f6705fa00ac678473b836a06fc0dd81c31926323c6488ca9013e04b40368727a5be1c9c65145bf980e023414d82a1052a326464f8c9b03d206d40df81bb0386324c6478c91209632a40968235192a00ac02e8ebd0d1e1a5c17c8edb0f6e08cc7a1910d0b0613046518f311942163421385be8e4f01b48358f67098200b47988ca08e1b013c14f858b0f961e7c0028e34882b10542d2870c882b130401084150e1b31fc651467b884216241509045001a19ea384c0a30272073a2e0cca1074e2c121fdccb903b6077c649812f04521bc47378c7f021d0aae17e81df192604bc1558c9703b60a741128f1f0de23244737810f098e0cee0de8ca885570bf40ef8c9307320ddc0fa8101064608f464d81cb0676184c97d82f3130226e40fe914f1461072e052829305fa0e640fa812f04ce0a2415582550e161c1c38686bb0e4e1cdc3718f8906720e1c80081ca867732ac17e8399025e17041fd8a31144e16ec3e0833b0e521c321fdc0a505fa0e6411883fb1932394c1a78fe90e7a1c343e043fb80aa09a46e1898f07f6266a2e0c1f50af908b617e8c8e83bf044411c8c9503be328c65585c10a92329a0efc1b3191e04440da8c9f047e08f464e8c9b05fa1cea088ccab192e055c7c281b719521c24651822d1cd2416464c801b004a32542c681df081e10342c184db1de2323c37686e7040209a464d8247193a0bfc08847098e1206cc6474709992e32ac2c78f85194210641d381b7195211d420287591d7e1d5c737870906020a9a384c229001e3e62154c1df052e328464a858d007209a41548709040117062e08bca82230444153c1b5193d04463e78ca302220a9a3e7ccab1f0a328423a83a708321f3c64342a78486325415386bf047a3afc89c8c968e770a4c1cb873b180e02840988f4a8e770e5c14982a30646055c0db905900d232a400d8cff0e760e24333840f195a16941254cff8d763d24153d0b5021e324409786ea845b06d464f81b3053a06c46478c91060208b435f873f0d0e3afc8798c95048a078c64e824319360e5c1c3834f04ca099c153422da16a0446260912b1cd1002e028830100161a047818f07001e08b2005c00900160442359c46b0d6533c664e8237192933b6149879e99d710842028f6500c933a67719046998310746554cbf828e323a65cc58f195531fe0e192008b87003c11245c1874e31fc23485c1080606cc64781b72401170601c875b0d3231fc6448c070b82170c64d4c89814601822e1cef508d2015405485c3036a1a041498c9e8b833e1465083a718fe11a41218c950b1a00e41238c9d0b82321e11e8c96890702a42414c818b1e089a63fc41f082e301c5e5cf851941170e0388ca500de32642e18b0d8b9632b2154c26905512c162c48ca10b1a106482291fd0b7d1ed60a38f748dd706c464945dd8b162f2c000800b0dd5170e2ee91410152107423485c30ef2120a2e1c589083a1ed433b85c28bbb0a5438387630bb92a4e80a8e78951f190c53ec38f183125664758959161a2c14556853714f9226e44d8a8f066a0cc45584a8f93aa0cdc4fa40d78562035a537ccb919fd288e9bd8a9306f22982510ca5d15ae0de4547498d931a28c41c28a6e931b0dfc1bd8a2093134dec1bf837b1445261e4c3898113120e144cf4987a5de261c1bc898c98bf22ac95e88d498bb44bc12948ab915622f261fca2525b925861b58960987b2af44a480d513c1309657888fc97fb16941f98bfc82e314540b84c198a7219ba44dc8ef11360ccc4634c15982a34f42238ca6982b11242218ca497fb16942ea83bb081d2f4e096810e979b136c0948b9281fb012c07e4bcb853e1a9a5e2c1bb01892f065e0858b0b1e2ff25e0cbcb0b122f125dcca9f176f19dc57d4bb3808e4eaa5d7c2d5083a10a45b14ba987620fba5d2c6391747178c9ad4b958022100a4b0ce7703760d7a490c87b12c2034c49048ab915622b2578d17b240e24923c9c2b104c909762a0825c89f7122c3c984fa951307f44ed4a83847617ba52ac1fd133d286e1bf8a1a92af29345418379157d21a65448a5506f22b22265c9ef068319d44e9425d8a7e3e6c27984ed09ce09742f685e30a463a6c1a08aed16022bd447186310996435c52144cb8912041483f84cb12ae1e341b88781218e27ba1a0c4f309da139c1a08fc304ba17b42f185230c3219d4434853315322a7c550929b0a9e435c54d88c52556289c265907f0f1a24ec3e392d905762992434c62d15e1)))) (q (q (q (ReplayFast.packedGroup 6 0x41a414885eb193508ae33a852c83db0edc0068c9707e639d42c181ed194200b421380610d1e3b5c7788c990abe172c2d541ed9f0e0fcc22784e10abe2e7a047c08f0e1e32b40e58ca908ea11c46518ca503d3178c1f941cb801a325c0e081c3036e323c0e58c9e8127024c0068c970b1e11d41158ca90382070c6478301193d072e8a68c92801b00340e58c9303be06cc0d881b7036a301c6478c911952327c19d813100da32b464e823b046e32ac64d8c9501420a4c01581e91e8a11d42388ca3194a16941f941e9884e10846508ca30b4a39720e5c00d03d2301c11f8eb9191e32ac11c81251eea01a400d81cb195a17047b58ca2839707a4603800d047e327475c8c8f0372324403681c1195208f40df8c9f193602940e58ca300aa11d478b41e9801a04b419d8139013e323c6568c9d037e06e40e082370476327c6488ca91956325464d829300da00ac0e58ca3084211d47a241cb8b4a0c7a006c3111db6003464d823d047632ac60382ab193a16fc02781cb193e32a434a86930dc607a4649809f073207b43848c8f194e06e4648806d0bd632b43ac84790d0107a60d9822d0615003600680a50142058664981df180d0036188800d193a08fc11b8c071956325402781cb0b7e1a5c65486870556327c1499069194a058464781b319260e6c8a38f01161a32620b0c00d193a08fc1558c9f0526301c0e586970d0e32ac2df8ca90d26013c0b08237192a0c443648edb03d207b46568c9303620a9c82582a5221a09a46518e4d19310aae1888edb02c206fc0dd85a3191e412c65181e9021632b420a904c854f06cc0d881b50616323c648904b193e0df41bc810b00da05ac2928680801b00341ce8397054e324a006c3111db6003438586930396301c11c8c95055614a465142ab8b46327c2e682ab195117360e081bd191e412c7ec42ab80aa11d478b87ef055632fa294c3110ec6058429485830b4a32b40f48c8f037e070464f8ca90cce11e414a85e08a5308cc0f0c021081d003619182a302c214a40068ca304a607848268f01195900362948c0703961a4c02783111db605842d18c9f052617348978cab0b0616fc65484750d02003467545cd86460a8c129452986223b6c0b081df0472324c64a8f01195a14a464c8e4d194601542d18c9f0b963294038846f19d9168e0df81bb0386323c825910d19510c460b0868f0e0e072c60381df047e08f411c8c93193a326c64a83111c8e3264294c28f04d23b62188c23d193608fc64e81df19260e740528f01195a160c2d285a319461f046968c9f193206fc0dd81c30b9a323c6488ca9194a131c83641cb9956072c64d82350476325464e802b0802441c0318c93084206cc6518c8f0b4a07a465641cb82c202847f380651e5e32842108c95194644bc2d28f31195a136c0f48c8e82c308c40b08c07039608d464d8cab014214a43478fe706220192294c161039632ac2df8ca9180e08d464d80a1046e327402782f90e6e3b6c157830b193e324c149839703da0e246478121022e232c3f7852919d9072e0b08c0704620be464a802b195610043478edb055e072a200c063084e0c462108ca11cba328a0e5cc9f02c232540e58c9b195616fc654823b193a301c015823105f22da43a88edb0616324c04f839903da441c647869506220c5409086e324ca1c246518ca708ea19ec1ffc5eb19590c2e0d981b1191e3e2464841cb82c2301c01582f90142017434787371db60abc64f81cb193a0c2c6558c8f1d7a07b43758c90855f06d40df81bb19261f5c64741cb81420e5c1498f35070e099c13483fe82c308c417c81df047e08f411c81611926327464a8c8f03961afc7c4810f192213040dd8413193e0aac65141cb99360e740528c95045e0be439f8687055e327c0e58fe9228e0ffe64c834f1ca50abe64d838d055e1bdc133826482c308e411f901904620be464e81df192608f464d839d014a32545b481bf03720c4418a8121022e327c64881a50fda225c465886d24ca1fbc4688293194610041ff8ee71fc607dc0fd81608bbb10a4051846b1e8916fe0e081c3036e323c0f68c9286771c3c65585bf192e0a7c2c5833b191e04b464981b7036a32a464f8667060208ac37a87430bc10cee14f81b31926027c19d85dc8b7f013c02b81e90b7e1cec6478c9f037206cc6488c9300da027c09c879f193a1c1c3e7470f88ee11e42398ca319524e64652433b8842109c6518f6d194107a60f481b50376070c6498c9119521c9c036812d0e1e301a0f4cc9f054207a40ef823d047e324c64d8c9d1d720e6c05282fd055a1c2c38386bb0e6e3e241c48c910cce0cea0f4cc0703d201b464881b1192604b43db41e9980e327c15081e9026204b464e8c93047608dc0db8c9b1956325465480a1005611e433390b31e8a1e6c21084270bc2328c65085831cb907a66038c9f05421edc64981b1036e3244654847903d200ac64a82350eae028464d41e9836e32a433384790362412c64882a100a23adc0508c9b0476327417e8fd90d7e1cfc1c58f4719320d3c0f487928f6f07b465547278376070c6488ca900da1c9c387c479047a08fc64d8c9d052a02941ce870f21651c9e0e18ca908f206ec648806d180e027c39387598b7e32aa0f6c759193e2f2c0f68cad180e027c3db8c9500563af402e8c910d1e06f476d8ca917a6) (ReplayFast.packedGroup 6 0x57c7fb41cb84c21752088c0230ace098c087c43b0ba902ae1b6861d1fa5024e09280f9185102464558c5f06fe0e1445f408f815a0c043794065857e4d7a012c02d084a3222007c41f191100362cf85a70c2d002e2508bc4801319ac30585ce8003003464b800f194e02ac0478c0703be324c0008ca90382070c0de8c8f193e412c1808009000232a40478c07004a328c092806900363dca000c08f180e00040078ca70016049403480411942108c655400b801e329c0478c0703be324c23580ab001a325c029800b191e06fc0dc8c9f19220a7403680950dc601940e7400b801e329c23580ab004a328c0068c97012206ec64f829d0602002c2c1841307e6130465280711dd102460478c07001a325c04882911936024c0068c97011e301c04882911936090c64a81db1922003c653846b004a328c17f8fab0d7e1b0475f879d0452160c20983f30982329427c852a81233244036904b001e329c235808f180e02ac0128ca3001a325c8358ee109820bfc2068c9d00361c02047c001001e329c2148caa8003003c653800108ce32942358ca9004a4e64651400980ca1ada000c00f194e02ac0478111192600046038091193e06fc64781cb0376412c648800d192e00240ad8c9d05fe3eac35b86bf073a3afc64d824327923252004c001180e003c65380ab011e00240068c9720b201a464a804103b632843e5829f195a07b408741cb8012003c65380ab001a325c0928eb920b2091c64a8c0b193502460078ca70156023c0008c070012044464980251946003464b8053053a0254371800b191e01940e7812509b6103400d806880cb0e6c1cc80931935002e0068c97001e329c0558009053a3da2004c00f194e02ac0128ca3001a325c038806d0122329464883b7037206ec6478c9f1e92002a000c1111926003c65380ab001a325c032806d0002002464881b90376323c64f812d22923f5a032c1111926003c65380ab011e003464b81cb0d4e32a414e8c9f054a019434c877d0f8505863be847c8223003c65380ab011e003464b8111036206d46038c91193e01b414e86a68157028c0538160811f160c04780ab180d07b60068c97052e172c64c410f801e329c6528c15075211f43bb8765086902ae0128ca3001e329c0068c97081e104c1f9801b075e0ee42608ca508be01a40388fdd024a04646478c37193e06ec0e18c910a1a32a427c8ae0811f160c0128ca30156103c1f983af194a3284038808e8157003464b829d0446327c15281ed055d023e0168f44804b003c6538025191e06cc64980a703723244036800d192e014c0df8c9f053a0704654808f180e107c359408f801a325c029800f194e009464781b31926029c23481b9192201b40df8c9f053a1a047838ef5028e023c03482f900824dac65084c10073105c7da4025801e329c234800d192e014c0128c93014e00e42638ca9038606f464f8c9120960a74180806d0d023b847838125025a301c047c00d192e41640474039801e329c0128c93014e11a40068c9700a600e464f81bb192201b4055810f0d023bd46608406821f003464b8291193600e464f800f194e00946498469014e35ac603800d192e090c1238c95193a0bfc1fd40ab801a32e464b4039801e329c0128c9308d2029c0068c97053a32e40054025801e329c234800d192e04440d881b7036a301c6488ca9193e028c26387be801f009401c8c9b001e301c0068c97048e090c64e8c952186076c64f81bf191e0bfc112829f07fd009601c8c9b001e301c0ef8c93001a325c5b486f11cde1ca439e8025191e091c64e8eb9045a3eac17f8ca91922042408781bb015613042638c9f062e328c14e8399070e104c206838906720d3c01083b90cce0b4416785a1195900960068c97037e327c14e81b91922003c60380391936090c64a81db0de21cf437686e71956077c6498247028e32747ba806905f60e64377858d003200941c38c9926fa0802049c247193900e60078c0703be324c052800d192e0a446558053054e325401c81db05523dd4034858d0b02006c42688df05561c2c3838f070f3e089c0498583081e328a155cc93014a003464b82910f820ab464f81c9037606944a942a9801a003c60382a70546056c12542a783be324c052800d192e0a441229059193a04941ce82ad0e161aec7838147191e0bfc2e18108845b070c2e68c9e80730a8c0078c07001a092c1168cab0b1a00e2116c15b1ee900e60068c97192a076c151824b001e301c0ef8c93014a0a446558ca1055200e420c8c991946056c03480190036103c2c182270dda1bd478386e70f721c2c10082030b7a1f0413382d10c9a327c132838d0699023e89c8c94801f32ac0068c97001e027c64981b3036206d46478c91193e0c04047830b1e3e1afc73780051d7e1a54200858326fd023e00780a119360cec1ff400f811e003464b800f1946163c2108ff3053a327c15285a303db3b2c032400f801a325c0478b6903da3294038822d054a327c8338f07001e323c0d984db1926103409c801f06123272007c29d06021f241128583001e3d4c20942a5836a06fc649812d191d08b60f68ca500e2003464b81cb1952023c5b4870d195a08b47958f2f00ba328464a8025000a3cc41d78e5d0c8a13442c1859d0c2e1f2c86282cb052e326c82e8c98845b003464b80530d1e)) (q (ReplayFast.packedGroup 6 0x13bc61b892306d624dc15a871105b207d43d089550f5a256c12f83e712de29c44b886470b6617a48d84a718b6e153c662425f86e60dbc32d92c704be456a512c37706f625cc32185310cdd25b639584971cf2057c9b391b0927f057c33a936712e5097e12f81f28f5b0ac47ab47618b6e0ff431887a10f521eb43b0870b23a6390a499cd971e29249e97a8f1480f701ec775896c91eb286c53c40c38e5e0f3c929400d82fa030c00f8649182a06e40de901d0376003420748a1a58e008c2b38494912b17941e48e5b0b9d21b65788c2512ca033c50047418c26184408f80c48ccb22543328331118115ae12a8d70840313a41004537924e0d564998355129514d674180fc86ab0e144944229845223d406a88a084030d5433a835509c2139c100836f06d614d42b587410cee13f44878a950a6e2d123a0c7410cee23ea3a0c3310392033c33b8a81259a2c7a2b5c56b2445199644a89ce8ad715ac33b89ce8ad719dc5058537114d14d61aa84e706e60dbc29a8677124514d61b784e706e630dc1aa84e104020dac29a867712c514d629a853b8cee25aa29ac5350cee24da29ac5350cee31ea29ad0cb1d410d5627084e704020dcc1b7836b04ce14ec1aa8943186e24fc49a89170e8221b21aac4e706aa464c27ec6410a6a1794335435589c2139c2b58355156e459c4648a690c8214d43378335019e058c1bb8a9286ab139c06a8355153a29b44669195052e0cd429a90ad1e2a2b3438d85b925e50d5606a84e109ce122c750877f0f121e1c74b872b0e361f641aa8a7514ca22fc29a8335215a17dc32885b914e10d5615a81631e2a0d5427e928906ee148c83a456b89c2139c5678abd18f62b747318ea10c8214d433781630efe0ddc2b5453b86e60dbc133865f0a76459c8c991950ce603542458e631d42058c3bf8e970e5613f43328e788a77197c8d8420186e60dbc1b5826709ce14ec63e84e9236231fc27080ff02be14bc29d9167232603545128a75154a080478a83cb0e322acc36c870f038e1bd2512c53b2326459c0dc865b0ce6398c5518a25040219241e183cf214e428c56a4c7f89d20c8c07f81b90a5e196c63f4c7d81fe06e429784e706de196c2748c7d064631fe91d8649214e08c49844c7d8cee13a41b584e101fe057c1b9853b09ce0dbc63d9193236219d454a890f1e2a07246cb4c7b98fa4e9406880cf13fd289607c8395069a28946908c7b18fb23ec43e80d5114d31ee0dc81b11861274697689d098bf0de49b0493386f60de44994c4b9a264cdc6a44a7194e22aec9928946986f430461b8923066e245a61bd0c1066a0cc44a4400d8cb20034190453b8cb614ea619c32526c530c66908d91024e354214ec9bd13ea2ac41928a4685330a7414c8dc89443171c28242dfa0ee0b7a29dc53b200a45124c6c98d144130a62d0850a982b03040be4c0b891e149c2644b8d883a2e32219c46f08651ee630287b8807311a401c4c078a3a4a2a5e9c09726e52f2e0138d74972306049a44b698cbe4a9a586c19b07fd1ac602a86b0843f049c10f4b05a31e470a4fec61f243d158e163856292434c549438a0a91f3012475348ab825e073a44fc0991f89213677c84e520611fb61488c808faf0db41b982648f9f39f41db80ff08191f2e306914a8d5f199c35747bfa1b2385a3dcc60b0c264992386c54f0b6a1c323dbc5210a160664882479b86561d8e1bc87588abb0f842ad857b0c2215749c580ef23391c363868e848eb30aec84047578e1a45b23a7c64324620b141c791848e873e1c22e473f9d22133239ec1d50e1d1cee97e90a28e6f16d42a783d10e1a4692393c61d206d1c3e28c91de8e1b35cc3c2470b8a9e16dc2cb470987a21224068909c8e03035425a46f7809a2e4410d46f581aa062a379c3e907de011c73646f1a61a4a7a377c89f18c11bb6035804f012e3e9a375cabf01aa252a373c5e91fc91afe32183930631161e02585868d6f041418343fb820a0fea359c04b097a3a0c07d46a79b16352c0968c508d2f058c0e483791d623ffc9b0468785761f1a33dc49d2019178601983d30e9e01e22e6c1fd0f461c4c9e28572821f043c3089368827f0144027813e8b873e0c2ea45c182664d322dfc0cf01a624fa2dec54f0c6218022d3c2b521d5168e2da8cf28b434e5c0be459f98fa111463d459d996635822c6c04b23220fba135c07304d633322bac6f9081914b600c801d01ed14ae00e80212496402c1f7452993d614964f283d113cd14360258fac8943248425080d101aa2292250c8f9019e27f220ac379070a2a92203c47120a1003e00784691a811006024804503590ffe021808487f7033c193813b24e642121c4c61f2592185a1c3ca1f14590df62998170867f0084132433b82a24ca218fd28f0ae50c468a7804d1f85083610692248617045c162917e85f70f442b842cf857a0cfc07582f2855f0af419f9012852f0a9c14b86270fc619dc56042ad86e606a2155d0890ae90aa615e833f257d0a5e14b82a78c9a465214bc5e7052d0a961b7820b1f990a5e31282638cee2b32116c01f003603d2114c22912ba033c4fc422981a2034c48e4227844e33ec6ab81371861089e1138c210262349a113c12b025231a2112cd59044a351c0988c4a844b04e40978c32844701ac147826b1ddd080606a90cb096907b630f932283bf) (ReplayFast.packedGroup 6 0x48820b9cd73091212bc3bf87891d2e1b6c38d81730dee14fc4578c33113114fe0e4907f1a0e07f44dd4173890a39940398191038e07240b98c9311b912d651f892b077e0e3c5db80f913d60fa425a88d713ca2b7c198907b056628e225ac3d121ae35cc5db8619096a1e143c481a70e3614fc856841312a227a48b58a3c8a7f14fc2a190071a1a05ec0e483a100ea24441394951a2c206fc6988d35098e33e2495ca3f077e0e3c5db84e709e6254448c886f066241ec15990d7125528fe933838e93d70efc1c784f324ce27ac31b88df0662139c577907b056629f451f4bb78c324b621c7c3bf176e2a7c5518c8712760e3c2d489d301aa4a6454d903b0f121c6c8b48a8f144d16a630f8c1c871f2a5c1e8838f118a13a454d870d154218fc2f38ca10b510e3e54b83d101a212d43c287a7071e2a6c8908aa10b6a40aa1c7c70d154242b43918523071e41fc5134c879546361454b83d1190e13a454d870d194b4a0c5504c879b0a35d44e99135153a122c54b8aa3118a360490a8aa10f0a153c2da8c86976f0efc5db8d7f1b06358433b89ed194a13a457984890a72365a6cfc5e50bd9365e85691a915fe47c45204d619b0635fc1df861f06d213a4727867712aa248c57984891ac212cc063834725d135861b4861f1c9e2b943c2876f1ac2268c03a844d086200226c4c61f0cb9361e305866a9b070efc6c192d89b0b0db47278d838c1249f26c0d12109e935fe27e84f49aeb146c69e4d7381aa034444c4d6d8aca49626b5c3d111ad358615f8347264d25361e8894c9ab31224318854f212116ce7c385b29a9317947be866b0c1a06ec283466f8c860e4c3374d47893a0df26a0c98f0cee268a1dfcd2d077d34f630f83710cb934b62f2853119423df430681bb26cd3406905924c98bf153c15d86331f2e317a2dec71b0b7933fe30982c119f709949a04cf38c0633c62f28cad995a3062675c373010248dc0d6843124690efe66183be998b2d5406890329987146424285390a9606d47be4ca999522552660c9ed0cee274a65fc48505623402655ccab14ed32e60b18b5520224d8251cd0d714710ef60f883bd03dd32d67e086a3268132ce54b867715c916a62af93871cfa16a23c9caeb0cee2a621dfd343001210fc01083bf0f264d02004c5e50012173c0e1860b183132b60e1866a995719dc53246e7803a49ba2a9c5531cfa1b9a654c677127504461ed83e302212bee045909b008a1602491caeb251a2bea488c89903fa237a0bdc98f1106248c0e4891082230fb49b4817b0221329e7c18616994b4ec45754ca381be4a72650c5310cd5327e289865c981b0f4454c46a38aca10fa12cc03104da077403b86a304b1167e2cf8c0c993b106c6f24c9b986a04e46a44c99826204bc62643d3874e0f4a10bc217259d260e0968982992f106c6d24757879e153c3ab4c9580ea09ca649d3890e1e10c42918e449923144480f4c8f88d2100a645c1a920de0692644c373050d32061b98c80990f1e9c17d4c8181020a3263fc0d322d531f663e8dba988b04bc6224c7d8b2a370213bc54f04ed30961e7925a983b0da47274b119622322c8888e3a971b07bc2ea4b11a2662e34642457f8c1615fa583c3931f9527ee290846493e73dfc7ed45298a5227ec1e589f295e34e447c34ae3828e4daa134c26919911c0687183ee85bf1c0406a82de956f2b1c56e8527159d2a0672584be94f3310498b47398ea61d2c1eb447780aa11dc77b438b87160d4439c86cb02d128962478ab6894b185c251c4a5094526860eb851b0559128e25180228b3b32cc2ce8cb5089235b24c1cdab1b4e16546c6497797224c1c2f4496d92da31840958c1c92db04a40988d2092d733dc6a88137185524e6036879e8a6f2b8c58383cf16210d5629b83551271258e7568650927f18747c7493780a2014c6a749239342220c4c1897707f6244244ace2326a23762236c46d22e517a6014809f02660172243c36f04160bda215c4331ebe4d2a1f3c519090a097a13bc3d1236a0bea12fc461225a1172086c373129204344b89283276504361b9931112de08044b4810d12c612241b7892306d624dc15a86310a9e1a143bf916d12a908267428fef085504361b7837312460dac49b82b5040225a432d87ad12b6097c4aa8277097e121c3088497093217a44b88631112a25bc2bf810d0412392a13bc36f06e6248c1b58937018e13bc61b8f150e2e1e9c4aa87ad12b625241f3893f04ee19d49a08972927f0dcc3d6895b06de248c1b58937018e097c2778c371e2a1c5c3d38955211a25c4538918112dd2256538854f1d8117a621f938684bf0dcc3d6895b04be13dc85e88950f424e1c4b8895507ce17a244ac373040225a412f848f06de248c1b58937056a1cac44a854d0abe1a143188970912b0dcc3d6825f09ee42f41b7892306d624dc15a89490baa09541a9837b112a25ca12fc36b06e624dc4a4896b04be0de4512893084bf0dbc1b9896b09de30dc43e849712460dac49b82b5129208044b4896d04be24c4840871f0e5a24fc62f425f86e61eb44ad865b12d6125c4aa87a107ce17a44b8836b0cb2191c30b825f059230a212fc3730f5a256c4b5849712aa1e841f385e912e208c432c83b1258a005c12f45e994e2083c4b743e78ab2157c4b78a7112e1097e100837312d6125c7c383b106de))) (q (q (ReplayFast.packedGroup 6 0x161c00f80f6995332a417b4d61879608226a0c485263d34f64a28163159534d63128627158927be0b989ee981b0f346064d31868e084c0f34a25a536289239ec5390e790ed61da82130c2615f268ec4ef2479341e10390e299f314e43874ced837a06a2675c2010cb917e616c85f90ca116fe8ba85bf1191336e09186bc99af143c0f64cc18cee28c248cc673156504f609e84cc877f35cc1df8918896305cc576413d827a12c205fc12303824d9405f81b326aa0bc262ec23325d5302e28b81ec8abb0afc62e43e18aba0f824d1c33d1345301e3168c0a89330c9c8434223890a39920cec499180d05360a6819d097603e2047c053011d026e04d822288db0a54236400f883e003a135c2a304d514ae00c852a996b02946764551990e4d3a1e3c3c70aa215c2655c67713a932a60258fb6994b38b463b841b1c51328e1e783cd11c9126e30a849b09324a141794a7b879e0f3453d432f8c9a19dc339916715ca320446a8ab30c520cbc6804ca1865e3942649c2bb24512ad61c28758944b289455a40e981d2147c1564c5d868e0da465192e885130a24119801920dd305e15885ee841b16d44c4407d86e601f41064a2385620dbc06b8e470416305a10bc36f042d26264c48a2295df317412843378726324c57790af0b6a0cdc51846718a7219c2528c62514a1324e57785b518392bbe1c98aef215e0cdc5194c87990e0ca419689de990f28cc19989c6990728dc5648a750eb22352357c4790d5d320633b8673146d2946313862914a1258603a896095df0cb419788d087c312141f08f571cca3bec2c045318a1e14c2143caef050d14de1e585368a63182c2984c798cee277a62fc4850a72257a3fcc7f921ca31e42118c8298674b4c63484211c2d3076196832f119d288633b89dc92c30344000428b86d62584143828b0c1244c48dd49c5a31e271419689dc872719bc1c945318c2214c45108ca098330dcc86e4c17a3560932609c6270c4a304633b8ac497734ad407b4bb7808a01240d741d183a206ba10ac55721920ebc91c4207842a081c0114b5b829a152a574c5271d251cee754865b1501102e33b922b22ed0e4e1c9840b0ab61cec5744b5386ea1c9a39dc55716a5102e1c98ae90c8e428c2ab82310e760f74205923895ef07540ae440b9472155c24283b315ee102c4e64b018c3615649604afd94020ccc55f4117822e0c5a57bc57b1f6615f2577d1bb05152ba6339867715b616e455243938cde0e4a550c5bb15410e4e1c98ae58cee45921c9c6770b6a0e4c551c67315b52a8633b8ad30b722a7a54ec2b11a392996287865c948329043398a6494ef193427a4a6595fa16e45a44a418b6a16ec3398b00947f0cfc21f4a3d8c2607bc2e84a3b985202e42854a398bc617b250dc3c31d0928466ab812d18d11c8e2a285ec872719dc1c9867314210e4e1c9872294232a942dd8ad693d702e40be48dd91ba3c52164c2c9263927a6508833315ad26ee24480d516b5268e1178205049d263e10882ce8ac31214640908f182e01345d4449f893e15824a8c0b901ed24ee0938ec6926705cc46d9294925719cc3ed4911a0f2194246dc67311b523d61b991b891b705cc3edc67715491d8e28c81ec8c03148467544158c02289c300841514c9180647a83791436290a2d9c5b31fc90ef62f283bc82e705cc27681908b3f30647be860f037a0d8229fd1ed244d0d5e15985a2832305cc0c8835709de23821abc19102e619dc27788c4832305cc27085170b3e049430e8bb906ae491430090070ec62a8c4d1853f13da072406782e10e321b640c8807519862b923b1c6771536263c4e9862703fa033c170871b0fb61d8a300c12506ae49142cf81730c022a8c4f68a770392033c46d89328c030d5c0929245177205cc270859f0cee2a6c53289d30c4e033c300892686af05cc28b81ed06ae22661b487268f231e4427f435797720d5c69681730b3e29dc46d817309c22bcc57b848f14ee2a8c30e8cc31222154c3218aff18be29021abcd2d02e613842cf8bb90cee2a6c3138a65153a058c1ab47638ca218062da8ca486af05cc2708a9b153a123c532861d0bca330c48885530c16190c55085d1144e153c12a82bb06ae18022cfc89912a232a40b984e10c3a2ee4898893b25b232ac2cf8cc11a8249ac0fe87110e3a1d8c3ac8aa306ee1c8c4954951995205cc28b8d3c92770cbc1958aa292570ad433b85a3154124462f28d2d19860ef61de8cb491332264337c5390cdd226644c8a2691bb058c92a48db82be058c46d8af6913319dc52045758aea26ec195889891b7125c9b3459fa5622bca215c4f9085516762ce859f02621e4e3c988db088a110c66b48db9c1e112466d459f8b3e304c221844918211e4e66e8e1d088e384237bc1bb183106b678e81ac8aeb0c9419888ae8a7f14fc4f6431b863615d229fc1fd134512d67c28ef91fc10efe6b991e282e712d430c817315320efc96c894f24ce279c86b84f31476139c46c8ae907f707241fd44b582e61e4a1acc35919690e3e1308cb482f717947fe82610c26182c73b81bd0cd505ce1c784e7071e13cc0b98a9b071e18641df88c525b224ec8ea852320fe435c5134173871e139c1c784f3071e18dc1df8a7d077e0e3c51f84b523aa148c30c8519200e12145db80f9125627ac0bd854302e6236c4f481c90662) (ReplayFast.packedGroup 6 0x18ec306860f097e0bcc209833720b202fc2428e651df63d5a05fc39523a2255c59180bf1c0634ac63881370ee902fe4a6853710d206e405f8549197525364a7894d12a52c8e5918c7108423892591c427083231ca4abce291a5e382c6528c77026e14de46c8d6b11bd0cde5738414826b022c1b4837106de30540f58c431266196c09a84851cca244c6c24135926631141ca833712262c8c2fd849f1c0634ac09a8c1d0366255a24fc355093e16e429b4b23926631141ca8b231c510cde4998c45072a30d404485fb066e380c6958c71026e307219bc355084e0cdc6304c35926631141ca8c57090a4e241f98c3498af24cc62283951646380c6958c71011204dc09a8ce1270206140d88d7c964724cc1978354826b33847018d2b1b3604d45914c459b3213644c683cf1871310e0f5808b0cb629ea61cc989187e02444c6902b059a328464044b9a45a31720f5d32901160bb41b881eb0a5a305468741eb81160bb460a861f01e613b4270864b25d601a468784b903d530c6109821107d20fbc1d883e6982b022c1b4836f1b052e366188b8d026a04bc67b4b8d9a1604ac6a14b23830e4e02573c98d1312366426c875702712b7e0dc81c1226d29ee24d84be948b26341e784d8943f36746ff839d1c092876109914e92db291c4b5c6771451022e30f92b30115255e701812b1ab9238625185069147021c0d6486992da25aa3edc54f0b2e40e42b943c18b1616246ef42ef8c1a182c1e0422585de089471284231c550bbe71682ef1c5d1ca619f84388df34e0c0ab81ae870f15949654139827221a204dc475013504e61c38385143e29aa045c1390b52022a2cecad90cea2d3224fc5b90b762c8a09cc49f01160afc30f81390aba1be41db938709d213cc325449f827213cc04592e91a623a8c30f8151222e0fa43fc87db06c319cc949420b98ee38bc20f8e2c8117022c3b1808b04160bc21aac35506c22c92045c13909e6022c10992ce8117187c727808b15ca4842045c933027213bc1f4861f0cba143c6c1849f01160e542ce85fb22ce0f3c71445fb8b7616dc1aa85fa8ddf01d467045fb99c22c544da807512e116764998989041a136452283cf225246522c3c6751695137e8d88675133a01d455844d992ae4ae41bd837f1439127e108906486c30f2c1e78b1286ab0f341e78b0885ef143c8e4420d931a083461f42f1856246b209ccd0d02710bbe20b8e28844b107420c8e2682730bbc45184e702720afc97485fb03ce084410993270c3e13b407b8c27193202e4208836106ca4bc475a81b51c9e1974391850f0a8a172c11287f90ee90896112859d188a2b7a177c139057e4ba42fd81e70422084c10293270c3e1bbc07b8c27193213d405c80ff06c2127c75a81b50466103c727865d087e151417782f111c219cc3ed42f18f7e2b9c61c82ff18ad0bbe2ce8c45196504e699781390c3e151c32e413982720bc4307865502720bc416182f7040a084401182130dde187c27a893306aa0bbc72783e886ab0bc4307861505ee0e5430f86bd01220d5460a8e4f23a232ec39443558a5e3f541db84de85df06e426d8083222e0d5209cc6ef09b240b42c384d91146139c9b286ef072a187c32a860f05de084407b801f082204e488b8d96948b153c2b88a71079e29ec5228379154d136637784d904263edc654924889b31bbc2c384d90a32187c88b8eb508c913663778933188613d430f865d1b0615146cb84d1081e13641f983bb1719310e27a852d037235fc05b80ff0c2603dc00d8c2b887e4b2a377c5171b1104e620a877502631bbc0988139025e30aa098cd430262310a6ccc9890b6e26326cbc395186a31140484d839ae2157c9c385e31b6930764838c1d116d1f6e3ed8b029acb41f49654c29887a30a22fdc1b9037e0d821aac3950bf60d5461a4d5b84ca35c4687c233049d2cb65a28a631a1e2cb2384cb3b162e2d2c596870912e5343e4b98cb9152910e621c85d498a7314c6368d99025a356a686d05900d200f417b4d039aca105c6b44c458f7e360c6224cc59aae381c1808dd48e4b31543fc433998721efc57382ff06721c92007c027001d316e03a8cc498ab12f49964c4b989604cc0968cfc986b30d462a841b084a38aa61ace2718e2107c7124c0998b630d224fc55f093d17ee2fd8c09083632f40008d0d0306340a24fcdf3093e008a686cd0d0836343a6c2c45d07e61fe26c0c01f07dd334628f852107d1333e99b8c3498b735bc2128d6498ab31cc20b8c748b67178c2d94c2d999e3142573cc2d1b022b9a19ccd830671311687c8c45025e2b9e87b8c2e8a3b14742314ae195c2162c2c78e1a95c337442c48dda8e0b1c1462a858918b52b7e5738ae10a4e2b7a667cdd1083e375264ecf830ba1326e0258bb89933012c1f74c57a55a22ea394d3c310f91c162c587048e4b0bfc39243399eb20ce439486951f76333c2128cd098a7326464d4c39993a314a613c01f003603da392c3391eb21c946138f4f1871314e62b8c53082e315264ecc9d084a107c6f14c9d993a379a588c029004e00020e7c09f039d1fe63fc8b109b0704c46c08c2c988b31146164d81884a106c6b34d77891e3602619cc331b091efe3df8d831aee31a26c2cc6d1c42107c70c4d839c82105c6314d8187fa3d826bfc2ef05e201247334d73879e49848b645878096)) (q (ReplayFast.packedGroup 6 0x406415e80230ace03cc0718f830929159e06b80230c92052c7e682bd03163f440f390190a5a309c13286ef0ace1c8c39286110a5a0994394c7290242406a394c1c317fa4072392c43f0ba51c8e4fe939125951bbe15e8f0a8acf196c24e8697203606e407f402381ae062c0f3901909f603cc0718023094a0cec12744a59ca6327419d83128047035c0c5901909f603cc0a58023045f08bc975402381ae062c80c84fb01c603cc253814b1f060af47e881e700464b2c1db92eb094a1c9449544fb829629da252c23d0be5052e06b8fcd0316406415e8fd103ce263c06f814b03e73e0c154822f03e6121432d85ed0b96097a154cf830e52008a125c98f057a187c154822f1f0629e20a5c18b03ce187c06b82bd20323f447e6865b131e037c21e814b004208bc2b384a5087e092c2e744a5822e2d6a0a5c4a70316079c30f80d7057a40647e88fcd0cb6263c07680df02950c4e2f582528297099464e843d0046170c85884310296045c5ad824b8bd6092a08bc1c3022d052e4f580c706260c5427d85eb04a6052c25281c489f7031c5ad84a58a4619348ca84fb22cd10f67c184a50c1a28ec21e8023045e045c34bc1bb0386141a25cc023087a170a253c66f01ad08367e6865b2032190c2f28a8f057a187c4c780ed01be327425c8e5303de008495f820d094d035e06b80650d2e1bbc03285e50316079c67f82f30e4603cc0718c9d1ca64baa391c5e50fc629da384c3bd0c1633ea377c06503160b0406b85fb80ca187c2fd46978bca416c343d3410c1632b22fdc5e50bda137c242851d877a182c82d934089bf17949a1905d0a7a361c9a042c183ce179426f8019003a0b0464e82f31ca6054412744df83ce179426f82f301d6037c1328c9c89bf184c67d44bf840a128c6149284894b12941178f0a89733e0c01190b125950f6e1ed90b1010614720c5c18b05d70cf403285e50c3e34b428b865d23320da417583bd0c1a182c25f90bd0b9d0d4e2f283bd0c160cbe9a08a3f0b9d0aee288820d8a7a35220c5c33d00ca4a0c2f280d7068e0c8c6968d750fc646640c589591e4619dc55c8acb128a233c4cc8d3d18b5062e0c58a510ca21f4c3c0820d0cee24d445f8a69212e29aa106c78114a219dc512820d0a9e1a1c517892914562d54456420d959a2aec4688b55128d062e2dd88da81af0194061c3690722167a05fc1c90315019650e80c3017e01940458349187e26341a38c0b0ec624cc2dd832e818702fc032808b069230fc33b808b00ca02fc1a48c3f131a360c1068673068e030c5598933079a30e2061ca3700ca29d419b80bf131a022c1a48c3f1b0626242a7820d059a0d1c191848501862b4474383c31871030e61f80c322ce138464981388187122c87340bf80ca022c1a383490186035c05f8cd7181635d433a84b8817f035c06182bb1aea022c1a38349121e25cc4db8a6300ca2a541ca83230c3e137c58b807506a6465453282eb0bf603448b384e1192202fc84d8adf196117ee044800089bf243c4b98a630646121428c8353232a10ec12f43538d2e058c068936122ce1cbc27087210eb22cea15dc6750185035e33b80c380ca022c1a486ef15aa28d453982bb09be035c66b8c0b04aa2b3c55e893301860d4a26fcd750dde022c1a4894915aa01945398add146a0d1c46983231b062b642a785fb232a1c2439787330e421b643ac8ac709c203fc8138abd02be137c068818e8e1329cc56e8a3515aa234c8bc936104aa057c07f810f158e2ac43ac871f0f4629c449945fb85762b74317832302c64d8439787210f761d6424585fb158d1bbe032808b068e0d241918d750ce6235456b8a75146e252c3778cd718162b4465c8abe8ddf28dc314894b14ea360c56d85b50dde1cbc9b0815f02c6465407f891119051bbe2da8a370c521f5432845fb89c2459a25ccb2d121d0ed630f913080cb28741b4872701160da430f83b500ca09043d243b586d2187c53285a901160d241da80c7097248448b391950b3a4a3475087850f4e40ac2db92948973022c1a383b50b5224ac550832e89371c8c32e43e3a1f243a42128c96876b157c2f1938701162a0c2d6433794ea0aec51b42c38cea2b6210cc21906bd04d64878973136e2b740e48708817f2cec487810514c5026e6258ccf1845022e05f83b501160da405f84f31266196c1b8836f026a0b0c489806709360fa419b8395182a0f8c20982250c9612e412182391d020fa41128913028e150404d8aa10bf6127c589896f0dde26ca25cc4b9049608cc160815105e512e61b783690c3e17ac0a882f30c2a28f224dc4851cca2ea412f42c3817e13cc60a83e30c96022c1b4837106de04d419b8933072a104c17283e918620b0c30f82e70a190f8e27480be866f24cc6c184e915cd0b965918ca4813738b46fb8ce51c0224dc04d8e3085870bcc30982c105861ca401180671ab507ae2db902a826f0fcc2078021070d04d627780bf817e07ac60a808b06de0dc409a8f75186204da0cecba91cd904d627680bf03d604d41f1819d182a022c1b783710c3e1384242864b09364b2430b85ed0b8e0f9a09bc2f30582343a09ac0bf182a3dd409a83e92496084c687413589da02fc0458c15026a3dd47ce8d0f0c3e4dbc1728ce909c2192a09ac213261612e205fce5f03d63054045836f06e20da432d81350caa) (ReplayFast.packedGroup 6 0x249403a89f68427304c32842118c9a490a106c67714ea278c46a932b129508162ac90bd0ba907ce37589e283cf19bc0ae417d8cde490a0aec64d2326459c09a91768297054437c413581aa17dc8c18650823f035493d9362823717949a240f38a72479a076cf211f7503ae09c841507fa2622073c4b920fa128c1ae850a81c729bc8d840df896e138495d40c38ca2189482a4065961201d44d44045808a3efa006c00d14a618c452f400d8c6618d459b400b801a039c005400d80160cf494180648017002c86b800b24ce0192005c00b0b520032005c00d1caa030c03280df01c60cf4152800d0016047c24a40df801a187c076836501da00340618065054a0af47e680f301be03ac0f940f381c613d2076c0e3001a030c032833d054a4064102821109ea05b412540e381860194152800d067a046c07180f301da0aa4102822e8237030c032833d20320814108800d054a0af418e82a881e34bdc58140c399860032045cf750499008e3c684cc801b35d400680f10186022c15f802303ce08141b482110c3e29e410c85c90935008e078811b0046499c08dc00d01e2079c15f83690432084c08d813507d2030c04584f50aba15142f684130b960bbc18540c38186003209ac11b01e2003425d92e88237187c868800c8047435c045400d81e2083404590d701e2083404582a5001a008c24e82c88047008c08d80df01e2083404582a5001a263c09a820520b612e209ac0230236037c078820d011600344c782bd0c3e3f3432d843c823703c4106800d0046022c754865b2032263c25f82bd040a128c0bb8f768047046c27a400d841a03c404582a50046192409a800d0016309c29682bd0dde0994392852d184e099461586110e510036078820d01164064108820500463aa400682bd0c3e29e43a08f82826b1384011411386aa248a011c0f1041a022c81a8113026a0bb430f8023046a1e92011c0f1041a022c1528a1d023604d408981370c3e0bb432e808b040a0a9401184f5024a0fa44f5939305a2151c88b81510286099494a82bb0f7d04d6078820d0116046c09a82cf21ae13d209ac0f1041a022c86b80f1041a022c1528a1d02360fa40898023026e13d406f813504ca327494a815106261fe209ac08b09ea05444d1411380460834078808b054a0af480c821121ae046c50e91d1026a052c308860b1f06044c98d8f76829703c4106808b2032081415e82a50c3e4b2c0a590b1087d052e078820d01160a9480c82052596052c00f843e829703c4106808b054a40641028023143a046c8e8821121ae04d40a58239046a0c542f9854902b9052e0be91d1026a04dc1f88265193a4a541aa814b02ae0bac8d8414b9be21fe209ac3470cea04d208dc20d0236052c078820d0116008c15290d7026e046c07980ed01c63e0c1178d6525d6129494a85f3047a1fe208dc0f101160a9450e8ea92032196c1028211023629ea106c4fd01e20834993860f19e1083615780f105ce0b0426f820c85cf187c17982c1855e03c42fd82c085770f8c1cf8338855f0abc07882bb05d20b9c1788cff055d0aee15780f1090e33fa157d26709ea0aec07893270c3e0abc17a852d0e110bd615780e301e63e0c07893270bca0cba179c64307790abe07882f3264e187c28e40f181e20cf415740f1867a0194078861f05ea0afc1a4849d0a62468a1a4c2f5057e03c419e80650c3e35b42b3434789f6234a17ac33d01e201947e581bb01fe0d4a175ccbd1a0a0002078c2eb05ea03c41a3834909e90bd617583b505e90f6e8698e3e85eb0bac1b8851b05ea084445142f585d60dc428d833d00ca0bd430786f707b606a2175c2eb067a288a2b3c43f00110d4e30f835285d70d241a382eb09e913ee4ce89491562258455e44a78a8647aa1edc5431d390e1e2e886a30ba5008e01182a5055f01940c5c5e5182d008e50e818b0046039e941808b01af191c1188ba28047039c2d480e70046035c0c582af023f05b408f42af81ce008c108820501ae0af40c582af0552038c18ecf57046a0c721b2c2ed1c9d0c7608e87cb178a0c5a073c0e71132008c102821101ce035c0c5811b0e76052e176872681cf062c06b802301ce0abc08fc211040a0af430f864914f20c742b2811f2509039e07388990046039c10882050e4e196c1768a8107da4dbc2b340e78046035c0738211040a0af40c5864d0c3e0e1c1b492e909ea29e47c180b906ca17240a543878046035c1088205057a187c1578a790c220b2609b89cc855f29dc073c0e701ae008c0c585a9042208140b6824b01be0aa2125c2a902260b24984931282db08d47ab40e781ae008c10882050316039c75180ed1d52196c540811b87da4dbc83e838680170af4157811b0496037c00540e7894e008c06b80e705da07d430f8a6502d9039e25380d7004607d40c592e91d52196c27d80e702db0e4c1ed40e781ce084410284a30d2e05b425f43f19ef20fc42b3d353070d13ee0c5802301ae08d411c85f30a924c021edc6730c9a2b9433b919522ce498c559414b846a17ba011c0d7057a062c30f90191fa2052c01184fb0c92125407980e307b6228224ac2bd1fa23f3480c861f2332125429686490cb6159c2e38a791936010c23244fb8046052c06b818b03ce406427d80f301c608bc15445678cb63ad42304495a6520c4a011c0d70316))))) (q (q (q (q (ReplayFast.packedGroup 6 0x428c118821486a71ee47c8857a868f0b142bd857d009a29e219ed07d08c106763238f0a80ff0dcc27781d70102121403f819d04450ce69ab9340865f2ca406a8970862719d444b42f5a3f240aa087d0d7021d0b4e1e789f082fb0ad419e411193ca235c1988a96821f0444583817d0672043c06b800b06ca4a241a992450b6e0f3c8c98675205647e446941118cde0ce4005928902fa0da406b83650c62153c08783530912464c33a88d3218e1dfc34282d3065d043e270866f021e05f419c83470016145c30e900707c60d9494483690ad24b6461b924505ea121408883571d561e343d1926d03fa464a17ac00b06ca49142db83e30a9e226c17a807523260a8c189410f867205f406b866f00160da41b283b5021e0d5c922848f00164a24293854f07e21e3a087c00b06ca145c30e84970cba0df417a810f11350df600582b106fa0dd217ac00b05ea49121f8c2b52325043e242843b021e1edc1ba430b879e0c2a1f1c99d243625ea1dac66514e50da650388ff06622b1a1b2c90b15b20cc450943579416240c1988ace86a723ec55e833113fd0d26162838d1ff50d1e191823122a206fc8f243398cde13a40be84f3252a05f427780d7067213cc00583cf0b3a464c19b832f0a9e0b4c92e43358ad2044c1e7856112a90cbe2ce8337066a0cbc1b0433d83fa3bf219cc4f322cd0cde9d18ac6866b2c0c59d8b4d065f16dc6b9430b87fa18c47428e930f0a148c3d8830b0cd50cb605185db1e310c7e1628ffa863b3e1c7988462862707f418f40f181e22d32177c64314fa0ef2024c049043505f600582ef0c9a05f2177c4e9001615a446d831301ae19dc33983cf0cde0bbc17543138ce613bc3378afc8617175c38542f18c4646ca177c70d15910bb61e78bf285d728541998ada85d30f3c1e68aa6822f045c3874277890a09dc0ae82b1213e423c2e585ec84ef121413b42cd86da4bc44af42778016367c13b40e581323ec2054c0a9014231a203fc0e500fd05760ae867305d20b06326800b0de10576005815c857738b42ca8de082bb057410cc5bb0ad2236a0c8c2c1059608620aec19119860aec0c8864d0ad21464087820d05d60b340ae893f0402236c17685d7232a19cc33b8adb066e2b242a78d7685db12148d042eb890a178c8d0420d86d6098480386090431043e2428519087608347438461008e09fc08781770b850aee15d82e99986064215dc191090a09de3398a390575044624b81111d0d0836289843b193e181c3d741918ad2002c0c889bd041a030c0fa896b056619dc2d181f3155d08360c88caa83cf18a432841918cee06442dd80c302e616d40f98aa28323079c339864d0de2179427e92830bda0934643819108f60f34106875d1c85079e33981e7018609dc32685e50bda4a0c175819084ef07d464082b30b462b6c0f9d08d270e178c2af82350b59079e4dc86290ce6278c326928305da06420c5c7872349030e8a780c3026a19dc5564135801619dc061914f026a19cc3378ad6826b453c061867315ae04d40c58998826b453c06181e7128a27143398ad70c9a099c03a8135146227744a28d2d03e64a0c55c8a25153e127c08f4135a29e030c0f3894513ba271413380750c9a04d40f9c945011213bc51889dd1586233c1a680cf020a00049b28cae826b04d455c41e7a29e030c27e8ae48187079c06186770cde24620c8c1911549079e0f984ef03cd07ce33b86730186035c00580c307261934337916703e609dc56d41e78ce6079c326800b05e24a220f3c00b05de18740f380c30726145c33b893d13aa13bc27088c715520ba406786271322249c8038a6685df079c06183930cee24f4553800b026a27520f3c00b03ce0bbc54780c285df030c0f38393229e19cc185861d22be19dc8bb8517200e267c17790ed019e13bc46a430b81860e4c0ae42ef879a236a0f3c677229e0bbc0f3818b0ce61c9c158820105ae236c5648adb05eb0f343b08a7083cf030c1c981e685df0dd439382ee85e707f44b142ef81860e4c33982ef05e319bc06142ef93c6267c55f81f307a243b2126d3cd13b20cb44e040c38c9a002c061829d2476453c33986f11a5a4a0c98a855103220f3453887a90f0e447c68e40c3818616ec8a788da8187030c1778673049a4a0c8fd424d801632ac8fd85e51a5a1f8c12642ef953a19cc177855f270e178c2d6908d01124a0c11d840b19bd0bbe3398a9d0016453c15d85e502e61f8c52882ed0cee19443e987a30b9a29c44cd42ed8cee277c7288a708577193433b8c8123262b6c15d899e8187002c33980c323f6179469687e30aa632ac126c67714a228a4557824d0a9e14fa126caab091e2aa2061d14f049a0ac446d908d018617942f882eb88f61f8c10687d3042508361e687a30ed64294225854d2679030e005915f01860bb433b8adb14e21eac38d8f1509de1baa061c00b01861f4c389820c849b002c8a78d8306ea1c9c12685e50fc6294433b8d012406275a126c00b06ea1c9c8a782eb05da093433b8a5485db19348b78a7485d7002c8af42e983fa0cd406785cd05c21f4c38b86510f4e49fa173c8eb11ee0f2c46f42cf994614da164c51511c10b062b28438857f0a84357408f806a023a114c17f04510aee0fe8356849b09342d342af887e072a152d08921b509361e883cd0961092e1e88578845f) (ReplayFast.packedGroup 6 0xe2c12c8dd102da01dc0dc8d7880ef009c6eb809f0306144c6e9815f1b9a009c6eb804f059201dc0b4cdc9053205a203bc06b04ca172c1338ddb00ee0a847694259816e2efc26d81b91af2060c2898dd3076e447447c85ab1b5a172c12c8dc8871702dc27d8dcf004e015c84c84db1f0e10340dc8dd3045a35e40bf851286a3068c6658057038e0cd40998d190d4e02dc09281b926ca3f3c2608dd102da0b2484c804b097a002c07d42c99af2375c13e8dcf009612f407d92c9074a0ec42018dd30ea613e43b2843684fb0e9c201875b0d322f2a0d1c6130c1e015c0e383350266346435380b7013e013c0928bbf008609f49b28fcf0342021473f8bb9202e12f42719099126506865df81a30342197213ec1b91af201b40df8dcd0086375c05b82f9058a0b1c15e92c7024203d407d83a502fe0b2425e82491b920a641a88169150a13e46e983b71ba205b484c868882d30d440368edf06a201b40b4838b0d9e4d62124c26504f209f4124455d9b96362c7aa8dcc8a9b061c76793328a8f10746ec43a1828e352a1c8c4271bb10cd60e086a6865f2e2c32e431f83fa15cc8448f1083bf09540ef42c38c72191427a4273877e23644a780cf13cd046e09480ec80ff0494076400d80fe046c4b8800b142600342b2832e801b2b642ce800b142609cc59484e11a5a2cdc5a0848f058607d49528b470afa19bc2a68a5f001a47ba161c59d001609cc5948a130b520b8438c868b09c22cdc56c811b12e216a4277890b039204ec082856684e72b640058a13136a046c4b885a905860b8438b8719034e1e1c18f83a103923254139890b162a01cc274822314362cda18fc11b12e216a417087190db22d6458a8519090a4782161c59d0016284c2d481f5254a2d1c337858114be0f0c8e2411b82362a44161860925b10b0e2ce811b24fa2a4208dc07f05862d3433782c3169a002c50985a902362d1c9528f110e221cac56c8a5f1c9209549a0860b19e1046e1618b4d069e48b4132811a80ff16742f2807f06ee2b642cf8a9106f20dec52f90b9169901fe18f807f0722167203fc56116522b64548854702fe146c8988d7518320ac45098b470aba075c03f833507d22e9c1d08bd08abb0ac459485a927423c54388872b1f4a0954644909f03ea44f42ae45478ac22ca44b885470b5a2a422b0c5a90c3a145c8038a910016284c89885c312e10c7e2b0831f1652187428b90070b8e07b450945c7952225c42d485c38b861c442b28f148b871cac73c815f02c62d0424b93670b390c7e57f856112e216a4254800b142603542d68a91063e2f645c2815301f10c7e1b585a914ca393c5a08b1509160f2c08f831f14bd16b606a85a9264a1c4438c872b0f0e39e40af8163168203fc81d8b368ac3037457f91310c3a0ac45f4856107d2127c5f345a9821e002c2a8459f8b3a0e4433845678cde297a2b2c0cf09de242a2aec7170e321e9c3c390230aed151e0058a128a7f30fc13b898c8a7b043c91e4537926203545254533821e2712298c10f049a281c5298325158d14b6281843e8a270ea42238407250201e227dc4bd25f10a2614484fb1a0635ba27dc419083a358a144cd691ace108c6af42879c8e0a24143434189f6002c8c984fb046e0d140058513068247dc50a434180160d042db91c08683002c1a089ee8a3b14ac1194513a4ae08ca285c53d0dcd13ee11d934289bf002c8c944bf8c9a0e4c1a644b987ea12e411e824315c236fc6ec87cd1c4512e6637858918d912c615084791e8e199c2ef44a58e261e04252449b89362a6a252c2db0bfe485224dc49b0cea3a6c57a44a38fa607d4841449b8cee2bca24ac55f270e3e1c8be43678cea22f2117cb1100bd081e117897c83cb0b2c1b341778ab23f0c8a78495217a0ec45cf913702ee081a060c61703ca03049a944959f8614cc85e448793a2278a231c05500e211bc340444b835e06ac05c936c815702ac9cd8d82887b319c63584f9187510e6087923a87c7146c82d836d21ba0f8c0e98bb68817043c2a843f183a63f821f1c1e30016086a004c5e500121a1c29e8d491efa14541c8905b01850026004800b0bca10fc1c3802100364624132821b0722030c1b6859e876b07f41da43e183fa3ef218dc31b08190ed600589c8873f002c1a6437d838242a21b4c46708861f121b2cedb0ea2131c23a8b9522190d5e214841d18e50d4e0b98774802f005c6c042eb9a2231240948d44842b4ea44474211803a005c10d416d9ba211d46eb41179a4e348c20b8d24821f002c08b93110422043c86b866f0ce605b2108c117262219bc86b810f15aa19d40b6c9e91695045e10884e9042205b4326832306a619bc10a80dd0826045c04482ea81cf143c0738a6485d70e4c33982eb0cee24ac2058ac907fa33ba1a9c66f02da043c57242118cde08440b6c37d068e0df4337821506fa0d9486b832309ea045c8c9833706a603748b38089252e05b494a839f235e46c42ce8c3d06ad05b694b9295091246bc8d883cb2439045e8a781d502da045a1b2c37d09da08541a984ef06d219bc8c983e109de49141b283fd07c64a249e0889b248a037461b8089019e01d40008cef0d6616046739059084e303a1bed0d7021e2b5433a866f16950d5e1fe80750796000429a8ce6868f48b430d8559068e48b48a78b0125b64d4c7e142158c8e)) (q (ReplayFast.packedGroup 6 0x9c68c802f00d611d402a8013015e06142a48d8b0132227c7d78ed10dbe099c365816702ca13dc1a78257087e0cfc6e440bb898e02d60dc8d4a8163352c056910c8097131c1d0403f9e6200fa021c441088a0fac0238cca807f37540138d190026373c0218c512662028c34a86e3007e11ac6eb8543037a362c7c98d78807f004c6ea8c5126621a643be84250f8a120c22084491b9600fc66540439b9e37540138d1900263e1c2068dd30036119c2218e691b16029c87e8ccb13e605fc372402ba6623cfc1b44027804e2efc05e802b0086373c02584bd075e067477993210176146418e840f0aae37ca021c33b18a200ac6658013008637542a08dd70162374c23883a9088e03dc05a876681ef10d46e940b58d263eea058c0bd004e3e1c27484e10169010e05e833b18a202c423584671bae4e646e9402b804e0cec6288013177e3ad41ff80f71b5a00ac0218dd50a92150422891171b16375c6e9828304fe027c23880711b9637241478f668087009c1ff8519017a11ec02184e1097a1d0a021c47b004e0ffc28c80bd067631440218dcf08ba02c423593991bad010e07b8043017a0ebc3808e5c81ef009c1ff85191d6a2efc14240bd867631446e880bd1baa30b423480a30162373c25e80f7088211f412c877881ef02c46e780a3004e004c7f8932119960ec45e98dd30d3211140b040bd9ba20cec62885411bae05b46e780bd028613a41018d4a817b009c7998ccb097a012c2a08dd70a92362c2a2801318aa254407b844f1af202f46e9818309f221da0b6c5491b1615046eb833b18a2027c0b68dd100aa004c20d802d00be1a3c34a86930ea20d943718fb51a96073c260814326ca06fc3f8866f1b9a1a041c088e28163009c009824926623cfc3e24027804e0684665402782fe05c46e781e318a2064c6c58027042e025c0098f9517a5009e0138d79032e2efc88b40278326362c0f18c51004e025c0b88dcf00e6146c0bf801302be227c0d586e10dbe0dc434986bb0d3a2f4c03c8441042e004c25e85410d664c846eb8143075e352c6e880b12219085e85491551859064e0f181711b9e05fc0c98d79042e068a163c4db1859085e2a48c511baa3764013801308520afc5e98441088a1a3c6e986c926ea4dda0f1c17103c6373a0b8c217012e05c210bc33b02fe004c6288fc91baa15246c581cd042e1b8215fcbd3012e3f1a15ec1b71b15018e628801300c5042e3a88edb08060044085427d814e004c7a6877884f33fac9bc425998a2004c7a64249888211241ff8cca845b06f46bc42178d263cac6ec42039bb2131c210849a83c7054407a419d801603f20cdd3791a95018613780ec802701846c58013016f15246ea403f808a093a009c013024a3be401f8dd100c2362c0d98d4b036e375c26380b7002611ec0928c51185a04a468c8b0d1dba1d8c07c84e1093502de00980611b16066c68c80b7024a3be4009403f8026049477c801300c2362c0ce8d191dba099c628803f1b9e00b4051804f036e375c6ec846b036206d46bc8dcd00da078c6e582931ddd078e13c82990bb906760308d8b016f02dc628403f802601846c5803f1a3202de09481a2807f0ebc092819b1dba12f464c821701f1004e0928bbf0026373c01f8d4b040631440948d19009612f405b83af1e62326473a840f09a2155c1c492b509f502de66580611b1606c46bc81b71bae3744101847b185a00fc6a584c703c6374c0da8dcd033a014404e806b1bb202dc6e68d790b961ac46e4420380c2362c0098f851b9d078e222842a816f376c57082be807f01840d98d8a807b02dc27d4033813a1bf403c4013802600962118dd88027332c0098c51089202740308d8b033a11fc012401399963c3c01f803d1b5a34646ec856f089200cc0f186e90e9a0f5400983d883c701846c5869f1f4606140ecc1b11af1068e0d98d4a8027004c0698202833b11ac03bc1b71bad01860308d4b024e01dc68c417186763142030c1b900c23144092807702d307046eb8d1901ea373c01b8d790302071c82c8ef90016332c0d280990a26374c6ec8dad0382373c2b781691f0e374420c858112a505a601b84c109b637440b683a708323ed41df873881eb01049758243254101de092806126523142030c1c7024a015c09986a71a3202dc03b806109b63f3c0ce841280c301dc02b81c7066a375c0998d190d4e02dc04f81251ba2068c6bc8061016a12a425e91371b9e426401683a7001603d411680431996060c28985e11ba6110421f40b5801603e2030c00b037e4cfc05b805709f6373c84c82bd02461afc17c92a9063205c4310863d09ea37441d3802d02fe06fc6e68d7902da375c04f804f038e12a425d8061199606ac13e85130bc20dcc0b48dd3088228fa030c4a902fe06fc6e68dd1013e013c02b8259098605a412483a7005a06fc6e6806d013e013c1638405016a1a4403040b583c636b40ec8021074e3734036874b0cfa0f4c1eb80b5088215b42b7843f20c616646e98f391b950b1e3a98ef50e961a041e982930882418c6e542599ba200b404f8258857b015c84c8dcf02da374405b8bbf0982134c26e827d1996010c65342599fda3ed20d1c057038e06e4353407780ae071c19a8dd70266346435380b7013e049430a860f0c26068c665802706a20be418782c5058e0af46e684fb1b9e) (ReplayFast.packedGroup 6 0x57c6ea8057000e374c1d5846f00aa01c4013908f03520db407b8ddb01b211dc14d81f11b9103de0138d191a9602b45df81c31b9a0c5c73084151b9219a40b982651d0207bc15c850a81b3001c6e983ab00aa01c46ed84b908da372a019c0271a32061c01940bd9b9e001c6e980391ba211bc0138d19002615046ea80a7088600ac23e8c510eee1dec34e86e32086332c04ecf2513e500fe01c8dd1000e374c0138d190982135c9a581a31a9500e62a084d5007d001e01c8007199602746c580271a32061c01980f7017900e604e8d8b000e332c0138d190132004c7c384c109b615346a5400781b211446ea819b08aa001c6e78013177e06140bf803902161a3c9988c5119d6244a01cc0390341066e01c93991ba1061604e8d8b014e004c0d581cc807302746c5819b1af201b401c80d908a2375422080071b9e073c0e181851b99073e20b846900aa029c76a419b837a00e606c84511baa001c6e7841708d202746c580a70882009c68c80131bae06ac0e6847d03021de46bc8ef5017600e206cc19b1baa02746c580071b9e009c68c81cf01b2130426a84d71ba2352c23484171f6a068e738933281b3068406c8c512706099c7ed817f0076066c6ea846900aa073c04e8d8b014e009c68c81bd1af201b405781c31b9a39846e485cb20c2376c6e582a10d5903660cd8dd508d2001c6e783a700aa068c0e78523013a362c05380271a3200dc2188013266233d434787510d9200e431881bd1af201b4057818101b2059c0b286791c8a123c15a85551d29073e04e8d8b0336375405380071b9e004c6eb81ab039a05fc7ed8c51084a09f43e141ab8dba042c0d086dd0216068c00980071b9e1b84349933118a23bd46eb809d1b16009c01c80bb00960d940b4c1691a95068e0038dcf082e06867c38dd0833702746c580071b9e009c68c8013177e02f43e78e7d1f0e0fcc64890a309d22994167800b0332247a04ec549000e373c0098dd5013a314402780a326621a3c0db81b1036a375c6bc8dcd08d624e40c2c2a10532172c6ed4115a21a01da04ec09d1d86332a085c4c1000e373c3a88edb007203046e8409d804e34640d88d79030a15240194011a21a131c360875b1f69001e0138d190026042c66580071f0e37440088dd5006602740c38d8b1f0a3144616822f0d1e06cc6a5836500ed00460858ccb000e3e1c008410b808e114c04290bf0a2a114c8388047010a0dcc5df865c8067375404e80271a3200bc08581150982066c6e880331b9e3e1407a80071b16051c6e98d4b088a4ccc7f58078806711a4019419b813a009c68c802f0026136c6a580c1015a1ae434e8ec51f4601e406d8dcf088212a40208f9e822b375404e80271a3200bc08a8dd11f0e374c222846700f2446c35241159baa009c68c802f08d204546e780338892105c01941159baa11a40138d19005e04546e984450a8e00ca08ac10b008237542a383b11baa11a40138d19005e00cc220817707d9042e6ea80271a3200bc0098c511f92373c0858bd3057e1a3c34c8441088a1df46e980071f0e374408a8dd7037a42f46bc84f70341045600987c306ca068c6c5410b9baa31442148dd88183009c68c80130982136c9738d4a800f0ec426080271a32004c00380c109b6352c97386b91cde1a7434a8bd318a201047c280f51b1613948879042800f001c6ea8011889e02f40b64007800e314408584e501e9001e04e81151ba2009c68c802f0982004c003805f0d9e1a4434e80111af2061485d807909ee110485e401189820ec46e88115013a004c0138d19005e017c34c877d08d21a3c3a88403002202d400980071cde11a49bc910d1af2375c7ae852c821740c466581150762374423484c1008201a41f58441004e34640098f85028e362c6a5904302161a6a08ac3b108f613040138d19185a01044268f8501ea13941f58ccb1b16051c22090431a961a7c35d933281834e647c384c107e60ec40138d19002603046bc81ab039e11042278453008237546658069005e061404e84e500f20fbc34f8d070d7604540cd40c1876239d41f98f87177e078c578855f0182438c27083e883c73e1c260844108a6332c0f1820389b6352a0f1c0271a32004c97386b903621a748218d8a839f31449cc8f870982009c68c8029002635e40d58441089e114c6ea82c7199602746a5818504f201e20d5c3f30abe39f489b8b9e8343009c68c8185015e1a3c364816682e3352c0b880271a32004c0c18dcf033b111c87e41838982352c7988dd10a824ce20b8c0271a320264009854c81ef009c68c84510306332c34f86a10d761b8c0b88d7901ee06e47c38d4b09824cca0b8c013113d03de0de80f682c34ccc6a540f79ba2009c68c801301ee375a05ecdd1177e02f40b88c510a82375c0b08ccb0076021c8988fda82e302f46e880271a32004c02b809f02e21a3c34a86e3032605fc0c38ccb268e3ccc28190991bae0d9405a4171804e17a468c40bd9ba2071c0138d19002635e40578181017a3144014809f033a1b8436f86930d96017c0b38171213106760e38dd1017a314404f80271a3235e40c081938026073205ecd79004e15046eb8545017a332c01d8c8b0109060e0138d19088211448218cca82e313dc72d416182c205b62a48d8a82c3009c68c80130132061c0e686e10d7603de0dc80b0817b))) (q (q (ReplayFast.packedGroup 6 0x3ec645405f808a06949b281c480730c8c01b80270caa18e40238371007e0dcc2f5919906da043c36284e709da010c209860b0a9206e40cb804b0d7a024497f8323006e1b141f482e50071012e01f85eb00d2006413285d0807f043c191803f00d2006411992a0808f146c191803722e21952021c51b072a0db47cd403f821e0c8c5774037801610e2019cef90895009e19186c5021e009c1ca83230caa183c16640278646195430792330646009c32a84ed0586139c209810f007e1b140198091006e23140058574807f06cc1be403386461b1427384ed0caa0b0c209802703a600ca01bc20b06ae38ac2108c7480670c8c08790a90d7a04c429180c70272262426c841509123f7c87a87f8804f4ca408783230d8a00cc1ca8f75004d00ae45c832511a1009e1918ef909ce043c9b5865509da0b0c209851b0c161b1401b83710af6119401c8027005500e60878575022210549558a9f181a3572013c10f051208940958989131a16dc01340379df20fc2019cef90a360db40d6402b872a02441124027821e33f469f8d3b082e34dc25a8f8506da344c1ca812f012234ba012c323112e10e432a86370cea22a2009c0210036086a008c5190a36030a003c02518a200dc6e78391000e009c68c802518a200a401980c11cde1a5403140078026375400880070179004601b8dcf004a0e446284007804e34640128c510052018c0038dd3005600dc6e783a90022362c3478747080e0762015c033081a006c01b8dcf000e374c5df8441088e02146654013800e374c01b8dcf004a3144009802a806f00cc1d78f490022362c05b8dd9004a314401984290936080c009802518a2376421480271a3200a40518a0500bd009601b8dd50022362c003801302ae3e1477c8dcf0f26117c01288d6806700446c581b31ba200446c58d4b0066131c03b40338066001c6e98dd1007e1ae43b284330072375c27c8d79002206c46c5403f9a96009c68c801325cd00e600882bc8067352c0198dd5006f00440b640338882001c6e980111b1611142218ccb1b9e011c7f8912302fe35e40138d19015a00446c580071ba600cc35c86cb02ce13e403b4033804e34640568dd10022362c00981148023009c68c8013007200446ea8033014e332c01b8dcf007e11047f8817f039a1b8435d80431ba2012c0584043802237540198ccb006e373c01f84411fe2011c0438373000e374c1d7804307da147c86e403f806e373c01f8d4b01063db4025c0110066332c6e8804b227630b2025c0071ba60eac3498ef50022375405380271a32004c647804b25aa3142041c0111baa029c0038dd30ef239aa01fc0271a3202b401b8dcf007200446ea80a7000e374c238801309021de435d80f6806f00440198ccb007237540038dd308e2004c221802b18a200941e180a708fa1dec371809c802303a46e780071ba6009c68c8013002206746654011807e02340748039000e374c0138d19006e37440088463015e1aec04c9098806f00fc04680071ba603a46e783a9004e346401b803908e201c40098bbf0106130426d80c11a961ae47378051015a1d9404a86832226027c6e580f518a102be04680271a3203a46e78037000e374c009801108c63bd4349805f2696012c6284083881a0ee400d801f010a116432e819901050216042906f256500fe01f80071ba603a46e783a90072009c68c8d7909f22e443688769080e110422383cb199617046288ef91fb626849c1403f804e34640748dcf006e00e40038dd3002600fc6bc80af030213e408480da807f03a46e780071ba6009c68c8013177e0674665803f013e02946288dcb0216445a01fc0b50a8a02340138d1901d2373c01b80071ba600e4238807100262efc056893b007e3b940bf8ccb0982131c6e8840d003e006c1dc80838b42401c0414099a27602ec0b0401181d2373c0038dd3007211c40138d190026026404f8ccb18a244ec6a58dd9015a1064008410b8562066448941098d6a2e42046c08d1af206ec6e68293054204246e5408d807202340038dd3004e34640c084f917221b2436e8192809700e401380bb098e012c0b441098bd6376a07ac03b000e374c1218dad03ba37248308441086903a607a8d4b004e346401c810926661aec37080e90026042c04681cc821700e407a8d4b0212009c68c80ad000e374c238807100263b9488980991b96332c1588f0c82131304263810881eb03d43da8c511bb210847b68dd082133cc46e840f5821235e40dc8039004e34640098d4b02163144014809f00be1a3c76d836501e9042e0038dd31eea05c46658f3308ae060c24d84e509d603741f441098072001c6e980271a32004c05784f90b822e4462886cd1eea1aec0a38d4b01ef443407ad3331ba2130479840e9804e34640bf81871e66332a01fc447198d00e66eb80391ba200fc05e85471ba903663e08cb50e0d02f62a08dd6807f004c0138d191bae00fc6288029013e017c34786c91db6001c6e980391ba211bc02a8071017a352c05681090f3e06f40e18d791b9a0e0c0b240bd8382375a01fc0271a3200fc0c0822c807f15040198ccb1baa029c05e803f007237440e3822d01ea051c020802702be03647f88087055a03a46688e830fba083a06cc0271a32352c05680071ba611bc02a845b01b2070c6e6855d1cc20a046e440d98882) (ReplayFast.packedGroup 6 0x63c0c9c0d10145061627f8857091e138442d4183a2ae0606005882482f340548ab417781a640220b8c8411a5a212a0b6c1fd02d903ee00585b5250603ea0b6c5cd0fa60e4c08786510bf217d48454169893242245384167824a0092074c53301d2283a0b2c3db05d5058621f85d482bf37ec702839b1b2504d65c1865c82630a94935412f9e2a42144bf40438c9e010c49680d3122904ae2a491a6825314e474e931e823b39e40c08f14822b0acc3f04111822222fc33a8e9b118504464608677117d0266084809909ce221c08a888d0222224431b84ed0616221208ac09925062244088c67511010266276861922620b443d690d70562305c2f9854509ce15a41f48109194603e430c90070bca02441ca8e291a5616dc04c84a0821719d44364109801e0d4a062c5e3018903fe087824c81f7043c64340f7821e0a7207ac10f0de103a60878b0481cf043c8c740a78c9a029a015c6250055038e08782c081bf043c91f40dd821e248206dc0d50916058c46e8e8b1525031631c8ba515061952060cc09025234fc2128d36817b18e492840bb96ce02de5fd841b17e502d663d815d123d02c62df89168097012c4c240af888204d2053c03704ed028e04a88931d36229a04ed16d231629c204cc5e30929025618988a8811b1464803406580ca01d49d7408584e612841fe88f28107311c0938c2e808b14dc4e4402b8c5618c459d400f801e12142f982b10056003c28c861b0ab2121432e800b0af60f942f681d307ba097c1ba81b503620112015c559001e186c28c865d090a1c3c015800b056215ec1f285ed07ba09740e180dd037a097c1ba80458b960792015cf57001f0c4401585f30a8a00ac2f985590af6453c846800f0c3619740bb85d51f52461c88a835b06ba011430b8083010a435c72384f30ca64a82042d3430c9615240e292d71eea0c541868250810700ac7ad404d91de4dc443e40459c960eca015c177270e403c2ac914f0baa09d4121804520ba17ac151800b2216003c2ac857b1f22453c02683c3230e179430d802b1866043c01284ef09e63a0c91e86f10aa214c40738b6907fa2ba4490402b8bca00ac087802509e60d84378402ba29e0f8c0fa85590af615a4015864d09da13cc29a8273000234a42e28d148057453c2ac857b009a0f8c8c3861b0056156c39384b7097a0f7c165835d018a047406f402b8ab215ec007853509ea075457b81b901c5003e2ac861b0982139c005802b25b2020c1518085270e403c0e585eb15f6453c2bd81f50486013488584e109d200dc07c90411cba0e94619827300023454693800f1a49021601592e502f203fa041d08d0106002c2738559229e15ec0268f7115de13a41a640838c3600ac2ac82c5188242ac1578346805715642bd85590afa1564041852f09c2127401540838ab20814107905a80ef262c4db837b1339018e5708894807b050c01e405f8cba18241af404b876a296a01fc6750b7d009e23d8770804b043c191803f008e009445d86c509ce13b432a8639117a22cc45788b10c1a182c31088b907fa12240138e931d0a148c29387850efe22d43af87b10f16133401588b70b6e153c3858209085a0cb42cd402b8a1e141480690a0804f0f0c1e7857b116d0096023803f004e0c8c012887d0d8a139c27686550c7221fc43a886f10e61834310887b07fa00ac0258879079e3a4c2918527201a21da025c03f004e011c012887d06461954305802b0af60f0c031886f0c7221ec273887507fa188427688730d8a21fc749852707ce10ec43b402b807e009c0128323008e21f443786550c7221ec273887507fa1884305860d09da21cc362887f10e2493c1e587851d261e9c291852714e221dc02f8878804b00fc191804b006e1b1427384ed0caa18e4306860b0c42009446b88ed11e2239c472802b00ee0f0c2bd4077807e235c1fe88e51d26148c293805f11d100ae47585b70ead009601b83230caa18e427686c50c3200fc013810f0a3201dc3b1900700c600ac07c83950122009419285bf118a233c2db8d2e804b00fc0124077807e002c01b84ed09ce009419282b31102232446589bb03ea07f48a788ce805700ac452404b806e012c220803f06461b14276806307d21dd48d384e70646195431c84130d8a186401f8027021e1514803839501220b941589059050e4a82031c3230caa182c107404b8882011c01f83230096223c36284e709da195431c8891110e220c442860d0c161884446924f07fa0f2c3c28e930f4e148c2938a711112222c02fc50f21421412025c037004e1104044800b007e13b4025889d064a2322025c02700160c8c27686c501f201d4000886d007e035418940478c9a00da01fc03f09ce00da021c0d1019e26fa01fc027064600dc36284ed0caa18e430686210016043c021803f0aea289a01fc10f008e0cc448a89c7137e27041fe80d1212e1dfc3c4878b0db64cec05f852305ee00fa023c10f137228b45158929146e28cc863848907fa1dfc3c4878b0db64cec60384cd0a4628bc097850f0a0e057c37a4043864e0cac48b89d313ae27644ef8489212e04141fe873e807f27044e58527138500ae087802a8073131c4434027806e0c8c32a860b004e15042a4863909da139c362851b021e010c023837106e60db401f85eb233200e402f80630096343a031c019003a)) (q (ReplayFast.packedGroup 6 0x2ae40e38abb0b6a19344c989d70a7a173490187d301b1071e062928322cd03661c9810f01b2071c9418212838f19dc0e340d989c219dc27e8393021e19cc328864d01b22afa0e3c2f10ca10366005919301b213a446a40d981a617da035c06b01b107160358fa0811f01ac04741bd80d63d9a0d6c06b0d5106ae03590c4834f01ac77241a580d61a0a0cec06b0f3d066e0358680802b01ac00a419980d619fa0cbc06b0f9106460358ec8831f157c2d9418d8a4a0f341694185837a06920c1c1fd21164762094c485025106060e4896682ef05dc09e41798cee003c5654177801e05ca0bac677159504f657c813d054e2d140bb8175167d05de09e82a7168a0d2c0058a0d09e2435c2759093164229645988b43079e0acc6ac417589d62cc41a5800b141a13c486b86551642296430584890af615f41e181f5095a1e2438d91d915a104f68ca890509ce2cc42768ad10016283459080d30912059c86b8a59056618d40828c7f21aa1c64361878d0f0e04f20b8c0d3094905be666826b04da36da00fc14909b63dac00f83090c3a186427a40df889e4c82040cc59190a1654646407181d20f3c29e406f9a5a2d2a026c8d30016028c33a890f1a5a003c4818907009a179427e866f11fe22ec941800d0a9e21ac3d082b11e26042453888ee809b013424286751b3e243a036d28300190136005800f042a223c03689070cea243c69689030146037c02684fd02de022447f8a8f091e22ec1cf8f8b1992153c0f9800c80db0204005800f00e2085428d8675121e028c06f816f06da01bc1f1806c82df19d44878d2d120613f447f848f0016003c10a89070146037c0889283056a3c442de800c810301c4447800f120e19d44878d2d1206002c05184fd11fe123c04082ef0aa622ec951800c810319d448785e511de002c0078071042a241c696861d0c0a23ec9a085cf07a242f41f18bb480e319d44878cf3226101be547865d073e2ec2036c36d0a4206440b7840080d7020433b8175010201b40388177100a003c422800b103205e44148277107601ac40a939b030620f490c817080d701ac03791530e0649aa0bcc0810cde06020bac18502e905de040806d00de002c40c8185031a05dc005881902f2003c42281fd0f5a20520c6c17f010205740078844830b020408783291051060e339808082f305e40ba41818ce6212a0bcc08102fe003c422815d021e030c0fa806d00de05de752867310622a3c425417580162062040c17703061fbc0058819010205d40bc86d70e2a126486b882882f305dc0c187ef001620640358081019e01b40c7417782ee05e40c0800b102106060bc817702ea060427987e6830305e40bb808102ea01b403581c9019e062436b87150932435c409417982ea05e40c08185031a13cc0ce418d80d601bc8a9870323ad061686b84f30fd106060bc808102ea01b4035806f0392059c067827103121b5c38a849921ae003c4174179801602040ba84f309ce0664276881c810302040bc880321ae05d20bcc0810016200440281770ffe01ac03781791f0247620bcc1fd001e202a0bbc17509da05d4036807102ee1b5c36987151d2e1cac0bc8ff509fe123c273885282f305d40bc800b030202044048841104221548ab80d5106a45ac1b5882d068a1d3a0bbc00b03020204036806b030a05dc4048821200621520c2c08100da01ac4028819200620f20bbc00b010201b4035818302ee06340cb81c90fe505de0058801100e05dc3f2418389e605d20bcc18102ea0204036807100d605e4430880f1096060c42c848b0f22072427987fc830705d40bc8081101e212c0c0886100da01c403584e310ba123c3c881c909de1ff20bcc00f0302060c0bc81a70cea01b4038806b108a066c0c241a782ea1864036807100d614043ca876f034e197428b8675108a408441e41a780da01c428087990e6a0dbc1b586751032455c418417982ea01b40388675107646341b5820102f220fc39987970a0106160ba883d09c620fa0c1c675108106066968183030220e41b591cd02e9060e0c08081030634b4407418382ea13b4696818100da01ac42c81850e661b648018182830b06048ab81838016209a0c0c1750c320204036806b0cea2014287900703da20c440c91570e661b6480184ed107905e6418883b22ae1d8c40c4175908e069c4238081101a01b403581850f321b6c0c681c90ff613bc42b900303010206036807102f2146c04086ff1d2e1cac0ba818310be20dc7fa836d10ae187432e417582f205d2040c1790102205c035806f001e218c8a98180810305e404081759a5a219c33a8846810305e40408851035a01c4035885f03561e543b7817510c611341e6884e810306b4035806f010209845b59130835b05e441b8179108e060c39987970356069e42f8d2d034d06ae0bc818580da01c47fa8184834f19d443341a388a2021a0d0ca450829066e7fa83d1205105e6671800b09e613b427392b706da05e40cd881c82f301b403881791032206c0078823079e3a644108d2d0cea209a0bcc1a102ce034c8048179106a20c4696867510710686035806f0fce1fac8ab8731034e454c0cec00f0fed066e41e87f310a620cc8ab872f0e421e6c86b882a8333065c36b87150f06066406a84af0bfe122416d81670fe906660519097103d065e036806b2006) (ReplayFast.packedGroup 6 0x186430e861f17de2f6c5f68025088a052c0a880c312b601945c3416181f6195c30d861d17ee108c2148beb02c22d8a08cc0fb0c36181430186190c3a05cc08c8beb084e2d8c11e85af0446127a0c5c03117f605ce01081219f0e4e1c209403181f60fd401880570842106c16a811917e500c602a80730cae19640908173177a00c45b38119047a091c5f98bc917c60e9c0ed8167004a05442a08147065e300c5cd80ad098e07120b9c0fb0cae186c30e8c0116ce105c0b08bf2824301cc07d86570c36187420c841d02422fbc5b2816187d2005c29580410679048607d841907ea01cc32b861b0c0a180c32c861f02322d845da823d067615242d78bc3170e06bc5d3858f030e1d5208cc61b0c0a18741f4844f016b17ac2e7409f8ce6038a02fc61f097d012e4848675119d011e17e8a348043011c01084e91f190086010804b0c36180c30e8be3270e2e8c51c80fb047a2d7c2138bdb00a7113c1f4404b8c3213a401b40478242008432b86050c1208c49ce81b503863c9c957402180a6091c010804717c6086430e80e70c362b92023c4e9008d00860108053048e017c12182b10c36186430f800d013e10e4074811901f616dc5de8bc917360bfc025409f8562195c30d86191762001c5f1858f0b162f745f285eb0096136c5c983011e822f6202fc6030c124b82029c1cf00421864029800d009a017c0fa824f1f1a048430c8053001a00840e7804d00be07d41278f8d0562180c3048321013e0e3409b409f8386449202fc619006e0ac43018609013e017c7c6824116ae04845c78321025a06d45d0405f8cae186c32c861d0c3e093c5af80070422163c8278bdd179a04d2029c021039e014c30e80e70c3200dc15886570c36181432c861f013e0e4c1cf824f002608448278135016a0f8c6a392c302c2017c0b9409f977a09045f14053839e00840fa824f1f1a0e4c5e4805316ce0be40c585eb180a0a7c8798f070a8215246018bad08f2027c0cd418b98022d9c0c580fa839f07740e785eb00420ac40f1824103c603ec09281e517922d9c6028bbd053e07bc5f9841b17f63dbc26d815918062e6c5d68479032107be30d861d07d2113c22b8bff16ee11cc37641e581f6186c302861d03de07941f4844f0b9d07be30d86190c3a466424f41e581f618145b0842117d60fcc2e741e381f6186c30e861f049e2f8c5af8013084e1084207920d1c19077601082b10c36186430e861f064614f4074840b049e004c07d920d0b6e0bb20e7ccf30c32077400681e301f616dc0e7418b83160b520f1c61b0c3248420eec61b01f629040e7c2d516ce30040c5ce5d084a2fca0bec42917dd008611e823b01f600840878b5f17c6109c2108bdb1cba2f72010c0fb046a181430e82331c8e0084295840f0ff217ac2e841738a7e2f62084c62d070a3a7a07dc00f001605f433a8173099603ec86b84f309ce289c084849b24f203fa0bec173099605cc07d90d709e6139c5218109093649e42768aec81ff13b400840fb801e24ca079c15d1981039e678809d801e03cc073863f001631e407380f301f6002c66181e30c8218840b98a211956027407f8d0081f716e40b940f3801618dc07380f3001e283a079c0e7001618dc66189f50c82281c31f800d03c602744f640e7801e180c0c580f303c634b432180fb1cb205740738677159628c40e7894481f7180c0c580f303c6190c31f86410c6e188407d93c701e6078c30186430316188431b86410c7e03ec33b80e70a3234b45658a311d1e4d7406a88cf128a075c6a040fb8016057413b90b7081614c4199832901f612244c0817d1431062e00780f303c6190c31f86410c06077489880c303ea062a0eec00901e5062e33b81dd031628a451687371465062e33b83290566473c2d18719155e062c0e641dd9a5a2ab45658a31239e1c643c387df02e503ce00786370c82077428c848501e5077631b8d2d0c8218fc30585e50b9e447432193411c8e07748f9800d03c605cc08983e907fa378c7428e370b221dfc8f681e5013a291a0f6c78b0e3a0acc4358105060e164c26641dd8c6e190469691f30c7e00340f1800b0c8618845298b330566153c34287a103da0bec0ee8b0a83db2ccc2db817283cb296c92f8b3283c7003c696800b0c6e190c31f86410c06071c0068b1f13fe2c6c5258b250a9e21ac3d0871103c600448b5913118f62bac538873d1611078e31b863f038e00346968b1f0c86292c3208b1b001627fc592854f10d61e844d481fd24da2baa0eed1f31636294c5978b33056647b43a490910e221dfc3cb83c3095e031c06a89690c0214c493589ac82df33340b7826919a50206382808083b3049427d8cda82bf287c0af83970732363a0e6c1d9158a3a6c0e641d9982200320e7c0d51d1d073633a8b3883970f0415d41c78cee00460e38abb001e2ae40e581cd039e2af400589d70022168c15982b514560d2453440118396073c55e800f157207d400881d902ba0dcc8b88cf122cd07660078ab903962a6415881c71576073c55e80d90fa61e8c5388f57154d073e30c81cb001e2ae40e38abb00161eb489889d715320fa417484f301f216fc2db8d36839b002c0e7853c8397003c0e58abd039a073e0b384f3119107360078ab91326002c4eb81fd03962af40e38abb21ae28ac93587170f4e49b454c41cb8016)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec03886571fc2051c018854b00764b0c016403b8c3618749db40318042009400b81d70cae196467640178042009400180671cd21874010861f0c32043c00b8c3d008a186430f80210c3a009429e83250c3603a407d860309d214c433a8a170616179c00640178c3a000c01080250c3e186400980670c3600c41f783a5002e03f4779810f0a7a03a407d807117022dec5c480a5073a015451a89e112920acc274814705be14c45bc81ff03f2041c45586e3034900c630c861f0042187400980250006019c07d807117a200c45d3839d187a0cec5c340319cd2000a016c10f002618645e88ba7172e2f9c1ce80468043186c30c861d00e6121407d8be307d22f6c2f1849e803f004c2f740038006150403940038c3a186c0018073090a0fa2001c0730006152401080fb010e00c42138bad0c3a186c30c80fb090a0d540738427083600b45fd801f173604b4881817f018608dc339803b059e2422018c4850062014c23c847117ea07a45f640538a922e9c0188053172e04b40098bd101f6013c32b861b0c32181c5f9806b17ce06ec2838b9d0f9e2fb427c8977170e054c02685bb120100c601880fa804303ec001808700e6186c30e80211732014c0668bf88043300c0098bd501f6186c30e8421084e2fe45f8854917660ebc1f48bab16ea4834220812d00c1000e001808700e6186c30e80fb090a0fa405b40038c3a021c00180210c3601741f481b300262f440128ba7073a01fc0a18b8680ff187c30c861b01d2059c087861d00523c140bf807e80bb1214039402180e203ea001c0fb000601c407d8087016a000e05d9125010e004c32b861b0cb218740018b93179e2f6c5d983af07d248345b68c9908822ec409a826f0235000e04380bb224a0084260801301da2f440508167021e2e5c7bd8bc300ba2fd414a8479034e000c0de40ed81764494009861b0c3a0ebc9068252804303ec009861b0c3a2f545f08167004211040388bf117660ebc9068b7500c301845dd40718c3e186c30c861d00e100865f0861b0c3a0fa401040bb810e01cc05d812101da2fe2010c02117e103b630d861d01f6033620d848507d22fc205dc0cd1726021c03980bb01da2e6c07bc42101f5033604380730176131c06680ed88f6004c32b861b0c32187430f8607090a152407d83e9004203dc29e80e917d62f445d38d6108263e1c1ce85bb215a141455b40cd97ba3cc405b80fa817701cc043861b0c3a12141f480fb0c32187c29880b797b602d62138be2810f01cc04381210169021e043807308f6186c30c861d224a0fd407d848509d20fa40128b6116be044c7c6839301b24384217408780e6186430e808709ea136c05ac61b0c3a121407d83e902322d9a043c14916be009408780130cae186c32c86190c3a187c0a1814516a22d7407481b9035201fe0ae8c3c80e7004c2f940658cea004202ec5a503c24132029c6190c3a052426d84f48077004c5eb8bc90522028402786570cb2049498181591ea201741978bad17d21a3c05681c31db606746018f4308e213047c38bfe8043186c30c861d0c3e03a429e83d101ed004e0b9802100a6004c01d86050c0616bc15885eb00ca2d8c5fb8243019a0582032c01300a617ac01d80fb083a01945b2824717bd00860298013007603ec0108f2d047a2d8c20e85eb16c9014e029803b047a2d9a029c03b0042014c2098b6717f6091c5f1806581f6008430c861f00e614c2029c0210c06063a009c07f007603ec30e8013046a08f411d806516ce2d7c08c810f0a56343a009c07f0042104c03f801301f6186c30c805317820ac400685bb1361014e029824700fe186430f8bfb180a2f245f185950815014e01d86050b9e2d9c01d80211f0e2d8c07d861b0c3a107405a805316c901fe90280658c0a00847c385ce807700840908057002603ec010861b0c32187401883e9088200ec16a845716ee01fc27a403b8c3618741f48441002603ec0108619085210845fb84f508ae04940768b708063015c08c80b6802703ec010861b0c0a180c30e861f04ce00c40098243241a08d491c8411017500c613380210062019401d8087081a006c0a592e3169d052e0108087081a006c79880fb0296109c9718b7682974b8c5b74087807603ec0438f0d017702ec08cc0b522122d8a05ac41908422d82043cb7716e210845a7403b8c0a180c11e8247010e16bc05a803b16ee2db430c861f0bd62f04205403b8076068a05ac6050169021e11e80210c0a180c8b1841280cb00c413380210cae01940a58087047a091c9c18bdf02322f1c60086050c06186430f8bf70b5e163c2054087829600c4032826701f6021c5b28bf7084230020a5c03100ca099c07d80cd175e021e01086571f0e2ecc22e912b010d033601086571df24e0c06681199f0e2ecc22e40cd848e08f407d861b0c0a180c30c861f0b5e03345fd8bdd081616dc07440cd848e03ec32b86590c32187c20e8be302a20cbc066807387fa102a032c0fb0042195c30d861d16e601945b783e9063a11845b883b1083e0fbc0208b4e80cb03ec2118b76806301cc13380fb0042195c30d861d0062062c08c8161063a0fa4032814b02fa2d820a5c42708462d92032c61b0c3a195c010807304ce00c40c5811902c20c741f48f870cb2186412380650226030c27a815103a1019613386570cb2) (ReplayFast.packedGroup 6 0x11404e8d2d0e7a018403840a18016283c592809d01b5027e06891dd212d01be907806e811b05ec908408b801e0fa2043c1fd05c101fe3fc80fa801301fc0b388cb09e6002203fc00900162764043800f158613cc3d680fb00fe232a043caa9010e003c56180090116265404681cd21ae13cc0308a2d119625040b480fa811b0314004408b801e2b0c00481fd09da13cc07d801105ba232a03fc99503fa0b7407f4009958e01fc00484ef119501fe03f8ac6801301fc0078ac30c9a0024043c00b13b10026563800902ce02ac0308045039a34d44ca8a6b0b6a0bca03fc0e7279d0026092864d006e25043398ac90016003c4ec8009002e033c5168a6b1d5e0362001c0031cad01ee001831a80e7000c177407180060ef2036c00314c901ae00190ce80c3000c898405f8006393a02ec0030a1901560018e58809f000c2b1404780061972020c6350d6d00b600780158cee00b407d85bb02ba19340208d2d008e013c2778037014e015400586730ca213844248a371566235453a89e30fa61f4456482b3079a249c2d387a30e3a420408283c7205600d406481f907060c1c88c801480ab0db48ed404f808234b404f80fb005a00440208d2d008e16ec13b8d011231011e3118629146d010607d802d0b76007c02080e70022484c3c387d90ce6038c0f38a36808313bc005800301f600b40ae91310b761384920864d006e19443e987130f46029c020815d008e29c405590568083000c270924102ba16ec326913109de00dc05386510fa61e8c3898047079a0102023ca2913aa49ac4c84041a0564a0c4ef899b24d628ca016c6771462002c4ee864d01d200b407d8ae51a5a1384277801f1586233c020928315a5010624786290b7207b4913402d81ce2b9200fc02d09e6000c0208047145e002c4ed82b3005a3a6c09e801f119a059c02a8ac1009e004486a871f25b20424536405589ce00b2027c4ed0059011e33a802d1d3604f2020d0d7005b00b40078175232e05dc01680550b72013c00f813d01ce4e6c00580470082265c4ed816d145d013e0278055803e465c09e802d01ce02ac131404f8006007c8cb813d005a039c28f82f90cba0db42f2939b008e160c09b804f04ee0ef4277860b073e4d0472383e3000e31f433b801f232e04f4073939b00162a244cb404f82f200b2020c677005b000c0169131003d00b68ca800b14160104545800f167a26bc0fe802d161e197c0bb83cd008e169c2db806c808f002c06e404580064b62020c00325b2007a019c3cd01f500b68cb802c8063000c85b402d805a2a2c01884ef009a000c09e800b02ce007c72c89af006213845978a0b001e2cf40fe8acf1e221c4438e879b0cde295a018c13d013a007c2908128805b000c85b801f806200b4007801f0066197c2798177167a4a0c00684ef09d22c7c04e830b165d00c600f803309e62b3a00fc01f119a00cc018804c80770f3c07d40338c9a00ec277801f0cee233200fc0fb0006059c00f80330082145c02280cf008e2b3c0078b3d009e0154587900715163c5433a8717027a1e9c538806c80ab013c00f8047159e19d465f813c809f007c023800f167a00cc56781c9008a033c0b389af03fa0b8438b87190f4e1b64936800d009e014e2428a38809f4824587404782f20a5c0198045019e059c0ae85bb01b2249c3e987d90f461b5438985cd0b621a2c065938f03ea07fc05780c3008e07245368021132d011e09f8141008e0f1c0cc40478d3e1b343de816b0311011600f800b13b619dc5054041803e00ee07391948067007c29d894280633a6c016c6750279007e273801f006213b401981c912ba00b493c90d7125d00ce273801f006213b4016801124f2435c517403183022b0200fc02d09da007c092800b01f2139c0b3803100662c640b886c3027605040808057068a293c15991cb0786109c6898549018100ce092800b02ce139c27680f9005a007c018803b009e01641a280330d861e3409d8105020628bc524892f219a431c83d85f709121dfc3c485fd056e1b6c05f816b0d9a1b440cc879d07ee0f141d6933b08e208aa01dc16709da00b400f81410d86435c019c01f02ce1c4c8428781218e2922018cd090a9200c460d8f851cd244ac08b403180ae417c79890ee805b435c00584e71406276c48e81c9138604142768167024a27e411486c7212d0086001808c803f033c069895c802f2a3c0798009803e005c010817b0011008617c815d15c9005e17c815d15ca007c061800b01ce005c5a9401f890a0be40ae8d9f15c9005e2f28d2d0e4e09ec1c34013801603a2001c01f002e000c0ad803b005a005c00180130cae196430c861d0c3e091477c803318f6008411f808b006100ee01680170006195c32c86190c3a187c0aa82451ce601a477c8041006231ec0d886aa8063004c32c828d0cae186c30c832f16fa2e045c380010ade09bc4d9402d802e000c00986570cb2187430f80e7005a0554122867300be39cc77c828d16ee2f5c5de832f04de22444d580d312f900b6016861d01ce005c001867302b6000c32b86590c3a187c019886c805b005c001815b0006004c32b86590c3a187c77c8245006602bc0108b8100022df411f8b7f052201ea010c0030c3a187c0a780f8802f1874010801701ce027a00bc021004a000c0a88021004a005c0eb86590006)) (q (ReplayFast.packedGroup 6 0x5402280e3056a009c060805f00e600240368013018613bc0fe804d05b21c5c38887a70e3a1e2c55a8c07019202ac077806f0786449c07080cb009e0aa2065c0f5002501be07182b5018607f416c87170f4e0f84037406d80da032c078d39b00bd032e013805f00e6032c078806d008a360a065c675019503d6006813d2079032e036804500be01cc004807100df360c006406d80be02ec036805f00e601bc00482b100e24234006406f80da009c02f80730cea0ac484680f080db032c036806e81e7009c78480f3002501be01391ff1e12485c009805f0066009c037807301e201d49c38d71086209543b991be80db032c013801300be01cc0ad8107236201bc081803300da01c400693870862466c7fc91be80db01b4218938700e20032036c05f006619d48df876d00da002c06640f383fa04b2065c05f004e01cc083807100a6003205bc00b016e03341bd80ca81bf02ec02f40d589de017a036c0df015649d202fc06d02aa002c013919322ce19d40b1800f01ea1dfc3c480130e561c6c02f916f0042011408480d5010d017e007801300be009c08390cd264a3c54788804d2362031c0fa81fd021223d40ef89a080db0554005802700220304066806d01c6017c08384890c5a003c00981630efe1e2439593350e36153c0068d7104aa3e9407980fc82c7017c0138e85020d03ce007801300da038c00580cd0022043c9928f11016a07f403080c280db0044010805f00121224061800b019a05540078013008a07f407991b700da12ca0aac02722ce003c0aa41198ad60032089c113023104ee09d80f7023631a209dc13b18d9044e0898c63022e3832089c11f02263192096c00b016d017e02f812c82c3308469f80f71a7104667088c690232385a039c00f09c601ca0aec0d3027d056e0138108828b051470e415983fa422c04341558076004a068c0d105cd053e0a78d2882a7364c8818d54829f053c6918f911a4a03dc7ba8c1a829f04042098d24829700ec6ac40d5816e03548ff4149829236946d480f7189105260a48117023631320a4cc470222369a041c1110236020a0a2ce1f09f235ea0a1c6750011050600589de827f021c84483e0827b003401680128277045c710413789ea04d61618654825b003c0094129804e464a07dc3f701f504861fc80fa823f105c07d411b883a03ea08cc41b01f5045e20f80fa8227109407d405b80b603ea02cc05901f5044621480fa821b108c07d4101883203ea073c42701f5007e284801e81bf144400f40dd8762037a06dc0e7164d014602881c48127059c04940d18ad20b3a05dc4ef006d027605d80dd134e153c18f407380be004a038c3fd01f5009e2f28027094e33e2013ce9b001e004c038866f250600342a78061001613f40138d2d003e037406d838f01b203444b6848f01760acc93b816306f232da038c5e509fa009c696801f1d36003c009800b01ce1c9c66180dd01b601cc4d3848f12da07f40388e9b0c7e003427793b5009a1c4491740279d36003c00985e502024a0c678800d0c1602742e7872701f610c401383c88203039c2f284411a5a1c9c08080718cda0d640384101888234b403985e50c1618fc9a085cf001a391c2778e7d006e0e7c03140ff81fe1c9a02fc4fd00be03ec270916709d2013401b82dd09bd01b62bb87890bfa46f202fc0fb0ad213f4037810904021384030806d00be459c8d8801f0202137c037810901aa4c14158908d0f0a00343d381ea80df07f426f402185620084130828a802b00540374013802a004a026c015009901de00a8076801b005400640f1802a03c2084c015252d041e00a8336820700548d74101802a0d5207fc015021903f600a8c3e81e7005461e40ed802a2192074c015150d038e00a8a7281bb00544fa40db802a2c2a06cc0151561034600a895a819b00544f040cb802a273a064c0151469030e00a899c8183005456e40bf802a2cea05dc01514fd02de00a8a16816b00544a4402d8b6e03ea00ac02d0cde0052057d159003d0056007801515c902ae24b801e80d7044478880a2802f19ec00f4015802a005c08780ae802f01ac055801701864e6c00a4017802a01ac9cd81f5002e05741c980d90fa61e8c0198578802f02ac33b89190cee01ac0558015001627549cd8017016a299a00bc0150ad24e6c00b40b58156057406184a301b101ae00a806b015f01840ae406b8c9a039c8b3839301b21f4c3d1806b03ea039c125867701562462035c0d90fa61e0407d806b015e007a035c0150156030c1b9806a815f484c0e340ab8f5a0052053d137003d005605591c70016029c00a810f072617348af80ab8cde00562b48014814f15a43e980d9002902361e580fa80df01841688439021e004c046836d00de03d40538a73146a0ad431780fb0156360c20540ab89de14f42a78c2509d214c2053c2d1014319d407a406f85a210e4277853d002613a404e806f0a61023628d804680df03ec18592830815004e56a85870cde004c026800b141e01bc4b78ad514b613f41fd8b3280df01bc0228a8c80df018462f806f00e6296c04684fd1665023656a8379069e004c026800b141e1e6c38f80710e5a182c19c40138e7a004c696801f014e25bc27780a1151a0234055807314b502ae053896f0016283c696801f002613bc39e8b250916044c08f40a789de) (ReplayFast.packedGroup 6 0x9401584850d65004e001800500ce009401585490a82013c00a8f9102fe017c00586bd03b2314c06e80b9015e004c21e4005802a013c001805f00ce002c0e984130042182c030857b000a1af493880491a1d00160338025000a044c02f848501a1001670a8e0d01ee318a001c067004a019c7ba8067009e00542098ef90a36017c005800306da112c2a480050032047c0868e188033015c033807702363852001c06700be013c01383950072090c03481370036104401b8003000a01f407581a11c19000e03380690036013c02f81370822006419d8243047a009c1ca8ef90a36002c2a4844b00061f5c2f58063131236e466a8b8d1bea09b44464039804e0e540338ef900ae146c02f804f001601e42a085490676112c034905906e6006c206803902723f0c0d080671aa6384c26380768073013c0338d511bf22e3470480391c0901e6033932900ce3be44fd807880fb380c08f8e0480f30014033807d20b201e203ec027072a019c0488e03021a382a03cc0671df201e4734801900fa0014013839500ce3be402f800b010a380c66a8d211bf211244bc80d31349021601380671df2261c132816e80f30614854402b80be013c0338137005501de7068f7518c9016602c848680bb1634171805c80eb00ec0468aac801b0314006406f81320032036c25d0019019e279800c807b194c00640358c760032010c6550019007e0278021001a001411f8d1b048a345c0ed801f1a3e0a4469f834b1df2000473d93b90fda160c2098d388043308469f816101ce3cc4699401f801a001427384ed048e308469f800f02c2039c7c38d33075e1bca003c0551235001600684f3004a003400f80bd001a007c03681471aae055c6ca8e21004237f401e806f000e13ac03384131c3a385c237858f081201dc0024021801a00d400f84eb0486008201ec01f015202940ab8d94800b01bc0038291003e00f40d58197000a33140de814718d101be0068035003e13ac11c802198d2388401080e71e62384201ac00d2126435c037800d003e01b40a38d5702a2349c0568dbd006a424c01e800703b6019c70e80751c2e0eac04780511c0e01de26381c31c3d01d6006801f212613ac2094067801a007c2758f871c2e13c4710813b00ea163c080814702a2055c0338cdd039a38446ab8d271b2a40bc09080fb0882087a03ac00d003e13ac27890311f0e38440808e1680df0034710801f09d613c42098e1702021474708406d801a31a400f84eb004202f4209402989d6003200fc00d007a002c0378d2700be007c273809d0826021470b401f803e0034708806d1c4204040738e1718d239a400d90950819007e036805f00de349c7c28c6900523e14634817f007a06dc03a8cdd2062067c0ca801e80eb025c7dd86910d3a01e4220808a80db017c04e807521523dbc70b806d1eea04ea036c05f013a01d48548f6f1c2e01b47084075801a017c04e84e700ea01dc708409d826a003203bc05f00de349c01e800b010a3e4470b4075801a139c02f806f1a4e00f4005800f21260344042870f1ede385a037c00d00de01dc849807480ef00340059191212600340379095082101d6039841280df385c994813a807b059c0378c69009e00f47c38020807b002c0b3803d1b2a01d40378227029a150c0d8801f828a007a03ac16700ea00f6005816700de31a409281331422349c01e81130382136c7c381b9028a029c8c8840c80eb06cc6ca406f801a059c09284e700d23dd400d8e1109da01b470b8137082101b60808e2080bf13b400640598cea0d8a02ac00d00ca3a6c0058a01008e2934026801109e60fec47e4053802219d406d404d809a013e273800c809b00340088e9b1639011e86b800c806f00342bf865480670634294402b82763e44015401d803a0844687402b98ca008609d8e190222385a00ad0930019004e07b805902a50036007805f001a03fc0108037004e03f41bb804f00da01cc15880d7027a104c009804d068607540af4013839204ac6d3400d8042009c01b80fd021e0be405b804f00a6002c00a806d002601dc0fe8d83001a04f4065802b013a17343d580330f1a1c6c2d382d90962437a01bc00b004e464c02a805f09de00dc010804f002a009c00981030cea00cc02380f30b4e360c09e404781e2011a02ac02100a9011e010800b004e013c094916f0016013c01380a10042002c02f851700de0dd4023406f804e013c33a80ed0026005408180332362017c0398107056a0ac4846800d027a450c2a785a720564efc0fc81ff0f421eac24984910e561d1438d8199023a3e9437d825b07450156013916f009d00860058129002600840138045002a46c408180750066035402a4021804e0084084404f8016037c0378013002a03640558021006602d407180cd056a035402680cf05b61c5c3d382d7009d02ae030806f8156011400a80d90026017c05d800b019a00cc03740ab8016005400980d90186033402f80b500ea00cc2778055809a00dc0678271027e0462029c05f00e602fc1bd80e8802b1eb4005805f09de0052015c06d004e004c02f8073001a04f401587da809f003409e902a802b056c0948053002600dc0268015004e003409e854f02b2033c8d84015804e137c00a806100aa013c0798f110e2e1e9c02980ca809f19d40274055808a009c8b7804f80aa))) (q (q (ReplayFast.packedGroup 5 0x26c02f804501f1005e33a801f0b2a162c01e80170a9e0acc31585830bae0074333830100861f1c3c684cf001201cc02e80290021010e02180110912002402e8028808701cc2098d69038238f200ec675003e16542c5821d002e0acc315858300c61c7c00e80430012014426284131c7a070c0e540518cea005c00f858b0b2a018c31582b30e3e007402180090f1a198426440438a9e0acc3158073002201748488073002208842a782b3008607fc028803e80870aac02140638cea007c2c5801700c6017c00840638e260acc315854f0f8e0124255902480bb01cc02dc03b0021014605980d309121234028401f8cea00f400b82b30bae007c008803b02960024014c2d10052305c00d803e803f005c016854f056618ac2c18073001201c42cd87b30d1a007c333841300da38f201ec017056618ac01e81fd0e2e1c443d3871d207a162c331801e802f160c2eb8675001e17bc033802b004a233c00b858b0b2a01b402080811c7a199c0e581bf036a260c6a6404187e6103c1dd85ce802f003c33a85d700ce233c2f78025005600842ec85db0c56005c6d98c590082199c6f781b7038236340c88d4e808301a46f080c7037e06d404d4017801e19d42eb808500ce233c2f780250056008402e82b30bb2176c2c185890b0a021c0fd81f700da010400480730022034c031803f002e01d2020c2b30c56160c260804108261c7c04087c700b6124424981ac810f313c6d88e5d01ce36ba042c5d70cea003c60b899880bb003c421400380ba000a009c01302b901f6009809e80f3004c0974077802604c2035c013010d0106009804080d3004c08a406380263a3a02bc3410005012600990848087004c8f4403f8026472a01ec01324d500e600990d4806f004c878403580263c52017c03d000500ae1238002804b08ec00140218482000a00fc013060500760098304803725d406988808033007c00ac0150236044460f40159846045c69d4005802601aa001c04700ce005400780030016008401a8ae3024600741588aee80070054009804f0826019c02f800b00060064013886d000a006c012803f01290096005805f00ce000c07c8093036a21a200dc06700be002c0018019004e21b4002804f0036000c02f80671aaa3be402b8e0519b200bc0da80771b26049c0c38873011a039200dc4a100e2050a00cc00b00be019c00180f9009e053a002c00b00be000c03380f9009e009c002814f0027019c012400590da010c1bf85bf0162064c0084003806e001400a8067004a013c00180130032053c015854902fe009c00d8045012100de01380450729006e6308d511f72364200cc0670016) (ReplayFast.packedGroup 4 0x40038027001e004c00a804f1669005600080070cea004c0278008802718cc1598489020a01c401c8022800f009c023800f000e297433a8a30800f011c003805f004e019452640078002019c02380270076004c01682f5000d004e00983671159001e013804700ce007445e4003807600fa000c05f00ce009c00b8007000603e400a80890216005c0008675040d005602f8067000603e4003804f004e005c24285191eae097c0158f8702160062001c04f00ce028c023800f002a12147ab8031005e00ac03d81d300050056022805f001e00941f4804f008e009c00b8059072a38a4017800d00ae377400f8e250b1e47d2003c06100be013c03380a3008e009c00b80070066272c5048925039201f2001c05f00fe42a400181c1002900ce33a80178066011c4dc802713c618bc00789dd009e002400b800d0281005e2a7802d002e01c42b890390b2d00ce02f800f00b62772014c05f00aa2592012c05f0065008602f8064803f002c03d4015803e00540b2401f82920f6c041809a803b003c33a806f119d005e33a80170bae0074023800b1372003c60b85ef146226040108025005a07f46d985951b8900762c185d70081005e0058675002e003c4ee82f90b06197c2eb802d00ce01b404a85ef008200ac0128de90cce072c1ca81b5037e)) (q (ReplayFast.packedGroup 3 0x9c33a80088003009c02380050cea019c000800716922984001890c8013017c595400580be004c008803b000a005402780091d0a1e2438d805f0002019c02391a70b7e00d42a2820d00922862002c05f0026004401d8001008a019c023804f00123a143c4871b00c2005c069801b03fa001200bc06b00f1005602f80130022000403380470b7e00fc01b82b303fa2602009c007001a2b4a003c001000e0acc009802d002a052c02f854f004e00440108183005201844d54015802a017c0264015802600b40008007007601dc033806f0026001c000800381a60acc00140138026009c00780670095004e02f800f00a6) (ReplayFast.packedGroup 0 0xb001e003400280070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27914 : (runProg 6 (evenMask 217) (s27914,get4 s27914 0) p27914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h96 h100 h108 h112 h116 h117 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27914 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4059,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),Z5381,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1782,(R Z6682 u116 116),Z1782,Z1782⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7703 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z293,(R Z4771 u96 96),Z293,Z293⟩,⟨Z1114,Z5549,Z1114,Z1114⟩,⟨(R (R Z2054 u48 48) u56 56),Z6863,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3322⟩,⟨⟨Z493,Z4877,Z493,Z493⟩,⟨Z1358,(R Z5701 u100 100),Z1358,Z1358⟩,⟨(R Z2321 u61 61),Z7059,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3530⟩,⟨⟨Z653,(R Z5209 u96 96),Z653,Z653⟩,⟨Z1562,Z6126,Z1562,Z1562⟩,⟨(R (R Z2612 u116 116) u118 118),Z7372,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4283,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z932,Z5425,Z932,Z932⟩,⟨Z1828,Z6743,Z1828,Z1828⟩,⟨Z3018,(R Z7761 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),Z4791,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R (R Z5593 u96 96) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z6893,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3376⟩,⟨⟨(R u79 Z538 79),Z4947,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1393,Z5767,Z1393,Z1393⟩,⟨(R u126 Z2394 126),Z7128,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3575⟩,⟨⟨Z695,(R Z5249 u100 100),Z695,Z695⟩,⟨(R u64 Z1626 64),Z6294,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2656,Z7463,Z2656,Z2656⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4439 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R Z5452 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,Z6783,Z1924,Z1924⟩,⟨(R u121 Z3056 121),(R Z7852 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4824,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5617 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6936,Z2189,Z2189⟩,Z3430⟩,⟨⟨(R Z572 u44 44),(R Z4982 u96 96),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z1424,Z5830,Z1424,Z1424⟩,⟨(R u112 (R u108 Z2485 108) 112),Z7192,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3612⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5318,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1706,Z6414,Z1706,Z1706⟩,⟨(R Z2690 u20 20),Z7530,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3825⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4647,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u117 Z1058 117),Z5502,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1974 u118 118),Z6839,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u64 Z3219 64)⟩,⟨⟨Z473,(R Z4847 u100 100),Z473,Z473⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5655 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z7001,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3471⟩,⟨⟨Z605,Z5016,Z605,Z605⟩,⟨(R Z1496 u125 125),Z5998,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2547 121),Z7266,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3658⟩,⟨⟨(R u65 Z840 65),(R Z5350 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z6558,Z1755,Z1755⟩,⟨(R Z2850 u56 56),(R Z7603 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4091,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,Z5389,Z897,Z897⟩,⟨Z1791,Z6715,Z1791,Z1791⟩,⟨(R u121 Z2953 121),Z7738,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4776,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1125 u118 118),Z5558,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2086 57),Z6869,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3328⟩,⟨⟨(R Z514 u15 15),Z4893,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1370,Z5715,Z1370,Z1370⟩,⟨(R Z2345 u125 125),Z7072,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3546⟩,⟨⟨(R Z673 u30 30),(R Z5222 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1578 u15 15),Z6142,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2619,(R Z7390 u116 116),Z2619,Z2619⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4319 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R Z5432 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1837,Z6754,Z1837,Z1837⟩,⟨(R u57 Z3022 57),(R Z7774 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4798,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5599 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2136,Z6898,Z2136,Z2136⟩,Z3384⟩,⟨⟨Z548,(R Z4953 u96 96),Z548,Z548⟩,⟨Z1398,Z5781,Z1398,Z1398⟩,⟨Z2418,(R Z7135 u116 116),Z2418,Z2418⟩,Z3585⟩,⟨⟨Z701,Z5275,Z701,Z701⟩,⟨(R u1 Z1666 1),Z6330,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2660 u116 116),(R Z7481 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4465 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),Z5465,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1937,Z6788,Z1937,Z1937⟩,(R u121 Z3060 121)⟩,⟨⟨Z443,(R Z4828 u96 96),Z443,Z443⟩,⟨(R u121 Z1277 121),(R Z5624 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u44 44),Z6949,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3441⟩,⟨⟨(R u108 Z582 108),(R Z4989 u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1435 84),Z5856,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z7200 u116 116),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3621⟩,⟨⟨Z770,Z5325,Z770,Z770⟩,⟨Z1720,(R Z6442 u116 116),Z1720,Z1720⟩,⟨(R u117 Z2758 117),Z7568,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3837⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4735,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1077,(R Z5511 u96 96),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6843,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3254⟩,⟨⟨Z479,Z4851,Z479,Z479⟩,⟨Z1322,(R Z5663 u100 100),Z1322,Z1322⟩,⟨(R u112 (R u108 Z2275 108) 112),Z7011,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,Z3491⟩,⟨⟨(R Z623 u15 15),Z5027,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u126 Z1533 126),Z6030,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2560,(R Z7276 u116 116),Z2560,Z2560⟩,Z3670⟩,⟨⟨(R u65 Z849 65),(R Z5354 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),(R Z6594 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u117 Z2862 117),Z7615,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4191,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z904 84),Z5407,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6725,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u121 Z2961 121),Z7743,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4783,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5579,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),Z6885,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3352⟩,⟨⟨(R Z519 u15 15),(R Z4925 u100 100),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1381,Z5738,Z1381,Z1381⟩,⟨(R u126 Z2380 126),Z7077,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3563⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5236 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u79 Z1595 79),Z6182,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2626,Z7444,Z2626,Z2626⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4371 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R Z5437 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,Z6759,Z1871,Z1871⟩,⟨(R u57 Z3032 57),(R Z7794 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4803,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5606 u96 96),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6908,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3390⟩,⟨⟨Z554,Z4964,Z554,Z554⟩,⟨Z1406,Z5795,Z1406,Z1406⟩,⟨(R u112 Z2430 112),Z7145,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3594⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5298,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1692 65),Z6362,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2664 u116 116),Z7494,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4547,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5476,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1954,Z6808,Z1954,Z1954⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨Z453,(R Z4833 u96 96),Z453,Z453⟩,⟨Z1288,(R Z5631 u96 96),Z1288,Z1288⟩,⟨(R u108 Z2217 108),Z6977,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3449⟩,⟨⟨(R u108 Z587 108),(R Z4993 u100 100),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1461,Z5958,Z1461,Z1461⟩,⟨(R u57 Z2515 57),Z7248,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3642⟩,⟨⟨(R u79 Z785 79),Z5339,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1729,Z6502,Z1729,Z1729⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7590,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4740,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5516 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6848,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z485,Z4858,Z485,Z485⟩,⟨Z1337,(R Z5675 u100 100),Z1337,Z1337⟩,⟨(R u108 Z2284 108),(R Z7029 u116 116),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3503⟩,⟨⟨(R u79 Z629 79),Z5049,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u126 Z1545 126),Z6074,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7297,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3677⟩,⟨⟨(R u65 Z856 65),Z5363,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z6618,Z1763,Z1763⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7631,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R Z4003 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4263 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R Z5418 u96 96),Z909,Z909⟩,⟨Z1821,Z6733,Z1821,Z1821⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7752 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4787 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R (R Z5588 u96 96) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6889,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3359⟩,⟨⟨(R u79 Z526 79),(R Z4940 u100 100),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1389,Z5753,Z1389,Z1389⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7097,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3569⟩,⟨⟨Z686,(R Z5241 u96 96),Z686,Z686⟩,⟨Z1612,Z6222,Z1612,Z1612⟩,⟨Z2635,(R Z7451 u116 116),Z2635,Z2635⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4419,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R Z5443 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1903 117),Z6767,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z3046 121),(R Z7810 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4808,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),(R Z5611 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2166 108),Z6922,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3424⟩,⟨⟨Z563,Z4978,Z563,Z563⟩,⟨(R Z1415 u20 20),Z5810,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u112 (R u79 Z2437 79) 112),Z7153,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3608⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5314 u96 96),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1700 65),Z6382,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,Z7522,Z2674,Z2674⟩,Z3800⟩⟩,⟨⟨⟨Z156,Z4587,Z156,Z156⟩,⟨Z1044,Z5487,Z1044,Z1044⟩,⟨Z1965,(R Z6816 u116 116),Z1965,Z1965⟩,(R u126 Z3206 126)⟩,⟨⟨Z461,(R Z4839 u100 100),Z461,Z461⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5645 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2223 108),Z6994,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3456⟩,⟨⟨(R u108 Z591 108),Z5006,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1475,Z5978,Z1475,Z1475⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7254,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3649⟩,⟨⟨Z811,(R Z5343 u96 96),Z811,Z811⟩,⟨Z1738,Z6534,Z1738,Z1738⟩,⟨Z2842,(R Z7595 u116 116),Z2842,Z2842⟩,Z3863⟩⟩,⟨⟨⟨Z269,Z4745,Z269,Z269⟩,⟨Z1105,(R Z5531 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6856,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317⟩,⟨⟨Z489,Z4863,Z489,Z489⟩,⟨Z1341,(R Z5686 u100 100),Z1341,Z1341⟩,⟨Z2310,Z7045,Z2310,Z2310⟩,Z3519⟩,⟨⟨(R u79 Z641 79),Z5197,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1554,Z6102,Z1554,Z1554⟩,⟨(R (R Z2586 u54 54) u58 58),Z7322,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3691⟩,⟨⟨Z873,Z5374,Z873,Z873⟩,⟨Z1770,Z6642,Z1770,Z1770⟩,⟨(R u57 Z2941 57),Z7688,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4063,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u20 20),Z5382,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1787,(R Z6702 u116 116),Z1787,Z1787⟩,⟨(R u121 Z2949 121),Z7733,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4772 u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1116,Z5550,Z1116,Z1116⟩,⟨(R (R Z2055 u48 48) u56 56),Z6864,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3323⟩,⟨⟨Z497,Z4881,Z497,Z497⟩,⟨Z1363,(R Z5707 u100 100),Z1363,Z1363⟩,⟨Z2336,Z7060,Z2336,Z2336⟩,Z3531⟩,⟨⟨Z654,(R Z5210 u100 100),Z654,Z654⟩,⟨Z1564,Z6130,Z1564,Z1564⟩,⟨Z2613,(R Z7375 u116 116),Z2613,Z2613⟩,Z3710⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4291,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z935,Z5426,Z935,Z935⟩,⟨Z1830,(R Z6746 u116 116),Z1830,Z1830⟩,⟨(R u57 Z3019 57),(R Z7768 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4793,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z5596 u96 96) u100 100),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6894,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨(R Z543 u67 67),Z4950,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1394,Z5774,Z1394,Z1394⟩,⟨Z2401,Z7129,Z2401,Z2401⟩,Z3579⟩,⟨⟨Z696,(R Z5256 u100 100),Z696,Z696⟩,⟨(R Z1627 u30 30),Z6298,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2657,(R Z7466 u116 116),Z2657,Z2657⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4445 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R Z5453 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,Z6784,Z1925,Z1925⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z431 65),Z4825,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5619 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,Z6937,Z2200,Z2200⟩,Z3433⟩,⟨⟨(R u108 Z576 108),(R Z4983 u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1428 84),Z5831,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z7193,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3613⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5319,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1712,Z6418,Z1712,Z1712⟩,⟨(R (R Z2691 u20 20) u56 56),Z7532,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4687,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u117 Z1067 117),Z5508,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1975 u118 118),Z6840,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u64 Z3220 64)⟩,⟨⟨Z476,(R Z4848 u100 100),Z476,Z476⟩,⟨Z1317,(R Z5658 u100 100),Z1317,Z1317⟩,⟨(R u108 Z2271 108),Z7002,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3472⟩,⟨⟨Z609,Z5019,Z609,Z609⟩,⟨(R Z1497 u125 125),Z6002,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2548 121),Z7267,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨(R u65 Z843 65),(R Z5351 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z6562 u116 116),Z1756,Z1756⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7605,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4099,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z901 84),Z5395,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1805,Z6716,Z1805,Z1805⟩,⟨(R u121 Z2955 121),(R Z7739 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4778,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1126 u118 118),Z5564,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2089 57),(R Z6876 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3337⟩,⟨⟨(R Z515 u15 15),Z4896,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1375,Z5723,Z1375,Z1375⟩,⟨(R Z2346 u125 125),Z7073,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3547⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5233,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1579 u15 15),(R Z6162 u116 116),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2620,Z7413,Z2620,Z2620⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4331,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z5433 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1839 u44 44),Z6755,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z3029 57),Z7777,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z4799,Z387,Z387⟩,⟨(R Z1206 u56 56),(R Z5600 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2145,(R Z6899 u116 116),Z2145,Z2145⟩,Z3385⟩,⟨⟨Z549,(R Z4954 u100 100),Z549,Z549⟩,⟨Z1400,Z5782,Z1400,Z1400⟩,⟨(R (R Z2423 u15 15) u48 48),Z7137,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3589⟩,⟨⟨Z702,Z5276,Z702,Z702⟩,⟨(R u1 Z1672 1),Z6338,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u116 116),(R Z7488 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4467 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5471,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6790,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3069⟩,⟨⟨Z446,(R Z4829 u96 96),Z446,Z446⟩,⟨(R u121 Z1279 121),(R Z5626 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u44 44),Z6961,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3443⟩,⟨⟨Z583,(R Z4990 u96 96),Z583,Z583⟩,⟨(R u84 Z1440 84),Z5862,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R u112 Z2504 112) u128 128),Z7217,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3633⟩,⟨⟨(R Z779 u15 15),Z5326,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1723,Z6446,Z1723,Z1723⟩,⟨(R u117 Z2761 117),Z7578,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4736,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5512 u96 96),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6845,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z480,Z4853,Z480,Z480⟩,⟨Z1326,(R Z5670 u100 100),Z1326,Z1326⟩,⟨(R u108 Z2278 108),(R Z7014 u116 116),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3498⟩,⟨⟨(R Z625 u15 15),Z5034,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u126 Z1535 126),Z6054,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2563,Z7277,Z2563,Z2563⟩,Z3672⟩,⟨⟨(R u65 Z851 65),(R Z5357 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),Z6602,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 Z2914 120),(R Z7616 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4195,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),Z5410,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6726,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u121 Z2962 121),Z7745,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4784,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5580,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),Z6886,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3353⟩,⟨⟨Z522,Z4932,Z522,Z522⟩,⟨Z1385,Z5741,Z1385,Z1385⟩,⟨(R u126 Z2382 126),(R Z7080 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3564⟩,⟨⟨Z679,(R Z5237 u96 96),Z679,Z679⟩,⟨(R u79 Z1598 79),Z6194,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2629,Z7446,Z2629,Z2629⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4383,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5438 u96 96),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1893,Z6761,Z1893,Z1893⟩,⟨(R u57 Z3033 57),Z7798,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4804,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z5607 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6909,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3413⟩,⟨⟨Z557,Z4965,Z557,Z557⟩,⟨Z1407,Z5805,Z1407,Z1407⟩,⟨(R u112 (R u79 Z2431 79) 112),Z7147,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3595⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5301,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1694 65),Z6366,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z7499 u116 116),Z2665,Z2665⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4555,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5479,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1957,Z6810,Z1957,Z1957⟩,(R u108 Z3107 108)⟩,⟨⟨Z456,(R Z4836 u96 96),Z456,Z456⟩,⟨Z1290,(R Z5638 u96 96),Z1290,Z1290⟩,⟨(R u108 Z2219 108),Z6982,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3451⟩,⟨⟨(R u108 Z588 108),(R Z4996 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5962,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2516 57),Z7249,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3644⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5340 u96 96) u100 100),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1734,Z6514,Z1734,Z1734⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7591,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3859⟩⟩,⟨⟨⟨Z247,Z4741,Z247,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5519 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6849,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z486,Z4859,Z486,Z486⟩,⟨Z1338,(R Z5678 u100 100),Z1338,Z1338⟩,⟨(R u112 (R u108 Z2287 108) 112),Z7038,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,Z3505⟩,⟨⟨Z632,Z5056,Z632,Z632⟩,⟨(R u126 Z1546 126),Z6082,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7298,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3679⟩,⟨⟨Z859,Z5367,Z859,Z859⟩,⟨(R Z1764 u100 100),(R Z6622 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7633,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4267 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R Z5419 u100 100),Z915,Z915⟩,⟨Z1822,Z6738,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7753,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4788,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z5589 u96 96) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6890,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨Z529,Z4942,Z529,Z529⟩,⟨Z1390,Z5759,Z1390,Z1390⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7102,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3570⟩,⟨⟨Z689,(R Z5242 u96 96),Z689,Z689⟩,⟨Z1614,(R Z6226 u116 116),Z1614,Z1614⟩,⟨Z2637,Z7453,Z2637,Z2637⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4427 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R Z5444 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1905 117),Z6769,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z3047 121),(R Z7825 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4811,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5612 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2175 108),Z6923,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3425⟩,⟨⟨(R Z569 u44 44),(R (R Z4979 u96 96) u100 100),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R Z1419 u20 20),Z5816,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2439,(R Z7156 u116 116),Z2439,Z2439⟩,Z3609⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5315 u100 100),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1701 65),Z6390,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z7524,Z2680,Z2680⟩,Z3818⟩⟩,⟨⟨⟨Z159,Z4615,Z159,Z159⟩,⟨(R Z1046 u53 53),Z5497,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1968,Z6817,Z1968,Z1968⟩,(R u126 Z3209 126)⟩,⟨⟨Z462,(R Z4840 u100 100),Z462,Z462⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5646 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2224 108),Z6995,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3458⟩,⟨⟨(R u108 Z592 108),Z5010,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1478,Z5982,Z1478,Z1478⟩,⟨(R u121 Z2541 121),(R Z7255 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩,⟨⟨(R u1 Z814 1),(R Z5344 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z6538,Z1743,Z1743⟩,⟨Z2843,Z7596,Z2843,Z2843⟩,Z3864⟩⟩,⟨⟨⟨Z270,Z4746,Z270,Z270⟩,⟨Z1107,Z5532,Z1107,Z1107⟩,⟨Z2030,Z6857,Z2030,Z2030⟩,Z3318⟩,⟨⟨Z490,Z4866,Z490,Z490⟩,⟨Z1346,(R Z5696 u100 100),Z1346,Z1346⟩,⟨(R (R Z2316 u46 46) u61 61),Z7048,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3521⟩,⟨⟨Z644,Z5206,Z644,Z644⟩,⟨Z1557,Z6110,Z1557,Z1557⟩,⟨(R (R Z2607 u116 116) u118 118),Z7357,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3692⟩,⟨⟨Z881,Z5376,Z881,Z881⟩,⟨Z1771,(R Z6646 u116 116),Z1771,Z1771⟩,⟨(R u57 Z2945 57),Z7690,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4071 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z5384,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,(R Z6710 u116 116),Z1788,Z1788⟩,⟨(R u121 Z2951 121),Z7734,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4774,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1119,Z5551,Z1119,Z1119⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z6867 u116 116),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,Z3325⟩,⟨⟨Z503,Z4882,Z503,Z503⟩,⟨Z1364,Z5711,Z1364,Z1364⟩,⟨(R Z2342 u125 125),Z7061,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3534⟩,⟨⟨Z657,Z5220,Z657,Z657⟩,⟨Z1566,Z6134,Z1566,Z1566⟩,⟨Z2614,Z7378,Z2614,Z2614⟩,Z3712⟩⟩,⟨⟨⟨Z35,Z4307,Z35,Z35⟩,⟨(R Z938 u20 20),Z5429,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,Z6749,Z1831,Z1831⟩,⟨(R u57 Z3020 57),Z7769,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4794,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),(R (R Z5597 u96 96) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z6895,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3380⟩,⟨⟨Z546,Z4951,Z546,Z546⟩,⟨Z1395,Z5777,Z1395,Z1395⟩,⟨Z2412,Z7130,Z2412,Z2412⟩,Z3581⟩,⟨⟨Z699,Z5258,Z699,Z699⟩,⟨Z1659,Z6302,Z1659,Z1659⟩,⟨Z2658,Z7469,Z2658,Z2658⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4447 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),Z5454,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,Z6785,Z1928,Z1928⟩,(R u121 Z3058 121)⟩,⟨⟨Z436,(R (R Z4826 u96 96) u100 100),Z436,Z436⟩,⟨(R u121 Z1274 121),(R Z5620 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2202,Z6938,Z2202,Z2202⟩,Z3437⟩,⟨⟨(R u108 Z579 108),(R Z4985 u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u84 Z1429 84),Z5837,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z7197,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3619⟩,⟨⟨(R u79 Z754 79),Z5321,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1714,Z6422,Z1714,Z1714⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7550 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3833⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4729,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5509 u96 96) u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z1976 u118 118),Z6841,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u64 Z3221 64)⟩,⟨⟨Z477,Z4849,Z477,Z477⟩,⟨Z1319,(R Z5661 u100 100),Z1319,Z1319⟩,⟨(R u108 Z2272 108),(R Z7007 u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3475⟩,⟨⟨(R Z620 u15 15),Z5020,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1498 u125 125),Z6010,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7270 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R Z5352 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z6566,Z1757,Z1757⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7607,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4115,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z902 84),Z5396,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6723,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u121 Z2956 121),Z7741,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4779,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u118 118),Z5575,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2091 57),(R Z6883 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3339⟩,⟨⟨Z517,Z4897,Z517,Z517⟩,⟨Z1377,Z5726,Z1377,Z1377⟩,⟨(R Z2347 u125 125),Z7074,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3548⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5234,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u79 Z1591 79),Z6174,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2622,(R Z7421 u116 116),Z2622,Z2622⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4339,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5434 u96 96),Z943,Z943⟩,⟨(R Z1842 u44 44),Z6756,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u57 Z3030 57),(R Z7780 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4800 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5602 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6900,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z551,Z4956,Z551,Z551⟩,⟨Z1401,Z5788,Z1401,Z1401⟩,⟨(R (R Z2425 u15 15) u48 48),Z7138,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3591⟩,⟨⟨Z703,Z5283,Z703,Z703⟩,⟨Z1680,(R Z6342 u116 116),Z1680,Z1680⟩,⟨(R Z2662 u116 116),Z7491,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4491 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5472,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6791 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3071⟩,⟨⟨Z450,(R Z4830 u96 96),Z450,Z450⟩,⟨(R u121 Z1280 121),(R Z5627 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2213 u44 44),Z6972,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3445⟩,⟨⟨(R u108 Z585 108),(R Z4991 u100 100),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1443 u96 96),Z5868,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2507,Z7220,Z2507,Z2507⟩,Z3635⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z5327 u96 96),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1724,Z6474,Z1724,Z1724⟩,⟨(R u117 Z2764 117),Z7588,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4738 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5513 u96 96),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z6846 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z482,Z4854,Z482,Z482⟩,⟨Z1331,(R Z5671 u100 100),Z1331,Z1331⟩,⟨(R u112 (R u108 Z2280 108) 112),Z7017,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3500⟩,⟨⟨(R u79 Z626 79),Z5042,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u126 Z1536 126),Z6062,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2570,Z7278,Z2570,Z2570⟩,Z3674⟩,⟨⟨(R u65 Z853 65),(R Z5361 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),Z6606,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7625 u116 116),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,(R Z3997 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4203 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),Z5411,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6731,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2963 121),(R Z7746 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4785,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1139 7),Z5586,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z6887,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3355⟩,⟨⟨Z523,Z4937,Z523,Z523⟩,⟨Z1387,Z5745,Z1387,Z1387⟩,⟨(R u126 Z2384 126),Z7085,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3566⟩,⟨⟨Z680,(R Z5238 u96 96),Z680,Z680⟩,⟨(R (R Z1601 u87 87) u96 96),Z6198,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2632,Z7448,Z2632,Z2632⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4391,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R Z5441 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1894 u53 53),(R Z6762 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3034 57),(R Z7801 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4805,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1242 57),(R Z5608 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6911,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3415⟩,⟨⟨Z558,(R Z4966 u96 96),Z558,Z558⟩,⟨Z1410,Z5806,Z1410,Z1410⟩,⟨(R u112 Z2433 112),Z7149,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3596⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5305,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1695 65),Z6370,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,Z7502,Z2668,Z2668⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4559,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5480,Z1023,Z1023⟩,⟨Z1959,Z6811,Z1959,Z1959⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z459,(R Z4837 u96 96),Z459,Z459⟩,⟨Z1291,(R Z5641 u96 96),Z1291,Z1291⟩,⟨(R u108 Z2220 108),Z6992,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3452⟩,⟨⟨Z589,(R Z5000 u100 100),Z589,Z589⟩,⟨(R (R Z1470 u30 30) u61 61),Z5970,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),Z7250,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3645⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z5341 u96 96),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1735,Z6522,Z1735,Z1735⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7592,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3860⟩⟩,⟨⟨⟨Z267,Z4742,Z267,Z267⟩,⟨Z1103,(R Z5520 u96 96),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6851,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z487,Z4860,Z487,Z487⟩,⟨Z1339,(R Z5679 u100 100),Z1339,Z1339⟩,⟨(R u108 (R Z2292 u100 100) 108),Z7043,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3506⟩,⟨⟨Z635,(R Z5195 u96 96),Z635,Z635⟩,⟨(R Z1547 u96 96),Z6090,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2584 u58 58),Z7299,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3689⟩,⟨⟨Z864,Z5371,Z864,Z864⟩,⟨Z1765,Z6626,Z1765,Z1765⟩,⟨(R u57 Z2939 57),Z7643,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4275,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5421,Z917,Z917⟩,⟨Z1824,Z6739,Z1824,Z1824⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7754,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4789,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R (R Z5590 u96 96) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z6891,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3373⟩,⟨⟨(R u79 Z531 79),Z4944,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1391,Z5760,Z1391,Z1391⟩,⟨(R u126 Z2391 126),Z7118,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3572⟩,⟨⟨Z691,(R Z5245 u96 96),Z691,Z691⟩,⟨Z1623,Z6262,Z1623,Z1623⟩,⟨Z2651,Z7454,Z2651,Z2651⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4431 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R Z5445 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1914 117),Z6772,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3048 121),(R Z7830 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4812,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z5615 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2177 108),Z6924,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3427⟩,⟨⟨(R Z570 u44 44),(R Z4980 u96 96),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R u84 Z1422 84),Z5826,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u79 Z2443 79),Z7158,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3610⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5316,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1703 65),(R Z6394 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2688 u20 20) u56 56),Z7526,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,Z3823⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4619,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1049 u53 53),Z5498,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1971 u118 118),Z6822,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z467,(R Z4841 u100 100),Z467,Z467⟩,⟨(R Z1312 u58 58),(R Z5652 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 Z2225 108),Z6996,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3469⟩,⟨⟨Z593,Z5013,Z593,Z593⟩,⟨Z1481,Z5986,Z1481,Z1481⟩,⟨(R u121 Z2542 121),Z7257,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3653⟩,⟨⟨(R u1 Z817 1),(R Z5346 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z6542,Z1744,Z1744⟩,⟨(R (R Z2848 u53 53) u56 56),Z7597,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3866⟩⟩,⟨⟨⟨Z290,Z4749,Z290,Z290⟩,⟨Z1108,Z5536,Z1108,Z1108⟩,⟨(R Z2052 u48 48),Z6858,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3319⟩,⟨⟨Z491,Z4867,Z491,Z491⟩,⟨Z1347,(R Z5697 u100 100),Z1347,Z1347⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7051 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3524⟩,⟨⟨(R Z650 u69 69),Z5207,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1558,Z6114,Z1558,Z1558⟩,⟨(R (R Z2608 u116 116) u118 118),Z7362,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3696⟩,⟨⟨Z882,Z5377,Z882,Z882⟩,⟨Z1773,Z6650,Z1773,Z1773⟩,⟨(R u57 Z2946 57),Z7692,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4083,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z5388,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1790,Z6713,Z1790,Z1790⟩,⟨(R u121 Z2952 121),Z7736,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4775,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1124 u118 118),Z5557,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2083,Z6868,Z2083,Z2083⟩,Z3326⟩,⟨⟨Z509,Z4892,Z509,Z509⟩,⟨Z1365,Z5712,Z1365,Z1365⟩,⟨(R Z2344 u125 125),Z7068,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3545⟩,⟨⟨Z663,Z5221,Z663,Z663⟩,⟨(R Z1574 u15 15),Z6138,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2617,(R Z7381 u116 116),Z2617,Z2617⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4311,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R Z5431 u96 96) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1834,Z6752,Z1834,Z1834⟩,⟨(R u57 Z3021 57),Z7771,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4797,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5598 u96 96),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2131,Z6896,Z2131,Z2131⟩,Z3382⟩,⟨⟨Z547,Z4952,Z547,Z547⟩,⟨Z1397,Z5778,Z1397,Z1397⟩,⟨Z2413,Z7132,Z2413,Z2413⟩,Z3583⟩,⟨⟨Z700,Z5266,Z700,Z700⟩,⟨(R u1 Z1663 1),Z6318,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z7472 u116 116),Z2659,Z2659⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4463 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),Z5462,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,Z6786,Z1931,Z1931⟩,(R u121 Z3059 121)⟩,⟨⟨Z440,(R Z4827 u96 96),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5623 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6939,Z2207,Z2207⟩,Z3439⟩,⟨⟨(R u108 Z581 108),(R Z4986 u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1434 84),Z5855,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u112 (R u108 Z2493 108) 112),Z7199,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3620⟩,⟨⟨Z758,Z5322,Z758,Z758⟩,⟨Z1715,Z6430,Z1715,Z1715⟩,⟨(R u117 Z2757 117),(R Z7559 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4731,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1076,(R Z5510 u96 96),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6842,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3231⟩,⟨⟨Z478,Z4850,Z478,Z478⟩,⟨Z1320,(R Z5662 u100 100),Z1320,Z1320⟩,⟨(R u112 (R u108 Z2274 108) 112),Z7009,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3489⟩,⟨⟨(R Z621 u15 15),Z5021,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1499 u125 125),(R Z6022 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7273,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3665⟩,⟨⟨(R u65 Z847 65),(R Z5353 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z6570,Z1758,Z1758⟩,⟨(R u120 Z2856 120),Z7613,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),Z5406,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6724,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u121 Z2957 121),Z7742,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4782,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5576,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6884,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3351⟩,⟨⟨(R Z518 u15 15),Z4903,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1379,Z5730,Z1379,Z1379⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7075,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3550⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5235 u96 96) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1592,Z6178,Z1592,Z1592⟩,⟨Z2623,Z7437,Z2623,Z2623⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4347,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R Z5435 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1843 u44 44),Z6757,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u57 Z3031 57),(R Z7789 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4801 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5603 u96 96),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6907,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z552,Z4958,Z552,Z552⟩,⟨Z1404,Z5794,Z1404,Z1404⟩,⟨(R u112 Z2428 112),(R Z7143 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3593⟩,⟨⟨Z704,Z5290,Z704,Z704⟩,⟨(R u65 Z1689 65),Z6358,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u116 116),Z7493,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4507 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5473,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1951,Z6793,Z1951,Z1951⟩,(R u64 Z3089 64)⟩,⟨⟨Z452,(R Z4832 u96 96),Z452,Z452⟩,⟨Z1282,(R Z5630 u96 96),Z1282,Z1282⟩,⟨Z2215,Z6974,Z2215,Z2215⟩,Z3446⟩,⟨⟨Z586,(R Z4992 u100 100),Z586,Z586⟩,⟨Z1447,Z5954,Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z7225 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3641⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z5338,(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1726,Z6494,Z1726,Z1726⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7589,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4739 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5515 u96 96),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6847,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z484,Z4857,Z484,Z484⟩,⟨Z1336,(R Z5674 u100 100),Z1336,Z1336⟩,⟨(R u112 (R u108 Z2281 108) 112),(R Z7020 u116 116),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,Z3501⟩,⟨⟨(R u79 Z628 79),Z5045,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u126 Z1544 126),Z6070,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2576,(R Z7285 u116 116),Z2576,Z2576⟩,Z3675⟩,⟨⟨(R u65 Z854 65),(R Z5362 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),Z6610,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7630 u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,(R Z3999 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4247,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,Z5417,Z908,Z908⟩,⟨Z1819,Z6732,Z1819,Z1819⟩,⟨(R (R u121 Z2964 121) u125 125),Z7749,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4786 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z5587 u96 96) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6888,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3357⟩,⟨⟨(R u79 Z525 79),(R Z4939 u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1388,Z5752,Z1388,Z1388⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7090,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3568⟩,⟨⟨Z684,(R Z5239 u96 96),Z684,Z684⟩,⟨Z1611,Z6202,Z1611,Z1611⟩,⟨Z2634,Z7450,Z2634,Z2634⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4415,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),(R Z5442 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1897 u53 53),Z6764,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z3045 121),Z7802,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4807,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R Z5609 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2164 108),Z6912,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3422⟩,⟨⟨Z560,Z4977,Z560,Z560⟩,⟨Z1413,Z5809,Z1413,Z1413⟩,⟨(R u112 (R u79 Z2434 79) 112),(R Z7150 u116 116),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3606⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5312,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1698 65),Z6374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z7512,Z2669,Z2669⟩,Z3799⟩⟩,⟨⟨⟨Z141,Z4583,Z141,Z141⟩,⟨Z1025,Z5486,Z1025,Z1025⟩,⟨Z1963,Z6813,Z1963,Z1963⟩,(R u126 Z3205 126)⟩,⟨⟨Z460,(R Z4838 u100 100),Z460,Z460⟩,⟨Z1302,(R Z5642 u96 96),Z1302,Z1302⟩,⟨(R u108 Z2222 108),Z6993,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3454⟩,⟨⟨(R u108 Z590 108),(R Z5001 u100 100),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5974,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z7252,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨(R u112 Z797 112),(R Z5342 u96 96),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1736,(R Z6526 u116 116),Z1736,Z1736⟩,⟨Z2825,Z7594,Z2825,Z2825⟩,Z3861⟩⟩,⟨⟨⟨Z268,Z4743,Z268,Z268⟩,⟨Z1104,(R Z5530 u100 100),Z1104,Z1104⟩,⟨(R u7 Z1996 7),(R Z6854 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z488,Z4862,Z488,Z488⟩,⟨Z1340,(R Z5685 u100 100),Z1340,Z1340⟩,⟨Z2295,Z7044,Z2295,Z2295⟩,Z3517⟩,⟨⟨(R u79 Z638 79),(R Z5196 u100 100),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1553,(R Z6094 u116 116),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),Z7300,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3690⟩,⟨⟨Z869,Z5372,Z869,Z869⟩,⟨Z1767,Z6634,Z1767,Z1767⟩,⟨(R u57 Z2940 57),(R Z7658 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4279,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z5422,Z928,Z928⟩,⟨Z1825,Z6741,Z1825,Z1825⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7760,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4790,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R (R Z5592 u96 96) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z6892,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3375⟩,⟨⟨Z535,Z4946,Z535,Z535⟩,⟨Z1392,Z5766,Z1392,Z1392⟩,⟨(R u126 Z2393 126),Z7123,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3574⟩,⟨⟨Z693,(R Z5246 u96 96),Z693,Z693⟩,⟨(R u64 Z1625 64),(R Z6286 u116 116),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2655,Z7461,Z2655,Z2655⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4435 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R Z5448 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6777 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z3055 121),Z7831,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4813 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5616 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,Z6925,Z2187,Z2187⟩,Z3428⟩,⟨⟨(R Z571 u44 44),(R Z4981 u96 96),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1423,Z5827,Z1423,Z1423⟩,⟨(R u112 (R u108 Z2481 108) 112),(R Z7165 u116 116),(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,Z3611⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5317,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1704 65),Z6410,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7529 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3824⟩⟩,⟨⟨⟨Z163,Z4643,Z163,Z163⟩,⟨(R u117 Z1056 117),Z5501,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1973 u118 118),(R Z6827 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3211⟩,⟨⟨Z469,(R Z4843 u100 100),Z469,Z469⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5654 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2241,(R Z6999 u116 116),Z2241,Z2241⟩,Z3470⟩,⟨⟨Z599,Z5015,Z599,Z599⟩,⟨(R Z1495 u125 125),Z5990,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7265,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3656⟩,⟨⟨(R u1 Z823 1),(R Z5347 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z6550,Z1746,Z1746⟩,⟨(R (R Z2849 u53 53) u56 56),Z7598,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3868⟩⟩,⟨⟨⟨Z291,Z4750,Z291,Z291⟩,⟨Z1110,Z5540,Z1110,Z1110⟩,⟨(R Z2053 u56 56),(R Z6861 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3321⟩,⟨⟨Z492,Z4874,Z492,Z492⟩,⟨Z1349,(R Z5700 u100 100),Z1349,Z1349⟩,⟨(R (R Z2320 u46 46) u61 61),Z7058,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3527⟩,⟨⟨Z652,Z5208,Z652,Z652⟩,⟨Z1560,Z6118,Z1560,Z1560⟩,⟨(R Z2611 u118 118),Z7370,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3707⟩,⟨⟨Z884,Z5380,Z884,Z884⟩,⟨Z1779,(R Z6666 u116 116),Z1779,Z1779⟩,⟨(R u57 Z2947 57),Z7698,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27914 ok27914)
