import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s45664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 1035922480349102124) (lf 125905692565637) (lf 125905692565637)) (node (lf 581641) (lf 5682227753418909384712) (lf 581641) (lf 581641)) (node (lf 7584145449) (lf 7674701315354766327856) (lf 7584145449) (lf 7584145449))) (node (node (lf 139275) (lf 7822230218754297856024) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 8634112153373526245428) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 7674512144379207122956) (lf 5839167571) (lf 5839167571)) (lf 1007715)) (node (node (lf 10268893331) (lf 8412526031313100505116) (lf 10268893331) (lf 10268893331)) (node (lf 11363716796102272647188) (lf 8412724216084984234060) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106603545) (lf 7969741118750436147220) (lf 48934106603545) (lf 48934106603545)) (lf 3227913)) (node (node (lf 10805813403) (lf 9371783751342576058408) (lf 10805813403) (lf 10805813403)) (node (lf 8523341871) (lf 9371999954911015813216) (lf 8523341871) (lf 8523341871)) (node (lf 53332689952801) (lf 7231979448788838760480) (lf 53332689952801) (lf 53332689952801)) (lf 3391821))) (node (node (node (lf 1409359877) (lf 98964099989515) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 819754096281436212) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410282221763) (lf 7010438362724686807048) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 8191246185913173721150) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 7822257240352062128152) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 7896161326730020814902) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 7969687071156861091852) (lf 46734814781461) (lf 46734814781461)) (lf 958549)) (node (node (lf 48929945346057) (lf 963856090218020892) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 8412724220483030745172) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 7969687076654419230742) (lf 8120901657) (lf 8120901657)) (lf 3293463)) (node (node (lf 1826967) (lf 8412697174696010661928) (lf 1826967) (lf 1826967)) (node (lf 13356277955) (lf 1144040757646000230) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 7231889378995314442276) (lf 7181475939) (lf 7181475939)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 126451891093511) (lf 13221798021) (lf 13221798021)) (node (lf 3288670245) (lf 8043735278220454035508) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920104460) (lf 7305703361494888349704) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574823) (lf 8781650085962545086532) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46731190542357) (lf 8486466127796380549144) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288702993) (lf 8634112154473037873206) (lf 3288702993) (lf 3288702993)) (node (lf 52232775721031) (lf 7305703363693911605260) (lf 52232775721031) (lf 52232775721031)) (lf 16577781975)) (node (node (lf 119307817394313) (lf 8412490009113151242280) (lf 119307817394313) (lf 119307817394313)) (node (lf 434201) (lf 8855446079352376918102) (lf 434201) (lf 434201)) (node (lf 104576584825607806998102042) (lf 7674728322658879438870) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326247)) (node (node (lf 2885984291) (lf 1053934679835361320) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 999876090942701580) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604253569890156580) (lf 8781587017975575740452) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424613))) (node (node (node (lf 614411) (lf 6641584554839210524696) (lf 614411) (lf 614411)) (node (lf 96768366002312) (lf 8265123228703135580212) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449731147) (lf 7674755336560062316552) (lf 7449731147) (lf 7449731147)) (lf 7584211025)) (node (node (lf 117108525670533) (lf 1053925883742339096) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 1008908579166224442) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415303) (lf 7969669061156398088212) (lf 135804250415303) (lf 135804250415303)) (lf 14093884496544365527102)) (node (node (lf 120409073885339) (lf 6863008542915004121128) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325099) (lf 8634103167064992415834) (lf 12819325099) (lf 12819325099)) (node (lf 12913153249393756520526) (lf 7453250302382673575962) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3309881)) (node (node (lf 55528894341157) (lf 918828890037256236) (lf 55528894341157) (lf 55528894341157)) (node (lf 6912925767) (lf 891817187676307518) (lf 6912925767) (lf 6912925767)) (node (lf 127008828350631) (lf 7231979454286396899370) (lf 127008828350631) (lf 127008828350631)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3473791) (lf 286731) (lf 286731)) (node (lf 8412490009117514285188) (lf 1080958476622889004) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 729157) (lf 6493884492663606050824) (lf 729157) (lf 729157)) (node (lf 8121098341) (lf 8781541988576371720240) (lf 8121098341) (lf 8121098341))) (node (node (lf 647215) (lf 8486313005409049673752) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 8855491096656953032756) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 5903633720499123699724) (lf 14430150867) (lf 14430150867)) (lf 811059)) (node (node (lf 14429659287) (lf 9371756723147742019612) (lf 14429659287) (lf 14429659287)) (node (lf 12148056213) (lf 1026932873280389196) (lf 12148056213) (lf 12148056213)) (node (lf 8120901719) (lf 7674701299961603538964) (lf 8120901719) (lf 8120901719)) (lf 3195149)) (node (node (lf 88521223348365) (lf 918826691014000680) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551866551) (lf 8634112179761805312100) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401054597152) (lf 8191210140623480274976) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227987))) (node (node (node (lf 2483134469) (lf 1035930175722176523) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981128999074) (lf 8264979113515059462196) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 119860459299010) (lf 6051252706886319079432) (lf 119860459299010) (lf 119860459299010)) (node (lf 13355992207350703931434) (lf 8191291221909447508030) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 10134659219) (lf 8265060162915189489688) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 954863184614424630) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486509076) (lf 7010483400919983849484) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 8121147495)) (node (node (lf 5972893717) (lf 1008892086491807772) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974220161174) (lf 8855464092651374805076) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622493337) (lf 6493992586751244533782) (lf 123709622493337) (lf 123709622493337)) (lf 3375389)) (node (node (lf 2214830105) (lf 8412724196293774934056) (lf 2214830105) (lf 2214830105)) (node (lf 13624729795) (lf 936823497136144392) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 7231916400593078714404) (lf 15369789635) (lf 15369789635)) (lf 3539291))) (node (node (node (lf 319495) (lf 6641530511643681980440) (lf 319495) (lf 319495)) (node (lf 2751766537) (lf 8634031088580233429044) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082829) (lf 7305766411889671651336) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 8191327255104513048646) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980732527781374738436) (lf 981868289704280088) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695639569) (lf 8855491097756464660534) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232641372183) (lf 7969849200743446724620) (lf 52232641372183) (lf 52232641372183)) (lf 991351)) (node (node (lf 972861642219094152) (lf 6862999535715749363752) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120606745) (lf 9371972927815693402198) (lf 8120606745) (lf 8120606745)) (node (lf 122060489244874) (lf 8781623039076013375510) (lf 122060489244874) (lf 122060489244874)) (lf 3391789)) (node (node (lf 11476967587) (lf 6715425585324827770924) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 936833392740794394) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909249589412) (lf 7969786164642314584102) (lf 125909249589412) (lf 125909249589412)) (lf 3359083))) (node (node (node (lf 42334217805837) (lf 8264898033328603856920) (lf 42334217805837) (lf 42334217805837)) (node (lf 58826892337187) (lf 981883682867068980) (lf 58826892337187) (lf 58826892337187)) (node (lf 1712209) (lf 8781623031379431981064) (lf 1712209) (lf 1712209)) (lf 16175186128)) (node (node (lf 7822122132367603810436) (lf 6641584557038233780252) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 9371972912422530613306) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 7231817312605183361044) (lf 118211661586583) (lf 118211661586583)) (lf 140204243271870)) (node (node (lf 120409073868947) (lf 8043600163634562908200) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 1035947769116541018) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862875) (lf 7969876230037792391194) (lf 140202833862875) (lf 140202833862875)) (lf 3473723)) (node (node (lf 88255274414894044227608580) (lf 8486457131592242069548) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 126458200121538) (lf 1071961172771455038) (lf 126458200121538) (lf 126458200121538)) (node (lf 135805189808295) (lf 8781505956480817807402) (lf 135805189808295) (lf 135805189808295)) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 819747494782369803) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 7822239241346715402292) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973352457) (lf 7674476113383164837896) (lf 5973352457) (lf 5973352457)) (node (lf 8120999977) (lf 7305793463174249873470) (lf 8120999977) (lf 8120999977))) (node (node (lf 3288473613) (lf 6863008534118911098904) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510409228) (lf 1144013269855305780) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698602707) (lf 7231799293808627335180) (lf 14698602707) (lf 14698602707)) (lf 2023635)) (node (node (lf 118209782145171) (lf 837755300651417628) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309031) (lf 1144026463994839116) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769429) (lf 7969876226739257507860) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 1319067) (lf 8486457129393218813992) (lf 1319067) (lf 1319067)) (node (lf 516145) (lf 8855491123045232099428) (lf 516145) (lf 516145)) (node (lf 123709622460577) (lf 7969885240535582031904) (lf 123709622460577) (lf 123709622460577)) (lf 3473749))) (node (node (node (lf 10000343173) (lf 1035951066443415563) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 837768494790950964) (lf 26940786663461) (lf 26940786663461)) (node (lf 128657491845314) (lf 6272631650169745866760) (lf 128657491845314) (lf 128657491845314)) (node (lf 130857656139978) (lf 7453376426261984362564) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10403111059) (lf 8043735262827291246616) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 981884782378696758) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 7969714092754625363980) (lf 119311307415701) (lf 119311307415701)) (lf 8523800663)) (node (node (lf 84122774184073) (lf 1035913684256079900) (lf 84122774184073) (lf 84122774184073)) (node (lf 450613) (lf 1053958869091172436) (lf 450613) (lf 450613)) (node (lf 123159866687640) (lf 6494019608349008805910) (lf 123159866687640) (lf 123159866687640)) (lf 3490077)) (node (node (lf 6509830169) (lf 8486529186987256873000) (lf 6509830169) (lf 6509830169)) (node (lf 15235375299) (lf 720652914447876108) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7674701308757696561188) (lf 15504007331) (lf 15504007331)) (lf 3342687))) (node (node (node (lf 92369178402948) (lf 8264843990133075312664) (lf 92369178402948) (lf 92369178402948)) (node (lf 97318121824421) (lf 8043744285419708792884) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362968260748) (lf 7305793433487435923464) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203907735783) (lf 8191327260602071187536) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670547) (lf 8855446045267516456984) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879678120) (lf 918836586618650682) (lf 11879678120) (lf 11879678120)) (node (lf 103367511432038939215052822) (lf 7969885229540465754124) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1007707)) (node (node (lf 32437539397651) (lf 8043591156435308150824) (lf 32437539397651) (lf 32437539397651)) (node (lf 11511308763640348606488) (lf 1080981566367072342) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 999919527894007962) (lf 6493974574551758274586) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 12013854883) (lf 810742498980167724) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839618) (lf 972865488294707232) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913024039) (lf 7305793449980110340134) (lf 6913024039) (lf 6913024039)) (lf 3506539))) (node (node (node (lf 112710479093893) (lf 756688308335345688) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204227498147) (lf 8634085131775761973300) (lf 129204227498147) (lf 129204227498147)) (node (lf 7584096337) (lf 6051198665889813790732) (lf 7584096337) (lf 7584096337)) (lf 16174940336)) (node (node (lf 7822230220957885309060) (lf 8412471988117571960860) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 9371999934020294885434) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 6125039689778361270292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371)) (node (node (lf 18143888236557) (lf 8855256902879259574312) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482925) (lf 9372026973210245202010) (lf 1482925) (lf 1482925)) (node (lf 17114603743) (lf 6272631663363885400096) (lf 17114603743) (lf 17114603743)) (lf 3309887)) (node (node (lf 125905692565667) (lf 963864886311043116) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973270597) (lf 999907976779907142) (lf 5973270597) (lf 5973270597)) (node (lf 1108012517094375590) (lf 7674737340853250474026) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 819754091852234759) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 8412535051706494795828) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50033081294923) (lf 7010429355525432049672) (lf 50033081294923) (lf 50033081294923)) (node (lf 925737) (lf 8191237178713918963774) (lf 925737) (lf 925737))) (node (node (lf 5435957257) (lf 8486322012608304431128) (lf 5435957257) (lf 5435957257)) (node (lf 11611234445) (lf 837769594302578742) (lf 11611234445) (lf 11611234445)) (node (lf 14698569875) (lf 6125012663782550487052) (lf 14698569875) (lf 14698569875)) (lf 1728691)) (node (node (lf 1677910037) (lf 8412670146501176623132) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 8634040113371674230868) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 8191291198819703324692) (lf 66526426865689) (lf 66526426865689)) (lf 3162391)) (node (node (lf 1269911) (lf 8412679160297501147176) (lf 1269911) (lf 1269911)) (node (lf 4765294659) (lf 9372026978707803340900) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 8191327234213792120864) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408215))) (node (node (node (lf 11074117765) (lf 125352379449351) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 8633995059783214399540) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 6494001586253917896712) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071985919098699946) (lf 7969930296323065118788) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7748434236364146507923) (lf 8634031073187070640152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703087) (lf 8634103147273783115830) (lf 7583703087) (lf 7583703087)) (node (lf 117112082825364) (lf 7453232280287582666764) (lf 117112082825364) (lf 117112082825364)) (lf 7986667575)) (node (node (lf 119307280507017) (lf 9372026939125384740892) (lf 119307280507017) (lf 119307280507017)) (node (lf 450585) (lf 8412697199984778100822) (lf 450585) (lf 450585)) (node (lf 12765696389844703002698) (lf 7453340372176197894166) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211559)) (node (node (lf 15100813465) (lf 8634112146776456478760) (lf 15100813465) (lf 15100813465)) (node (lf 5704884293) (lf 855760903269236748) (lf 5704884293) (lf 5704884293)) (node (lf 1876069) (lf 8191246171619522560036) (lf 1876069) (lf 1876069)) (lf 3490145))) (node (node (node (lf 11275534473) (lf 8855139800492854706200) (lf 11275534473) (lf 11275534473)) (node (lf 792726454291169416) (lf 8634040095779488186420) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 8781532959386884407304) (lf 6376005711) (lf 6376005711)) (lf 139654084813034)) (node (node (lf 117108525703317) (lf 8855464059666025971736) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466419) (lf 963872582892437562) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 5903633724897170210836) (lf 119311441748119) (lf 119311441748119)) (lf 69826438225983)) (node (node (lf 10404369013426299748362) (lf 8633886966795087544360) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11585104751532957909018) (lf 8634085152666482901082) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 7969714100451206758426) (lf 69825498701915) (lf 69825498701915)) (lf 3506485)) (node (node (lf 8338730055520019054755) (lf 837764096744439852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 1071950177655177258) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365607) (lf 8781559997477323096102) (lf 61029808365607) (lf 61029808365607)) (lf 3342703))) (node (node (node (lf 112160656171140) (lf 774702706844860440) (lf 112160656171140) (lf 112160656171140)) (node (lf 128654404575394) (lf 8634103146174271488052) (lf 128654404575394) (lf 128654404575394)) (node (lf 16107839692) (lf 7010429357724455305228) (lf 16107839692) (lf 16107839692)) (lf 958515)) (node (node (lf 10256777027746147745798) (lf 6715425576528734748700) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1482805) (lf 8486457149184428113996) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 7305631310497920057364) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 1279039888305635340) (lf 8412553059507934543912) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 1026943868396666976) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 7231916398394055458848) (lf 17114587351) (lf 17114587351)) (lf 3522881)) (node (node (lf 99517145063557) (lf 8634085127377715462188) (lf 99517145063557) (lf 99517145063557)) (node (lf 663623) (lf 999913474338046032) (lf 663623) (lf 663623)) (node (lf 8121016421) (lf 8191327239711350259754) (lf 8121016421) (lf 8121016421)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 9371981911925203976236) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973352517) (lf 5903588682303826657288) (lf 5973352517) (lf 5973352517)) (node (lf 991335) (lf 7969849220534656024624) (lf 991335) (lf 991335))) (node (node (lf 385041) (lf 8043591147639215128600) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 8855473082258443518004) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 7969660049559096819724) (lf 6107603027) (lf 6107603027)) (lf 1007699)) (node (node (lf 100615582834835) (lf 8486313007608072929308) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170917) (lf 1008918474770874444) (lf 12148170917) (lf 12148170917)) (node (lf 6510288983) (lf 7305676346494193844244) (lf 6510288983) (lf 6510288983)) (lf 3260681)) (node (node (lf 86322065875085) (lf 7822338313941447966760) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 1080987063925211232) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 7305766425083811184672) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457357))) (node (node (node (lf 2483101701) (lf 1035927976698888203) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 9371765743541136310324) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 7674521149379438624776) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355992209000575549514) (lf 8781541996272953114686) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1543675923) (lf 837753101628162072) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 8265096208204882935862) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623812) (lf 6051252709085342334988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 958517)) (node (node (lf 5972893719) (lf 981870488727535644) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 1008922872817385556) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 7010483406417541988374) (lf 123709622509781) (lf 123709622509781)) (lf 3326231)) (node (node (lf 1827007) (lf 8486484150990983086120) (lf 1827007) (lf 1827007)) (node (lf 13624713411) (lf 1080992561483350122) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 7305676355290286866468) (lf 7181492323) (lf 7181492323)) (lf 3440987))) (node (node (node (lf 7231862348606289805445) (lf 126451891093515) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 8265096207105371308084) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495237412451287052) (lf 7969786148149640167432) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574799) (lf 8781560015069509140550) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 963853891194765336) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703085) (lf 8855473083357955145782) (lf 7583703085) (lf 7583703085)) (node (lf 65427317923927) (lf 7969786150348663422988) (lf 65427317923927) (lf 65427317923927)) (lf 16577781943)) (node (node (lf 720660063086346376) (lf 8486276985408123666472) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 991285) (lf 1008923972329013334) (lf 991285) (lf 991285)) (node (lf 122610245066955) (lf 7969876227838769135638) (lf 122610245066955) (lf 122610245066955)) (lf 3195179)) (node (node (lf 2886000675) (lf 1080956277599633448) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 765694407877148694) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 8781623046772594769956) (lf 125909316706469) (lf 125909316706469)) (lf 3457381))) (node (node (node (lf 1155085) (lf 6715371531134182948888) (lf 1155085) (lf 1155085)) (node (lf 96768365985928) (lf 8412697181293080428596) (lf 96768365985928) (lf 96768365985928)) (node (lf 6375989319) (lf 7969930263337716285448) (lf 6375989319) (lf 6375989319)) (lf 62129856716849)) (node (node (lf 117110136348821) (lf 9371999915328597213208) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 8486529196882861523002) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 6051225691885624573972) (lf 119311441649815) (lf 119311441649815)) (lf 140204310388959)) (node (node (lf 12550627475) (lf 7527091329569755938856) (lf 12550627475) (lf 12550627475)) (node (lf 12819325083) (lf 8855464095949909688410) (lf 12819325083) (lf 12819325083)) (node (lf 12913288357932669026390) (lf 7231979445490303877146) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3359035)) (node (node (lf 88253503491431971867082756) (lf 7896161321232462676012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 936853183950094398) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 7453340383171314171946) (lf 135805726941383) (lf 135805726941383)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 1144008871808794668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973254153) (lf 7231754255613330292744) (lf 5973254153) (lf 5973254153)) (node (lf 925797) (lf 7969930285327948841008) (lf 925797) (lf 925797))) (node (node (lf 9961593105863934033926) (lf 8633886957998994522136) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1351106279510458404) (lf 1053941276905127988) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698586323) (lf 6051207673089068548108) (lf 14698586323) (lf 14698586323)) (lf 679987)) (node (node (lf 118209782161559) (lf 8412535038512355262492) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517749035156) (lf 1035940072535146572) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973401625) (lf 7969849205141493235732) (lf 5973401625) (lf 5973401625)) (lf 3244301)) (node (node (lf 10805813389) (lf 7896161319033439420456) (lf 10805813389) (lf 10805813389)) (node (lf 17114325179) (lf 8855473108646722584676) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 8781505950983259668512) (lf 123710025179345) (lf 123710025179345)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 1035944469373550603) (lf 4630618117) (lf 4630618117)) (node (lf 126456052383911) (lf 8412553066105004310580) (lf 126456052383911) (lf 126456052383911)) (node (lf 128656552321218) (lf 6493974564656153624584) (lf 128656552321218) (lf 128656552321218)) (node (lf 131407411962059) (lf 8781587032269226901566) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403094675) (lf 8855355973274968883224) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 8412679167994082541622) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 7231844329804901122060) (lf 119311307530437) (lf 119311307530437)) (lf 8121147479)) (node (node (lf 2214797321) (lf 8486529180390187106332) (lf 2214797321) (lf 2214797321)) (node (lf 1107986125593821334) (lf 1026937271326900308) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123159866687700) (lf 7231862349700968775702) (lf 123159866687700) (lf 123159866687700)) (lf 3391773)) (node (node (lf 53328528777241) (lf 8486511172588747358248) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 666609718516678668) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 7305703376888051138596) (lf 15369789603) (lf 15369789603)) (lf 3211615))) (node (node (node (lf 581639) (lf 6715317487938654404632) (lf 581639) (lf 581639)) (node (lf 3288670217) (lf 8855392017465150701620) (lf 3288670217) (lf 3288670217)) (node (lf 112713566560397) (lf 7674701293364533772296) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332299202606) (lf 8781623065464292442182) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86321931657363) (lf 9371927857734559154200) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703057) (lf 1053942376416755766) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151174) (lf 8191210129628363997196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 991321)) (node (node (lf 972865490711134344) (lf 7527082322370501181480) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 335897) (lf 1035945570093285462) (lf 335897) (lf 335897)) (node (lf 122060489244826) (lf 6051252716781923729434) (lf 122060489244826) (lf 122060489244826)) (lf 3457325)) (node (node (lf 12013838499) (lf 7527082324569524437036) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 792721503199559712) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909249589412) (lf 7231979452087373643814) (lf 125909249589412) (lf 125909249589412)) (lf 3391851))) (node (node (node (lf 80999653353768227677749252) (lf 8412471985918548705304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 9371927873127721943092) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223437) (lf 5534689831825006821388) (lf 6510223437) (lf 6510223437)) (lf 16175186096)) (node (node (lf 7822230220957885309074) (lf 6715371533333206204444) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 1035930176930496570) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 7305604288900155785236) (lf 135804653068487) (lf 135804653068487)) (lf 140204243140798)) (node (node (lf 981886983818403986) (lf 8264961092519480180776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1532085) (lf 1053962167626055770) (lf 1532085) (lf 1532085)) (node (lf 15101321435) (lf 8191291202118238208026) (lf 15101321435) (lf 15101321435)) (lf 3506491)) (node (node (lf 95119098552483) (lf 954857687056285740) (lf 95119098552483) (lf 95119098552483)) (node (lf 15436792007) (lf 891820486613844036) (lf 15436792007) (lf 15436792007)) (node (lf 1108016365720846534) (lf 7305793452179133595690) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 1035920280117379083) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 7896026217641687826484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 663561) (lf 5534689829625983565832) (lf 663561) (lf 663561)) (node (lf 827433) (lf 7453367415764194721854) (lf 827433) (lf 827433))) (node (node (lf 5435957261) (lf 7822239225953552613400) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 8264979114614571089974) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 7453160222693544607756) (lf 14430134467) (lf 14430134467)) (lf 2023603)) (node (node (lf 14429905047) (lf 9371783744745506291740) (lf 14429905047) (lf 14429905047)) (node (lf 4228309015) (lf 8265105231896812109908) (lf 4228309015) (lf 4228309015)) (node (lf 53332287332377) (lf 7969885233938512265236) (lf 53332287332377) (lf 53332287332377)) (lf 3260687)) (node (node (lf 1319063) (lf 8855392010868080934952) (lf 1319063) (lf 1319063)) (node (lf 516129) (lf 1053967665184194660) (lf 516129) (lf 516129)) (node (lf 123709958062288) (lf 8781541979780278698016) (lf 123709958062288) (lf 123709958062288)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 123153356161031) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 9371783757939645825076) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 6493992579054663139336) (lf 1679437) (lf 1679437)) (node (lf 130857656139946) (lf 7674737355146901635140) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14161207443) (lf 8265096191712208519192) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 8412724203990356328502) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708356) (lf 6493992581253686394892) (lf 118761551708356) (lf 118761551708356)) (lf 8523800631)) (node (node (lf 119307280507029) (lf 1053928082765594652) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691421737) (lf 9371999948313946046548) (lf 3691421737) (lf 3691421737)) (node (lf 123159866671256) (lf 7453250300183650320406) (lf 123159866671256) (lf 123159866671256)) (lf 3522845)) (node (node (lf 10625756950164750401552) (lf 8855464068462118993960) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 738667312957390860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 7969849213937586257956) (lf 15772442819) (lf 15772442819)) (lf 3375457))) (node (node (node (lf 10201669764) (lf 8412417942723020161048) (lf 10201669764) (lf 10201669764)) (node (lf 92919941079177) (lf 8265105214304626065460) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713499443340) (lf 7453367386077380771848) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773485287) (lf 8781650096957661364312) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117110136283283) (lf 1008889887468552216) (lf 117110136283283) (lf 117110136283283)) (node (lf 16107577516) (lf 9371864826031473524794) (lf 16107577516) (lf 16107577516)) (node (lf 103367511432038389123694614) (lf 8191246158425383026700) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1007675)) (node (node (lf 50031738724379) (lf 8264952085320225423400) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 9372026971011221946454) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7010483408616565243930) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 15235080355) (lf 7527091331768779194412) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 855775196517744678) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449927751) (lf 7969876236634862157862) (lf 7449927751) (lf 7449927751)) (lf 3539307))) (node (node (node (lf 112711552835717) (lf 7527046284777389129752) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167038635) (lf 1008905280631341108) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353741) (lf 6124985642184786214924) (lf 132506252353741) (lf 132506252353741)) (lf 974965)) (node (node (lf 1237015) (lf 8486258964412544385052) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1080966173204283450) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 6272613642368306118676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139)) (node (node (lf 15944730714125) (lf 819747499211669544) (lf 15944730714125) (lf 15944730714125)) (node (lf 1482909) (lf 1144034160576233562) (lf 1482909) (lf 1482909)) (node (lf 140202699612375) (lf 6493992592248802672672) (lf 140202699612375) (lf 140202699612375)) (lf 3350935)) (node (node (lf 125906229436579) (lf 8634058105779951190060) (lf 125906229436579) (lf 125906229436579)) (node (lf 581701) (lf 936859781019861066) (lf 581701) (lf 581701)) (node (lf 1108016365720617126) (lf 7969885246033140170794) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375485)))) (node (node (node (node (lf 106663500726404) (lf 819754091852234763) (lf 106663500726404) (lf 106663500726404)) (node (lf 88859811120685952352403462) (lf 8486322028001467220020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 7674512142180183867400) (lf 58829174317131) (lf 58829174317131)) (node (lf 991273) (lf 8781532989073698357310) (lf 991273) (lf 991273))) (node (node (lf 3288604689) (lf 8855256894083166552088) (lf 3288604689) (lf 3288604689)) (node (lf 11879686309) (lf 7822338321638029361206) (lf 11879686309) (lf 11879686309)) (node (lf 8043744303020015894674) (lf 7010456379322219577356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 135255098540210)) (node (node (lf 18143619768329) (lf 8634031075386093895708) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 963886876543598676) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 8191327227616722354196) (lf 8120967257) (lf 8120967257)) (lf 3211543)) (node (node (lf 1564827) (lf 8486466136592473571368) (lf 1564827) (lf 1564827)) (node (lf 5033730115) (lf 1144039658134372452) (lf 5033730115) (lf 5033730115)) (node (lf 123709555343520) (lf 8781623044573571514400) (lf 123709555343520) (lf 123709555343520)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 125352379449355) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 8855355988668131672116) (lf 2751782921) (lf 2751782921)) (node (lf 44535388872717) (lf 7969741112153366380552) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8191291225207982391364) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 954846691940007960) (lf 1220629) (lf 1220629)) (node (lf 3288703017) (lf 8855464076158700388406) (lf 3288703017) (lf 3288703017)) (node (lf 118761551593620) (lf 7305676342096147333132) (lf 118761551593620) (lf 118761551593620)) (lf 17114783975)) (node (node (lf 88520954912905) (lf 1144000075715772444) (lf 88520954912905) (lf 88520954912905)) (node (lf 991287) (lf 8855419057754612645974) (lf 991287) (lf 991287)) (node (lf 12765696389844703002650) (lf 7969849206241004863510) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227943)) (node (node (lf 123705863938201) (lf 8855473075661373751336) (lf 123705863938201) (lf 123705863938201)) (node (lf 6778626117) (lf 891789699885613068) (lf 6778626117) (lf 6778626117)) (node (lf 6778806341) (lf 8781541981979301953572) (lf 6778806341) (lf 6778806341)) (lf 3514795))) (node (node (node (lf 106507) (lf 702645112806801432) (lf 106507) (lf 106507)) (node (lf 96768366002340) (lf 8855401024664405458996) (lf 96768366002340) (lf 96768366002340)) (node (lf 7449747535) (lf 7674737322161552801800) (lf 7449747535) (lf 7449747535)) (lf 139654084813030)) (node (node (lf 99516071190661) (lf 1026904285978066968) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421747) (lf 8634058113476532584506) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 7010438369321756573716) (lf 122610110881991) (lf 122610110881991)) (lf 14093884496544902529118)) (node (node (lf 10537361555) (lf 8855247895680004816936) (lf 10537361555) (lf 10537361555)) (node (lf 11585104751532957843482) (lf 8855446081551400173658) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701911) (lf 6493992588950267789338) (lf 69825498701911) (lf 69825498701911)) (lf 3522869)) (node (node (lf 1351717) (lf 9371783753541599313964) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 855780694075883568) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808136231) (lf 8191327237512327004198) (lf 61029808136231) (lf 61029808136231)) (lf 3408241))) (node (node (node (lf 112161729912964) (lf 6715425574329711493144) (lf 112161729912964) (lf 112161729912964)) (node (lf 128655344107691) (lf 8855464075059188760628) (lf 128655344107691) (lf 128655344107691)) (node (lf 131956429430988) (lf 7231790286609372577804) (lf 131956429430988) (lf 131956429430988)) (lf 974947)) (node (node (lf 84023517546404981246148614) (lf 7822230220953321111580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557187621) (lf 954875279242330188) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348821) (lf 7453205263087864905748) (lf 53332287348821) (lf 53332287348821)) (lf 3383707)) (node (node (lf 1279038238836817932) (lf 8633913988392851816488) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228341815) (lf 9371972933313251541088) (lf 4228341815) (lf 4228341815)) (node (lf 1144037465621479638) (lf 7305703374689027883040) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3547567)) (node (node (lf 125906229469349) (lf 1008900882584829996) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436399625) (lf 1071971068376105040) (lf 5436399625) (lf 5436399625)) (node (lf 843877) (lf 8781623050071129653290) (lf 843877) (lf 843877)) (lf 3473789))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 1053936878858616876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 663621) (lf 6051162634893771505672) (lf 663621) (lf 663621)) (node (lf 8121016361) (lf 8191210149419573297200) (lf 8121016361) (lf 8121016361))) (node (node (lf 647185) (lf 8264952076524132401176) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 1035926878395613236) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 8191020978444014092300) (lf 6107619411) (lf 6107619411)) (lf 1007667)) (node (node (lf 118207768879251) (lf 8633886960198017777692) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170901) (lf 8486529206778466173004) (lf 12148170901) (lf 12148170901)) (node (lf 66526963769431) (lf 7969759133148945661972) (lf 66526963769431) (lf 66526963769431)) (lf 3293449)) (node (node (lf 10537361557) (lf 8412634124301227360296) (lf 10537361557) (lf 10537361557)) (node (lf 11732696719070832541742) (lf 9372026976508780085344) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1585320401457315872) (lf 7674701306558673305632) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490125))) (node (node (node (lf 4630585349) (lf 100063611633671) (lf 4630585349) (lf 4630585349)) (node (lf 100066833784994) (lf 7822257255745224917044) (lf 100066833784994) (lf 100066833784994)) (node (lf 129207314784459) (lf 7969669054559328321544) (lf 129207314784459) (lf 129207314784459)) (node (lf 13355992209000575549482) (lf 7969903271426765963326) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1812111379) (lf 9371783742546483036184) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 8412670160794827784246) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623764) (lf 6125039685380314759180) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2023543)) (node (node (lf 2214797333) (lf 8412724189696705167388) (lf 2214797333) (lf 2214797333)) (node (lf 855784546461073558) (lf 9371954912317672259668) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441764505) (lf 7969714098252183502870) (lf 119311441764505) (lf 119311441764505)) (lf 3195163)) (node (node (lf 999903581619568790) (lf 8855419032465845207080) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14161584323) (lf 1144042956669255786) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 7969759141945038684196) (lf 15504023779) (lf 15504023779)) (lf 3473755))) (node (node (node (lf 73735) (lf 1144040757645852683) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 8412670159695316156468) (lf 2751766537) (lf 2751766537)) (node (lf 1495239061920055308) (lf 8191147077034557440008) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574767) (lf 7969930297422576746566) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 9371909843336049639448) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672337) (lf 1035927977907241014) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775720983) (lf 7231979437793722482700) (lf 52232775720983) (lf 52232775720983)) (lf 16577650871)) (node (node (lf 7969714099905612644488) (lf 774711502937882664) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557105689) (lf 8486529212276024311894) (lf 3557105689) (lf 3557105689)) (node (lf 122610245001371) (lf 7674755344256643710998) (lf 122610245001371) (lf 122610245001371)) (lf 3326251)) (node (node (lf 6644129827) (lf 9372026945722454507560) (lf 6644129827) (lf 6644129827)) (node (lf 125907840311491) (lf 936831193717538838) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369781444) (lf 7453250308979743342630) (lf 15369781444) (lf 15369781444)) (lf 3506533))) (node (node (node (lf 24740957921293) (lf 6862945483724127797272) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 8486484157588052852788) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 8191291192222633558024) (lf 7449731143) (lf 7449731143)) (lf 1657386792661942320)) (node (node (lf 117110136283269) (lf 1080947481506611224) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 8634103149472806371386) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 6125012668180596998164) (lf 135804250415255) (lf 135804250415255)) (lf 140204310388927)) (node (node (lf 14698111123) (lf 7822239234749645635624) (lf 14698111123) (lf 14698111123)) (node (lf 12550824107) (lf 1026940569861783642) (lf 12550824107) (lf 12550824107)) (node (lf 12913288357382577635406) (lf 7969849208440028119066) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3391803)) (node (node (lf 88255274378863047984037892) (lf 8265096202707324796972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14362927298) (lf 972881980969123902) (lf 14362927298) (lf 14362927298)) (node (lf 135805726941351) (lf 7674701312056231444522) (lf 135805726941351) (lf 135805726941351)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 6863008549512073887796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565257) (lf 7305541231908302716936) (lf 565257) (lf 565257)) (node (lf 7584129065) (lf 8781587024572645507120) (lf 7584129065) (lf 7584129065))) (node (node (lf 1140957193) (lf 810731503863889944) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458380) (lf 9371999930721760002100) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916739) (lf 6272568601973985820684) (lf 14295916739) (lf 14295916739)) (lf 111830139851395718072385586)) (node (node (lf 12282159251) (lf 819740902141902876) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 1053954471044661324) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 8191210134026410508308) (lf 66526426882073) (lf 66526426882073)) (lf 3162383)) (node (node (lf 10537312397) (lf 8265096200508301541416) (lf 10537312397) (lf 10537312397)) (node (lf 17114325175) (lf 1035953266674679908) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179297) (lf 7969876233336327274528) (lf 123710025179297) (lf 123710025179297)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 1035945568885194763) (lf 4630814725) (lf 4630814725)) (node (lf 126456052375714) (lf 8486340042399976734772) (lf 126456052375714) (lf 126456052375714)) (node (lf 128657491853515) (lf 7010483398720960593928) (lf 128657491853515) (lf 128657491853515)) (node (lf 131407411765419) (lf 8191327250706466537534) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013707411) (lf 918817894920978456) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 963870383869182006) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 7305631306099873546252) (lf 119311307530389) (lf 119311307530389)) (lf 8121147447)) (node (node (lf 5972959257) (lf 1026906485001322524) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974220062870) (lf 9371972926716181774420) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1008925627905638552) (lf 8191093041535610290198) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3440925)) (node (node (lf 53328528777233) (lf 8634085125178692206632) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 666609718919331852) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 7969786163542802956324) (lf 15772475619) (lf 15772475619)) (lf 3277151))) (node (node (node (lf 79790579942186610048679940) (lf 7822122132363240767512) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 401449) (lf 954862085102796852) (lf 401449) (lf 401449)) (node (lf 114912724033677) (lf 7969849198544423469064) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090855) (lf 8191327257303536304202) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516071190675) (lf 8412724187497681911832) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 1080963974181027894) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 7969876222341210996748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1040507)) (node (node (lf 972865490711117960) (lf 7822230227550390878248) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 991273) (lf 9371981935014948159574) (lf 991273) (lf 991273)) (node (lf 122060489179290) (lf 6125039693076896153626) (lf 122060489179290) (lf 122060489179290)) (lf 3522861)) (node (node (lf 15235063971) (lf 8412526040109193527340) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 855771897982861344) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369535652) (lf 7305766428382346068006) (lf 15369535652) (lf 15369535652)) (lf 3441003))) (node (node (node (lf 81000833945388945089052676) (lf 8486258962213521129496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 8412724202890844700724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965261) (lf 5682263784414951669772) (lf 7583965261) (lf 7583965261)) (lf 132507124760752)) (node (node (lf 7822230218758660702340) (lf 6862945485923151052828) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550856883) (lf 9371981919621785370682) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 7969687075554907602964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140203706269886)) (node (node (lf 1286173) (lf 8412535045109425029160) (lf 1286173) (lf 1286173)) (node (lf 1532077) (lf 9371999951612480929882) (lf 1532077) (lf 1532077)) (node (lf 140202833862871) (lf 8191327230915257237530) (lf 140202833862871) (lf 140202833862871)) (lf 3522875)) (node (node (lf 99517145063587) (lf 9371900847131911159852) (lf 99517145063587) (lf 99517145063587)) (node (lf 126458200121538) (lf 936857581996605510) (lf 126458200121538) (lf 126458200121538)) (node (lf 1108016365720846502) (lf 7969876238833885413418) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 92367030124555) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 8043600170231632674868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 729097) (lf 5682263782215928414216) (lf 729097) (lf 729097)) (node (lf 991345) (lf 7674728344649111994430) (lf 991345) (lf 991345))) (node (node (lf 2214731785) (lf 7896026202248525037592) (lf 2214731785) (lf 2214731785)) (node (lf 11611234469) (lf 8412553067204515938358) (lf 11611234469) (lf 11611234469)) (node (lf 14430134419) (lf 7674521151578461880332) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 963870386017198226) (lf 918820093944234012) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 7986470967) (lf 8412679184486756958292) (lf 7986470967) (lf 7986470967)) (node (lf 8120901717) (lf 7969903248337021779988) (lf 8120901717) (lf 8120901717)) (lf 3293455)) (node (node (lf 1564833) (lf 954855488033030184) (lf 1564833) (lf 1564833)) (node (lf 401441) (lf 9371999957110039068772) (lf 401441) (lf 401441)) (node (lf 123709958062240) (lf 7969903254934091546656) (lf 123709958062240) (lf 123709958062240)) (lf 3539285))) (node (node (node (lf 13221568645) (lf 123153356161035) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 8412634130898297126964) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 7231862342004387381256) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857655943338) (lf 7969885260326791331908) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12013756563) (lf 8412670144302153367576) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 1008906380142968886) (lf 1450033) (lf 1450033)) (node (lf 118761551708308) (lf 7010501415318493364236) (lf 118761551708308) (lf 118761551708308)) (lf 7986798679)) (node (node (lf 88520954929289) (lf 9371999917527620468764) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120623157) (lf 1080980466855444564) (lf 8120623157) (lf 8120623157)) (node (lf 1794139) (lf 7231979443291280621590) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 10805813401) (lf 1026913082071089192) (lf 10805813401) (lf 10805813401)) (node (lf 1613893) (lf 792710508083281932) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 8781505953182282924068) (lf 15772442787) (lf 15772442787)) (lf 3408225))) (node (node (node (lf 11275411588) (lf 8486204919017992585240) (lf 11275411588) (lf 11275411588)) (node (lf 97318121824393) (lf 8412679166894570913844) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362968211596) (lf 7674728314962298044424) (lf 114362968211596) (lf 114362968211596)) (lf 1144046262788374758)) (node (node (lf 86321931657349) (lf 9371954879332323426328) (lf 86321931657349) (lf 86321931657349)) (node (lf 16107577512) (lf 8412670162993851039802) (lf 16107577512) (lf 16107577512)) (node (lf 122610110882003) (lf 8191327223218675843084) (lf 122610110882003) (lf 122610110882003)) (lf 25502367860)) (node (node (lf 50031738707987) (lf 8412526037910170271784) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 1144031961552978006) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 7231844337501482516506) (lf 53332690034775) (lf 53332690034775)) (lf 3424565)) (node (node (lf 12013887651) (lf 8412535047308448284716) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 855777395541000234) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 7453376409769309945894) (lf 7449927719) (lf 7449927719)) (lf 3285391))) (node (node (node (lf 112711552966797) (lf 7822194189957278826520) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 9371954894725486215220) (lf 129205167022243) (lf 129205167022243)) (node (lf 131956429430988) (lf 6272559594774731063308) (lf 131956429430988) (lf 131956429430988)) (lf 958563)) (node (node (lf 47832447000599) (lf 756690507358601244) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 9372026955618059157562) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 7010483405318030360596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260675)) (node (node (lf 18143888187405) (lf 9371765736944066543656) (lf 18143888187405) (lf 18143888187405)) (node (lf 1417373) (lf 8486529217773582450784) (lf 1417373) (lf 1417373)) (node (lf 14967070935) (lf 7969732118148251156512) (lf 14967070935) (lf 14967070935)) (lf 3375425)) (node (node (lf 95119098552453) (lf 981879284820557868) (lf 95119098552453) (lf 95119098552453)) (node (lf 4765294601) (lf 972891876573773904) (lf 4765294601) (lf 4765294601)) (node (lf 9076870067985174806694) (lf 8781541985277836836906) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 1035926877187244043) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 8633895980591412068404) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829979623499) (lf 7969660047360073564168) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 7674737351848366751806) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 819738703118647320) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 8412634131997808754742) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 7231817308207136849932) (lf 1744981) (lf 1744981)) (lf 991349)) (node (node (lf 2214797335) (lf 954848890963263516) (lf 2214797335) (lf 2214797335)) (node (lf 100617327796375) (lf 9371909876321398472788) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 8781623037976501747732) (lf 6510288921) (lf 6510288921)) (lf 3227927)) (node (node (lf 1826971) (lf 8855401018067335692328) (lf 1826971) (lf 1826971)) (node (lf 5570601027) (lf 1053968764695822438) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 7969741127546529169444) (lf 1859683) (lf 1859683)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 1053968763756265483) (lf 11074183301) (lf 11074183301)) (node (lf 335911) (lf 918833288083767348) (lf 335911) (lf 335911)) (node (lf 1495239061920104516) (lf 6494019600652427411464) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929895) (lf 8781587035567761784900) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801122323) (lf 8043744270026546003992) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941055115281) (lf 1026920778652483638) (lf 26941055115281) (lf 26941055115281)) (node (lf 1761367) (lf 7969759128750899150860) (lf 1761367) (lf 1761367)) (lf 17114783959)) (node (node (lf 119307817394325) (lf 6715389554328785485864) (lf 119307817394325) (lf 119307817394325)) (node (lf 8120623129) (lf 981902374564741206) (lf 8120623129) (lf 8120623129)) (node (lf 12765696389844702937114) (lf 8191210135125922136086) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260711)) (node (node (lf 123156108116120) (lf 1035920281325846568) (lf 123156108116120) (lf 123156108116120)) (node (lf 6778691653) (lf 891789700288266252) (lf 6778691653) (lf 6778691653)) (node (lf 6778806309) (lf 7969930278730879074340) (lf 6778806309) (lf 6778806309)) (lf 3539297))) (node (node (node (lf 221195) (lf 9371648634557661675544) (lf 221195) (lf 221195)) (node (lf 792726454291169416) (lf 963869284357554228) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302214727) (lf 7969885227341442498568) (lf 5302214727) (lf 5302214727)) (lf 139654017663206)) (node (node (lf 117108257235077) (lf 8855473066865280729112) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959857203) (lf 981886981401952314) (lf 3959857203) (lf 3959857203)) (node (lf 135804653084887) (lf 7305586274501646270484) (lf 135804653084887) (lf 135804653084887)) (lf 14093884496544902529086)) (node (node (lf 14698127515) (lf 810740299956912168) (lf 14698127515) (lf 14698127515)) (node (lf 11585104749883086422042) (lf 1008926171352268890) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701903) (lf 8191093043734633545754) (lf 69825498701903) (lf 69825498701903)) (lf 3211577)) (node (node (lf 55528357437477) (lf 8412634126500250615852) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 936845487771353136) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 7305703380186586021930) (lf 131407143526599) (lf 131407143526599)) (lf 3457393))) (node (node (node (lf 112161730035853) (lf 6862999526919656341528) (lf 112161730035853) (lf 112161730035853)) (node (lf 1053944578930204834) (lf 1026919679140855860) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16107962577) (lf 7305577262904345001996) (lf 16107962577) (lf 16107962577)) (lf 974931)) (node (node (lf 10256777044238889312262) (lf 8043591149838238384156) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3557187605) (lf 963882478497087564) (lf 3557187605) (lf 3557187605)) (node (lf 5973401685) (lf 7969714097152671875092) (lf 5973401685) (lf 5973401685)) (lf 3178761)) (node (node (lf 1279039888305586188) (lf 8855274917277769089064) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8523341883) (lf 1035951067651424352) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 7969786161343779700768) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 125905424130181) (lf 8486529189186280128556) (lf 125905424130181) (lf 125905424130181)) (node (lf 729159) (lf 1071975466422616152) (lf 729159) (lf 729159)) (node (lf 8121098343) (lf 7231979457584931782704) (lf 8121098343) (lf 8121098343)) (lf 3506557))))) (node (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 8412526040113757855906) (lf 9371999926323713490988) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436383241) (lf 6272523563778688778248) (lf 5436383241) (lf 5436383241)) (node (lf 843817) (lf 7969876242132420296752) (lf 843817) (lf 843817))) (node (node (lf 385035) (lf 8412526029114077249560) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 9371981916323250487348) (lf 24741897609229) (lf 24741897609229)) (node (lf 102157552558725185994768402) (lf 8781316788803793485836) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 811091)) (node (node (lf 12282175639) (lf 810733702887145500) (lf 12282175639) (lf 12282175639)) (node (lf 99517816152213) (lf 8855464088253328293964) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 7231979442191768993812) (lf 53332287348761) (lf 53332287348761)) (lf 3178765)) (node (node (lf 10537361549) (lf 8486421100596199784488) (lf 10537361549) (lf 10537361549)) (node (lf 12819325111) (lf 1144037459111116896) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457250336) (lf 7969849211738563002400) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539277))) (node (node (node (lf 1409392645) (lf 100063611633675) (lf 1409392645) (lf 1409392645)) (node (lf 126455112851618) (lf 8043618184630142189620) (lf 126455112851618) (lf 126455112851618)) (node (lf 129207314768067) (lf 5903651732698609958920) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355992209000575352874) (lf 7969930293024530235454) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1812127763) (lf 7822338305145354944536) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 8486457137089800208438) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 6272613637970259607564) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8523817079)) (node (node (lf 1677893641) (lf 8486511165991677591580) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220161190) (lf 8486529211176512684116) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509721) (lf 6272631657866327261206) (lf 123709622509721) (lf 123709622509721)) (lf 3244315)) (node (node (lf 1318945) (lf 981877085797302312) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1144046255204139120) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 7010555471708161441828) (lf 15772459235) (lf 15772459235)) (lf 3490139))) (node (node (node (lf 188423) (lf 6198808653873847435288) (lf 188423) (lf 188423)) (node (lf 335909) (lf 8486457135990288580660) (lf 335909) (lf 335909)) (node (lf 114912724082885) (lf 7231979435594699227144) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324327) (lf 8191291226307494019142) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801122309) (lf 8265123213309972791320) (lf 46732801122309) (lf 46732801122309)) (node (lf 7583703081) (lf 9371981917422762115126) (lf 7583703081) (lf 7583703081)) (node (lf 48934106488855) (lf 7674701295563557027852) (lf 48934106488855) (lf 48934106488855)) (lf 1144050110474928310)) (node (node (lf 972865490711134356) (lf 6715425583125804515368) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120606761) (lf 1026938370838528086) (lf 8120606761) (lf 8120606761)) (node (lf 120410684874907) (lf 8191327228716233981974) (lf 120410684874907) (lf 120410684874907)) (lf 3375405)) (node (node (lf 11208532131) (lf 1144006672785539112) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 891797396467007514) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369781412) (lf 7305703377987562766374) (lf 15369781412) (lf 15369781412)) (lf 3539301))) (node (node (node (lf 42334217707533) (lf 7895963151853741735960) (lf 42334217707533) (lf 42334217707533)) (node (lf 32438747504683) (lf 8634058110177997701172) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 8191327221019652587528) (lf 7449862223) (lf 7449862223)) (lf 132507191877809)) (node (node (lf 6641530511650192507012) (lf 1143997876692516888) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550840499) (lf 1026922977675739194) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 7010456383720266088468) (lf 122609976631495) (lf 122609976631495)) (lf 140204243271902)) (node (node (lf 14698373275) (lf 7896026211044618059816) (lf 14698373275) (lf 14698373275)) (node (lf 12550758555) (lf 9371972930014716657754) (lf 12550758555) (lf 12550758555)) (node (lf 123710025195735) (lf 8191210137324945391642) (lf 123710025195735) (lf 123710025195735)) (lf 3440955)) (node (node (lf 88255274414891845003001860) (lf 8412670155297269645356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15436669122) (lf 999903578733396030) (lf 15436669122) (lf 15436669122)) (node (lf 131407143297191) (lf 7969849217236121141290) (lf 131407143297191) (lf 131407143297191)) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 1035913683047514123) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 7527091336166825705524) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 729169) (lf 7453115184498247565320) (lf 729169) (lf 729169)) (node (lf 991333) (lf 8191327243009885143088) (lf 991333) (lf 991333))) (node (node (lf 2214731789) (lf 9371756720948718764056) (lf 2214731789) (lf 2214731789)) (node (lf 1351104630041640972) (lf 1080962874669400116) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916691) (lf 6493929530858903093260) (lf 14295916691) (lf 14295916691)) (lf 2023651)) (node (node (lf 14429642899) (lf 8264979100320919928860) (lf 14429642899) (lf 14429642899)) (node (lf 4228309043) (lf 1080976068808933452) (lf 4228309043) (lf 4228309043)) (node (lf 6510288981) (lf 8781505944386189901844) (lf 6510288981) (lf 6510288981)) (lf 3211535)) (node (node (lf 720662262378037388) (lf 8412670153098246389800) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 139650796044470) (lf 9371981942711529554020) (lf 139650796044470) (lf 139650796044470)) (node (lf 123710025113761) (lf 8781532972581023940640) (lf 123710025113761) (lf 123710025113761)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 1035947767908483083) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 8633913994989921583156) (lf 1384489) (lf 1384489)) (node (lf 1053962173263995074) (lf 7969714090555602108424) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 129207851638955) (lf 8781623061066245931070) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161191059) (lf 7896161310237346398232) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 9371909859828724056118) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 7453205258689818394636) (lf 117112149942421) (lf 117112149942421)) (lf 8523800679)) (node (node (lf 5972893705) (lf 9371972895929856196636) (lf 5972893705) (lf 5972893705)) (node (lf 9076653868811560468630) (lf 1035944470581657684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374647448) (lf 7453232285785140805654) (lf 119311374647448) (lf 119311374647448)) (lf 3473693)) (node (node (lf 6509830173) (lf 1008898683561574440) (lf 6509830173) (lf 6509830173)) (node (lf 14161633475) (lf 720652914045222924) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 7231979450987862016036) (lf 15504007363) (lf 15504007363)) (lf 3318163))) (node (node (node (lf 92919001325701) (lf 7895909108658213191704) (lf 92919001325701) (lf 92919001325701)) (node (lf 335881) (lf 9371900851529957670964) (lf 335881) (lf 335881)) (node (lf 114362968260804) (lf 8781505937789120135176) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735787) (lf 8781623067663315697738) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235091) (lf 8486511163792654336024) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833321) (lf 1144014369366933558) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511405016791359471638) (lf 8781532961585907662860) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1007723)) (node (node (lf 1269787) (lf 7896017203845363302440) (lf 1269787) (lf 1269787)) (node (lf 991257) (lf 1053959968602800214) (lf 991257) (lf 991257)) (node (lf 120410617757850) (lf 6272613645666841002010) (lf 120410617757850) (lf 120410617757850)) (lf 3178801)) (node (node (lf 11476983971) (lf 8633886968994110799916) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 936836691275677728) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 7453340380972290916390) (lf 1892455) (lf 1892455)) (lf 3457387))) (node (node (node (lf 81000834017446539126980612) (lf 8855193843688383250456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 8486511179185817124916) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 5903624713299868942348) (lf 62128917192781) (lf 62128917192781)) (lf 132507124760752)) (node (node (lf 7822230220957683957892) (lf 8264898035527627112476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 1053944575440011322) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 6051252713483388846100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1148553160883421374)) (node (node (lf 18143888236565) (lf 8486322021404397453352) (lf 18143888236565) (lf 18143888236565)) (node (lf 1532061) (lf 1080983765390327898) (lf 1532061) (lf 1532061)) (node (lf 15101321431) (lf 8781623041275036631066) (lf 15101321431) (lf 15101321431)) (lf 3211583)) (node (node (lf 125905424130211) (lf 8486466138791496826924) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436399685) (lf 972886379418288198) (lf 5436399685) (lf 5436399685)) (node (lf 1071983720075411622) (lf 7453376411968333201450) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 1035922479140667403) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 8264961099116549947444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 5903624711100845686792) (lf 1663051) (lf 1663051)) (node (lf 8121098281) (lf 7969876249829001691198) (lf 8121098281) (lf 8121098281))) (node (node (lf 3288473609) (lf 8412535036313332006936) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 8486340043499488362550) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 6051225687487578062860) (lf 14698569923) (lf 14698569923)) (lf 1859763)) (node (node (lf 1253401) (lf 8043735265026314502172) (lf 1253401) (lf 1253401)) (node (lf 3691307031) (lf 8486466160781729382484) (lf 3691307031) (lf 3691307031)) (node (lf 5973385241) (lf 7969930269934786052116) (lf 5973385241) (lf 5973385241)) (lf 3227925)) (node (node (lf 1826977) (lf 8265105207707556298792) (lf 1826977) (lf 1826977)) (node (lf 175926021586976) (lf 1080989262948466788) (lf 175926021586976) (lf 175926021586976)) (node (lf 123709957996704) (lf 7969930276531855818784) (lf 123709957996704) (lf 123709957996704)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 1035953265466703883) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 8486421107193269551156) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 7969732104954111623176) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207784521898) (lf 8781541999571487998020) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14161240211) (lf 8486457120597125791768) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 8486529194683838267446) (lf 62125695688749) (lf 62125695688749)) (node (lf 972894631594852500) (lf 7969732107153134878732) (lf 972894631594852500) (lf 972894631594852500)) (lf 7986798647)) (node (node (lf 119307817394327) (lf 1080949680529866780) (lf 119307817394327) (lf 119307817394327)) (node (lf 450601) (lf 1144030862041350228) (lf 450601) (lf 450601)) (node (lf 52232909840411) (lf 7305766419586253045782) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 15100813469) (lf 9371972902526925963304) (lf 15100813469) (lf 15100813469)) (node (lf 5704818755) (lf 792710508485935116) (lf 5704818755) (lf 5704818755)) (node (lf 8634112179769926238370) (lf 7969885242734605287460) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440993))) (node (node (node (lf 92369178402948) (lf 8633778871607937433624) (lf 92369178402948) (lf 92369178402948)) (node (lf 97318121808009) (lf 8486466143189543338036) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465223) (lf 7969876220142187741192) (lf 5436465223) (lf 5436465223)) (lf 131957436268774)) (node (node (lf 99516339658901) (lf 8486529178191163850776) (lf 99516339658901) (lf 99516339658901)) (node (lf 131953275011240) (lf 954865383637680186) (lf 131953275011240) (lf 131953275011240)) (node (lf 119311441748167) (lf 8781623033578455236620) (lf 119311441748167) (lf 119311441748167)) (lf 2089087)) (node (node (lf 10404224881745549475850) (lf 8486313014205142695976) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11585104751532957909034) (lf 8412724223781565628506) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034767) (lf 7305631313796454940698) (lf 53332690034767) (lf 53332690034767)) (lf 3473717)) (node (node (lf 15235113123) (lf 819749698234925100) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 999892583617118250) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 7969885243834116915238) (lf 6912794663) (lf 6912794663)) (lf 3309935))) (node (node (node (lf 94568470126724) (lf 7895981166252251250712) (lf 94568470126724) (lf 94568470126724)) (node (lf 102266125508770) (lf 8486529193584326639668) (lf 102266125508770) (lf 102266125508770)) (node (lf 15034097868) (lf 6493920523659648335884) (lf 15034097868) (lf 15034097868)) (lf 958547)) (node (node (lf 10256632912558071889926) (lf 774704905868115996) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 6863008549520194945170) (lf 1144016568390189114) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 7231844334202947633172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3318163)) (node (node (lf 1279039888305635348) (lf 8264979106917989695528) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 102266662387868) (lf 8634103170363527299168) (lf 102266662387868) (lf 102266662387868)) (node (lf 17114587355) (lf 7969759139746015428640) (lf 17114587355) (lf 17114587355)) (lf 3408193)) (node (node (lf 125905692598437) (lf 8486511174787770613804) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973352519) (lf 972891876976427088) (lf 5973352519) (lf 5973352519)) (node (lf 7584145509) (lf 7674755355251759988778) (lf 7584145509) (lf 7584145509)) (lf 3416479)))) (node (node (node (node (lf 872488965) (lf 98964099989511) (lf 872488965) (lf 872488965)) (node (lf 127004935774371) (lf 8855256909476329340980) (lf 127004935774371) (lf 127004935774371)) (node (lf 99740291179273090748661770) (lf 5903633718300100444168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 7969885257028256448574) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5436219409) (lf 9371765728147973521432) (lf 5436219409) (lf 5436219409)) (node (lf 11611185293) (lf 918834387595395126) (lf 11611185293) (lf 11611185293)) (node (lf 48933972369477) (lf 7305604284502109274124) (lf 48933972369477) (lf 48933972369477)) (lf 958565)) (node (node (lf 1677910025) (lf 8043744272225569259548) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 981901275053113428) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 6493947550754970746902) (lf 66526963769369) (lf 66526963769369)) (lf 3277079)) (node (node (lf 1564823) (lf 963862687287787560) (lf 1564823) (lf 1564823)) (node (lf 5033746499) (lf 1080990362460094566) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 8191102056431446442020) (lf 6913040483) (lf 6913040483)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 1080990361923141643) (lf 13221666949) (lf 13221666949)) (node (lf 2751782921) (lf 7896161325630509187124) (lf 2751782921) (lf 2751782921)) (node (lf 12248998395249496195084) (lf 7231889363602151653384) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826572574827) (lf 8191327254005001420868) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29139004497941) (lf 8265105198911463276568) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 9371972910223507357750) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721043) (lf 7010555458514021908492) (lf 52232775721043) (lf 52232775721043)) (lf 17114783927)) (node (node (lf 119307280490633) (lf 7527046293573482151976) (lf 119307280490633) (lf 119307280490633)) (node (lf 434217) (lf 8412724221582542372950) (lf 434217) (lf 434217)) (node (lf 12765696388194831515674) (lf 7453367393773962166294) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309863)) (node (node (lf 2617548835) (lf 9371981909726180720680) (lf 2617548835) (lf 2617548835)) (node (lf 5704818693) (lf 936825696159399948) (lf 5704818693) (lf 5704818693)) (node (lf 6778560549) (lf 8191291207615796346916) (lf 6778560549) (lf 6778560549)) (lf 3375461))) (node (node (node (lf 352267) (lf 6346436649659320827928) (lf 352267) (lf 352267)) (node (lf 92919873962120) (lf 9371909858729212428340) (lf 92919873962120) (lf 92919873962120)) (node (lf 6375989323) (lf 8191246156226359771144) (lf 6375989323) (lf 6375989323)) (lf 1974385)) (node (node (lf 117110136316053) (lf 1035911485232824344) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 9371927876426256826426) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881943) (lf 7674521155976508391444) (lf 122610110881943) (lf 122610110881943)) (lf 14093884496544902398014)) (node (node (lf 120407060603027) (lf 9371756729744811786280) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325107) (lf 8486529214475047567450) (lf 12819325107) (lf 12819325107)) (node (lf 69825364451415) (lf 6494001596149522546714) (lf 69825364451415) (lf 69825364451415)) (lf 3277113)) (node (node (lf 55528894308389) (lf 8486421102795223040044) (lf 55528894308389) (lf 55528894308389)) (node (lf 6912860231) (lf 972874284790382640) (lf 6912860231) (lf 6912860231)) (node (lf 131407143526567) (lf 7969786166841337839658) (lf 131407143526567) (lf 131407143526567)) (lf 3482023))) (node (node (node (lf 918828892453707908) (lf 7527082313574408159256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128655344099490) (lf 9371972909123995729972) (lf 128655344099490) (lf 128655344099490)) (node (lf 1728595) (lf 7453151215494289850380) (lf 1728595) (lf 1728595)) (lf 974899)) (node (node (lf 10256777044238822162438) (lf 8264952078723155656732) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3557072917) (lf 981896877006602316) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 8191093040436098662420) (lf 66526426882133) (lf 66526426882133)) (lf 3211529)) (node (node (lf 88521223397517) (lf 837761897721184296) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341879) (lf 1053965466160939104) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018337) (lf 8191147090228696973344) (lf 53332690018337) (lf 53332690018337)) (lf 3375437)) (node (node (lf 125906229502117) (lf 1026915281094344748) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973270537) (lf 5460866824533992112136) (lf 5973270537) (lf 5973270537)) (node (lf 925799) (lf 7305766433879904206896) (lf 925799) (lf 925799)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p45664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189e36786268c531b3c31446258d9e1892311c6cf0c45150636885408a7b1b4429e45398da214e22e0c69f0b81084e024821280df016c037426d80be09b20acc05d02b101ae02d806a883f018420f42178092085a10dc0490435085602482148433012410c40ff808e03fa07cc04701f103ee02380fa81fb011c07e406d80b601b23ebc46f08790c06351830089531a8425444a78d42129a252c6a109491b6e36686da86af1b4c1ab453f8da214fa29dc6d10a750d76369835c86b71b4c1ad43598da60d62251c6a109451b7636686dc8dc31b3437047d58fda1f923cdc7ed0f351f063f687c08f771fdc3f947818fee1e023a4c7f70e911cae3fb872a890f1fac24347178fd61c5a3bdc7ef1e211bc63f786f08ef31dec3bc476d8ef61db23adc77b0eb51d363bd874c8e671dec39947b98f761ee23d3c7bb0f4d1e763dd879c8f271eec3c947858f761e12398c7bb0e611f3e3ef87ce8f071f7c3c147c38fbe1f0a37ac8030de91f2640187c88ee71dcc3ec47b18ee61ec23d7c7af0fad1d863d787608f5b1f543d6475f8faa1d7a379c7f10de51cde3f887368dab1ffc36a47f58ffa1b523f9c7f50da91fa63f986d48fcf1fec36a47e18ff21b52346c7e90d191e263f3868c8deb1f8434644878f12121a006c6f500191bce379800c8de31bc40064ef580923bd27aec0a701ef011c07b4f3b8da23cea36fc6cd0dbd0c1e01e83069eb70ea41f24f59806a3a2a7abc02f00a53d562d9801a8e971f7c3a54cfb853e01da657ccaf02e205bc63f4caf995e05cc67d4f538b2211f27a8c4910a9d3d3e32786ec8ee31ebc3b84d2f86220c4c6974ea980663aa27a6c01707b13a260198e889e970b7473b4f49820602e27a3c1c704111c4e01a805281171c4c0454f1d8a4e014a38ec4851cf91c4678e806e8e1b011404580450e1a1c443f787eb0dfa1c7402680f7045e0c341124f079e0e022a77ac2a91de91df63f8877c9e13022c78480f89e8b01747a2470586321c127a2c0a706321d427a1c6d907093d06022811b01f13c46386808a9def3bdc10a47e38fee1f8c3464efd86fa258239fc045046a008c026464b8db2192c32f82d48e0b011438287af0e7e084c00580051df91c1602287050e423c42783cf0704313bfe006808b1dfe1bca79fc19f064d3c7678e808a9e030724102470f8e1e022a0abc35501163c040ab4f3d8e021c2a79dc4850aaa14ea79cc55516f53cde5af841d16093cd60cd832e923720143b2c7f70ec922e614e8f2490af215c05f80c31235215e45c80c510ad3cce40287a18fee1e8238ac71501153cc63ce87bb10151e363fb878c8eeb088419347638eea1d8a797c4730cdd3cb60cf832a8dbf1ac42ad86de9e570b8c1c183588e771fac39d47018fd61c023a8c04701163c2407f474390061d8a166c7430ea20b32384c7f10e111d3e3a782cc9cef1a3436a8e770fc13ca640086de9e4f1a7476d88018daa39dc40046fb8df620047624f25807201da78bc05f0092070c78b826d0e723c8e3f887429e0f3c1c39d4f2180923c5a78fc171011601b478ec70d0fde1c1a78dc02f00ed3c66388808a9e2f070c10a4e9d80623a7278ac0a71e093c4e01980549e23013400180f68ea31fc43a84f0f80620142786cf0901153c16782808a9e171fac38e4f098e3a3c1e3f587109e0b1c4c74d80f68313062477847198fde1c62781c0470046025408d8ef3809a022c77986fc8e4b1fc43924f018e4a3bfe3f8870e8e3f1c7c3ea873c9dfb03dc0268efb8e321fbc37e46f78dee1cfa77cc8050f971fdc3e54ef78e7e022c37b8714841f0d3c4a24207840e00441074ef58386084a3a7c08b0e9e3bce3f7870c9de300dc03b4eef838e08923eec1c7044d1be637c87dc9ddb004c775c01904093ba601a80549dcf11a42274ee58ca21ba2771c1d103a61a6a770c4710b053b7e085832a9dbb054c0bb4edb8d4e3b1276cc6b51daf0f842654ecb8daa161c76587f49dab3a5c00d47758df61dd2769c5850d4212043db878f09493b4635986de9d9f160c766c78d1d971fdc3da4ec989121494763c0d909693b1636686de9d87140c760c3e11c951f963f2868c9d7f1cb43c7c7ed0f1d3af63d387bb0ed53aee3c5879f90061e7a75cc4cb0f161e5e40187968eab1fb43aa4eb7802a005c2db4eb58792113a759c425089d3ac635084fd0902128a757c00f002e0f4a756c1c904f13aae0e4829504ed3aa612b8050860f0c1c05680e69d4f0ea42144ea5875210c2751c0a901cd3a867508c6307f23172750c40f07fa316a74fc3e70d820f9274ec13b00a53a6e3ea871e9d331b543e087ed0ff13a5e0e581cd0d3513be36083e709dd3a565048e9386da2bca748c0af09353a3e347869509e13a3600b83a5074e03bc183869a9d1705040294e8984ae015227ac4f50d2213ba743c1fb0b993a1627884ef0d823a0a740c3a31d013a0e1d083e69d03111c2144e7f840607cc00d4e7d8da2107473dc5391cf31b543cf8e7790061fca73ac1cf04ed39ce368841d0c4d39c61458e6f8daa1d2c3ef87fa9cdb1a643488221065539ae34c8691033239a60cd83289ccf1b4420e853e9ccb200c4004e63891a123c00d4e618da60b8c1bd83569cbf073c1164e5d8da2155424285389cb70cec1a6896b0a0a259a72cc33b069a25c272bc2c30515395623684711605) (q (ReplayFast.packedGroup 6 0x156429d50799aca361c0b88cc8a0ef120c7f450759fce128a839c6d10f75339e2b685949937339c0ba8c9aa0e305bc0b88c78a0df05cc658506d8d7a1baa835c1cf044d3bee77d80f6a0d3071c12882269307263c1dd8982a0cf19ec34384caa0cb042c24484b31d0613ca831c6cd0c8e1eec40290569eff09ac7bf506183aa075c34d505f8f421ed42c2505d80f60dd403c4f09814e3c2282dcd8102e2358a82cc2af1e31415e35786dca0ab0f2c0788428a0a70a4c828c1c904ed413e00b903f1cc603a2275c49309d60eb434d504d8b421702825cc83024231aa824cf330a75411e2f3822c9e7b3cf403550458f721fd2821c0a3014e31b2784c0471e114106020801aa07f16bc81ec6c30d3540ee1138fb380220152786cf0d01f905ee7d9817aa0731e9c40587a50f9e18fc31190378cf61b6a81ac26b0c7e37a2819c4790b2d40c673286daa05f052c0188054a05b120427d84a4a0471204811502b8ab640a636f90278b0a40963dc880aa04713ec36f84a50f1e201a078c4910a9503ae078800f01d5408631f86dc8e571cac3da501f8d2a171280ec48b09650f6e1d483e687a30f4400983da8e931d243ed501b8076112c80cc3a307a5405e34785c690871a5c2e5405b80b6210a80ac5590b0920de24584b480b7016c3078836a02710947cf45418abe1502808c48b0971403e1be835aa01b1a7436687baa017122c804c3c90971401e3c087b4a00b1fa43e48626a00707ec185500182163ffe36284f69ffb0b941b14ffb8d8a0ca27fcc489096d3fde737828e9feb1f9c3e7862890471a542e385c500820e941e9481d83de006a409c4890969016e02d861b10260d0c19d881d104607ec7f9c2e506153fc63e487469fdf10942a748458792172a407c4730b350d8e362810b0651016e05d8363108a1a7436687f50e620d8c422869d0d9a017402d87e902f61d0c4074fed8aa6152a7f5c4f90b253fa62528fe78f261fd27f2c63f0c4d3f1e3c787669f87169c318480f901e3f0c02e805f06ba0b747e34fe3884a15227f0c7310fe93f7e2d485c49fbb1ed42c14fdb876a12ca7dfc6c5021614942784fb782c2152a41fc5ab003520c6399817a905f1e8c3c784a4905b038425c482b8b5616a400d481788d2160a397c48b0a910d8e41587a50f521d2c3b68363102e20fa1b1c72f10623f6c417856910561ea43b6805d00be20b47db854b0dda0de41ad8362902f016c02f881700ba017c1b683711f7d3f6e41586d110861a7473c4fb790561e943e78fb6905b20ac3d287cf0d223edc373482b80ba0184415847f105a14fc4174fc9836e165a416cfc90e5e20c4416882b0d221b9c32786eb092e3f3c2a6842b1fb311cc7ebc1950b2d3f560ae854a9f731af47e6482b8e5e20c44168fb90dd6066c2a5882b105d205e40b8fd385860a32416c05d00c2154c2b4856d105e20b424285409fa303140bd47878f0e1d341474fcf8d223f360cd86ea9f9320fc30a884290531f3c3f3436386c620a26e7c46d088120ae397883100ba01847da853d0a7e20ac2a9847f090a20b435e852309da3a0c259483d8e861ca2397c72f107a0174030805f1b9e19d433c86a30c5220743e9836b0eda0d744144dcf8e5e20f4367805d00c2017c36a87e90e661db43e486290d120d746e788288e5f3f24414805b00be373c1b6836b0e5e205c40e874b051e076c0f088371f97169c2e34fc980ba017c7e486790d460d7440e876b06e61cc47dd880e9f931b4c02e805f0fd21b543a1873306ba3eec16e880f1f8f0dcc40e4fc58fd20b743a1835c9f870dbc4144fc18f061e927dfc829103a0b741ae4fbd88de11027ddc05d00b634e27dcc8430d7e0cec4114dcf80ba016c1b7880f1a7306bc0bc4d2f9a7234bc18b8dce9f6f018402f863b0c9e189c41e4fb5890614fa7d9c7830e5d3ec600782049f5f00ec03c438586aa0e127d6c42d08620e8c22a4fab8b5a18c27d4c02f00f13e9e33386569a7334bc69c4fa5892215227d1c6bd0dd13e8618980f681af3a5c01e80d705ee1a6c74b801b0b5208327cfc4910ace1522166c28303820b327cec4c501fd3e6e00f817100d93d562da8f548bc717742f1869a9f330eb41d5869a82af017c15581569f2f0dcc0744f959e0e0f4a7c9c48909653e4624185389f1f3dc41ac4f8d8d7a15b43754f8b8b4e17127c4c64f0c693e1e2cf85c09f0b0ab478c4f8384be0b4239ac04107a506ce0d9806d0e121cd27c0cf0707ad3dfe7b883569efb0e841f24f7b8b4e18da38bc7170e153de618b8f5d0e3e08627b1c0371ec53dde18b8f5c9eeb0b741ab4f73887601b27b8c7430fd13dbe1d084db07c93db61d083d29ed700641ea4f699d2e08227b3c76d0d193d961d083ec9ec7063403b4f619d2e08327afc6bd0dcd3d163bc86d4859b0a8c166826c9e57062c03b4f299d32170277acef50e3e3d72793c79d0f113c7e1d083d49e2f113403d4f1187420f5a783c3a7074a1a6a77bc04d1df63d72768c6bd0ada1b9a746c8010db533ee3fa88038f72160a3ffc7850fe91ff60198052865b00e40c58cfa864b0c94349832c8c97119c325471180b61c423fdc0491ded1fe60248f068fef1b3479447f3811e3c7a3f8c03f1d191fbe018805289df13bc27847ed855e3d123f5c6cd1e4d1f961548f168fbf1b4c79547d98d9a3b42026c0450099) (ReplayFast.packedGroup 6 0xd0c57351cd86862caa8e5c5a30d6a1bd23e6c7d50f9a18a28e4c37d15cd40a62ad84fb06fa06bc81451c7877a3ac28e2c3b508d21152894c4fb018a06bc894902ca3870cc455e51c186622b2a8dfc343174946f653e91bb867628628dcc3cd236f08042e551b586862bda8d9c343172d46c61a18b9aa35f24dc0628b34a35b1a743508a4ca3570d344ad51a98c82415a8d3c34316fd46963018b74a3470f5c22a4f0d808e3c327fac6cf1fe946860d79044a33f0d0c598519d8e861eca8cdc3bd2099466634f9184a32f06bc0bb5195868622ea395c1af0b121cac0bb5193839e09fa8c8c0c5035e33f28c7c0ab01dd4636545918b867628728c4c3250d8d287e50f833b151d46163679184a30f223443dc33b10f546162d08ff49f8b1b4c7e248318d42031441851838a2213ec52e51818676288a887c34d12b1401636790049b4f1b343678a8c84db0a8c13641b3811e06ca65acda71969416602490588e171494385438585560e12871c401221d3c862008f209ee70d3c871409381263dca2a0c4850a8145fe0a0805880db009c036517d86fe1f628bdc02f00a945e6216842b091645de1d184b8a2eb0f5425951738d0e14fa8b8c46f0b0545be35186d30fcd0a3e0f0828e851b39bc146516d85da0c9a8b5c6b10db545a6054800f002e204c1eb5167838e08a28b2c6970be117ce08d85f2a2c71a64195516184a23bba8afc1bf0466084a8aec57301e1456e01e80eea2b30d3c1a1887ca2af0f048264cc999923592837c84d0a2a216a650cca120de356260eccd9184a046460e51558d6a1aac3588ba09827336409181298252304a8a9c55f0e394546305914f8bfe18545c651118d8616942f54ea19d421004888514d8c3218544da4f3d803e3cf28a5c1bf055e084a8a4c031015204c40745147839208228a2c48b0a95450e34d8f07228316c400d513f839e09e279ec08d1e7a013289ec12b012a013289dc1c7045944e60df821303ce1cdc39c5137807601da89acc1d023e3382899c5010a0e1434591513180260f92897c2db1ced44b623f84a2a257120c25151298f1a1ed42c441b3804e06ca822d0450b11449e32685eea24b0d84755512389361a6a650c17502de3282890c4c901f1447e20684131c6501b60ba808f00d906ce0ba81b28193009c04780c8a23b171488dc6950971446624484b8a21f0fe488751178f621c8a88ac26b1cc1444e320837f20ad41961fe840918a13c8620684151c6931860e187fa8e230aa4790470b8d8a41921efc2651cc1085615281bf05121c4403783df0e161cec10a4c1198c210e4608511188261054722510f87e63152886c5a50b8d1fce23282b100ba00a43f9510b8d2a1a3c27951098b4a172a2f9c2af0e0917be2f9868f0bdd03260ba80c8993f327c6ab81731959327e0ba816f193d441e345867f0995305e35386da982b10943184c0186fa3b6a38bc717182e2ffc0b88c148e2f1c5c6018173184d1c5e0ba816f180103260368717019144162408ed8a20712042515101846208d462150ff835e364260fc123183d43f608e8c12a1f7307c08c8c1699b304ac093811f19b143e610d871f01fd40c681887b2a1ef3b14401c803101543d63bc880ca1e716942f8420b841643c61b882089e4f1ad47938ed8a1df120476c85830f2e1eca876c011044918be316862f0bd543ae15287faa1d31a5434c81d8a1cf09fc1b68278a1cb00d402b509190b60d0c424444b88963d0e1d184289e471afc37447739dc608923a2c53702b11d061598f428c93029c07f45db89260b261d8869a857b00fc1ea426d8096176c0308621038609b43fd82150fca1d0416287730c9109b615e826d0e8a3c8c3b9870f0592192215ec2bf057a424432450e386960d044ae50e1879e00f42e5489b869e226a86fc62b21bb0ec421550a98a46339c0c990a8a1b7124433f867b0a9615240a7841706b2420c31150d9829e105c2a650d78fce1f3c31150d58ed61e9c29d4a5b8686296a869c7cf0f4924667d68450916b434c45a88530186246245ac0bf018a22d2869c887120203045224899913217e444b50b580d242d2868c651219f1aec37350cd8912432e362869aa193042c36290c7892215241ed84f68b1f122c2c790c58322152a250c68709421702861ceab1ef543062128452a033171c2e28041203142fe03490bd8fce1e0c22250bb8d8a13b285cc5590a711ffe3ff87d6a16f18f42d18622a16b05f475f84a69e9b003c7a650b38a5220da858c03b00fd3b9635d8ee4a15f0ed42294d418d420b8c1c18ca8992b167c34f8e769923350464a84351921350621b84391a8142b62378cfaa15741142c250a9891215b435e84f0a14f399436e50a58f12428e3c984a2a14312943c98788a13f107472e509d87aa12e284dc63b0db94266326866aa12f18ec1bc86e8a12b1f0c3ab50938a46204a848c7af0e29423e677817118e120c641886d49b4f0a1c1418cbe996b32d41428da6a11b107429c4de389061292699c26b083a34cc6f14dc58da63f9a699cd3306323712845c5a104d6107431450898eb61e52843c4890a4a12d2842c5530dd5420e3e78768a1031f3c312507f8b4a1a6a83ec26b20e320a43124f7f90021b7237cc7e70df21992654c6d31efd326e6548c9a9993342c0b98cc8995341c467a81731951326e64d8d52a0f7))) (q (ReplayFast.packedGroup 6 0x2df417692cf25cd4aee06283310a1e06bc95d8ed315962d3c176907ea5db2e1c28781af018a2e9495dc6a10d9e1b543fa87330f2605dc95d84a4a5d74abc8969279152229cc28781af24ee2a2c6d386a10842105c3f390ab0f9e156c95a8a5d150a12442d2910d0d82171474b92bf879a006a83fd2cf20fd44b61a192af24ee49e42108da7225a4afc301861b14de254c974d10d103b07f440e52bfa55e108419d92bf143a0bb496792e925cf41fc2d2910d1eb6171422386711d123a8295fc6a1082e1f9c95f92e6a25b369c3508a750a221fd48c0879305da180c54385a50d86171434d83b522594ba63018a80a5cf1a8493b8511035e0cec855834d0ab64a44509894714361244360910d1d2e07f400d529185da4b3c948907f892242ec362907f07b54a467ad8a57129e16943619290a59f14cc295849121921b1483f50758d4241d293cd2cf24f24b9c1b78932a5cf4b3c93c836d25ce0dbc48388f703c21b3c35087e70f86466a973c36f12594b3e1a192790c1e4b3a96dc1a70cd219c431d865d056a188c36182d10fa608843bc839706f245b27f8c5a1209a0ed422a86690ce2018c31d82b50c463fc414852cf86de240293cd2af259e4b6c1a1927908e6164c5c983410d422e9447086cd0a4e1f845a7878f238d49e606286a1174a2dfc36681af0fc21b543c78733205a05dc93c8b4ea40b481418052dd8d8a042c27852db8d9e0db495792cf0d42105c96d92e325ba470a972c4730b2d4b7620b92dd0d9e1a84971c7e10f1e1f0486b863b018a4b7c0f0919aa5c30ef425352df877a12a4287866908e627ea96ec0c50d9e1a8420b87e10daa1f9c3c787330f9e0cfc5cd92b5136a2e3496e82210d8611cc7eb916ca5bb2de4816919724f22d1a96dd2af06864b3a7f5c4731fd54b3e96792d194f2183c54552cf9b4e105c96792d0a5b311cc2c952d1a37a1a8486b863b25a24b4c94352d78d320da2943c63b250e4b5a968c63b25a24b4c50b52cf9b4e0bb420b92cf0c1e1a8486b863b0cd211a423992d78d4229cc0d7850f20894b56548864715094b4e2398668a5a31a8428881af250e4112967ca7d082e29fc35087e70f9e4ad453b86c3259e11cc2cb834d12aa06543ba52cf8d4229fc53e8a6d0a2206bc3f390ab0f9e0d3c1a6855b256a221c4aa8a5514ee042c11086c50655498e9399262a4eb01a493a52cd88d24b2e31d8668a59300e403f52c7856a19b2962c60f1489110e1e086a10fea1f848c287850f82110c1439156a4eb1a840f083c124ea110c18087830d0a1f9a164c3af05914b0e50592b514014b063f392bf8f9e4ad295ec1db22194aee23f814f0a954ae636584a4a56f482c21552b58b46191c31152b380d2110a51ac6cf0d421fd486b87850c7628f41e092870879273651a89cd00d21fd43c283b908854ac684d8668a55f10ac1d792ad82ce152a955c36f11f54aa63e09156a54f0ad4952c4690ce14a8e361916ca5430f0494fc0690fea1e14221529d87a6172a94dc03900f1498694c926114994a661a1921aa12b425418052978f8a1f1c3ad8793251b4a34180529586622ad2949ca190bf2286a948c2210be1497e1a1925ea51f4934483528d8d16129a945c60f14f14a2615a8396a50f11a4334527d8d8613b493e84f6a50b0ec42db528388d2164a940d19f1491462e1a1918aa4ff0cc454f527d821614ca93dc33f131149e60a780f092970d344a55277893205a42a552758eb21d6c3c986d50d06129a939c38924e31afc3754ed38ab63b4a937cfe7095149b61e09102a4d70bb481f52698ab642aa933c3a9085549967138e1f07de385a931c33106862aa2930c3311551497e19f89aea4bb0cc4486525b86622ac292cc95d066e288292bc14f0a7949565208a1114862934527855906fe1faa929c63b21ad494635386af1719493e35887f6a49b0cfc47a524b920e29a40d785592155435e36785a121ad492635e869aa48f186c30189b0919b06bc0d488cca48b398c25984b507462abe068801a8d5b1ab455752438aaa42aa920c7c1209948fe358855f0fed48f60d59044a2ef006c0739176a4770d0446d5239819e3d2291bc343238548d633e8ec49673156c59c523386862e4a416c3cb105948c619a8abaa45f1a7434f8a7ca45b06442ca42158122085275ecebd06b93f763d08fdca4570cfc4e15229869a2532913c33b157548961a088e6a4470d0447052218926006a90fc4a909460bfc250521d8d660dfc36e521b8676284290cc33b1429485e11085eea42b0d3c4435213869e222a908c4690b2d45ce3c987c49feb3fd433a86770c52434c29f4ff58fd23fd43cf9172a41f1aec2fa520d8862482e1d883a30b8948260eb81c90b8d481e13f80190861481634584a4a4070ed42e54a178676285a900c4f909d947fe5d28b6b0d9a39e2417d1e90906144441751fd8bb610c28fdc59f225d47e60d7817ca3ef3f840be51f59fce129a8f9c471208939e673c91e8a3e3168c7fa51ef8d5e190436d51ed870e0ca2471c34111c547ae06280c310b947a624190b8a3cf128c26583ef0b054796748869aa3c7006c17a91e1892a1a6a75dc4831d763ed28efce650dbd3aee75d84a2a3bb2dcc5d08b5507c2155472451db892a04447ff51d980820f5a8ebcb7f0ab22daa8eac33f068627028e9c79f0f6547467a28396a39f) (q (ReplayFast.packedGroup 6 0x42e472e91bb035e11fc52a86c5240242aa944c46b0b054a0606c911c967f103c20483fd1c65176e2af8b3e86bf10c4375835f0bb549f63f0918d8eaa1f04180918d0b810af624582bca4eb01a469c52639fc2465a92bc5ab03de171a92ac60314dd494e2d285c4a4670bfc148521b8cda122c95651cd8662275a8dec6c10d350af6259883707460af28c6c3b5017612e28c5c8db0a4a2d1a8c2cb87256a2df2897c6c32285428e2458ff1808220be01e84b88cdb20bc33692809df30dfc8314e798c8e4ad477c90568cdb39e4336882f24c519b6336920d214619b489789f91cf2461421686a30d9e20bc20b87e706da1f0c7f889eaa30b0d0c73c512f905e39e433686a30d9e3a9420b8343163e2cdc591855911c61fd43f48b2f0f4e399472e90b922fa2c6c23f927d1551428e41791cd1cf319b4977882f149a39e4939921a9cf319b4906882f148619b45208a4f0ab2293435391ad0d9e105c52287f7230a49543fa837904ca0bb43d3925706d1238e95a8ef9257120be336920d0cda20bc868927311c6463435092331cf22e745658b6b0b3e1adc3688483225d39e641788e324e6462a71dcb7f169e39745b54b81a1461f125bbc48316c3120459e4b59834e0e5a471c8e30cda4832471c8e3105e49cc3508417126a18ec94448e3905e238c350841724a620bc49ac38b0dd9238e93991bc916b11ac71d482f916a49d4417866d13f2238c4fc893509061b343508b59151624cc2cb81bb0fea164c470879309f2030c2524b5993f20d0c48285970376484a49aca6706862daa471ca8d126a165c0dd88e2905f49d4336836d241a20ba4f9c59d0b8920be20b8b81105e27cc73c8b7e93e727cc3078b7693e71a9c8f485590a221e9c3d0880b0f6a1b6c9668582905f1b3435089f314ce2d845b58b5903c21a9c288882f0fea1f9c3c987c305fa487c25085bb8b7639da5c0cb6d172a2e945c086d1090614449784e798d9a39e297ac3c120e94bce28783bd094549d6336927525df27e41b692eea5e30ef483a52ef8b2e10c49778faca5c70d3c44752758cda483493a52b98c8e1abc36d52a3890641d2943c221254549d645a866d1d4a105c93a928725c64ae2975c2fd1ced4b8e36786a106861fa43cf91e906de24a296fc7e10f820bf42508e76a5733a9420b86a106864bc486b91ff0c76191c5b483310bde08845585287a50e1b3c73c836f11fd4a1e3508a6314d2435c2fc8611067618ec5328951242e285293ad27506860dbc49d527586de242273cc6a11cf147fe19f89a69fd70d344a84a07869a257a45ac66d241a22d2417c6cd0d4220bc0f087e10eaa1e3c180868b257127e6239842c916b22d4336836d25a2031450386cd0d42105c1a18a0517262dac93a84830fc247fc586878f16fe3fac252482f93e620bc4fc4a078d422db45ca8a070da207843f087550f1e0ef49464a3580d205f245ac66d241a4a1c51a836d116a031436786a10cda105c97192eb08e6164c27c92f321ae1f8431d87c10f1e3fc496f52f38d9e1a8483b8b64a5d7031436786a1082e4bcc86b87e10c761e3c97592dea5e7105c978c6cf0d422de473c8b64a5c74a1c51a836d116a2e6c36786a1082e4b8a975c1e1077a4baa943c343116928d6336842c939b030444748b58cda273451a86cf0d42105c3f087e90f1e1e7c90688b521ae18ec33484730d9e4a1a977c0131e5528d620b8a35085e482c53e49cd8c1e1b3c350866d082e27343f087e90f1e1e7c90688b582da298c53f848323d214e4536855f08e629542c984f90a4e22d425249cd8d9e1a8420b842f06da482c4e652ed8992321293ac0c524e94bae062929720994b9e3678442a5b7156c36d466d8cda4abe0b3838b0a964aae34886eaa5270d0c486529185b61adc37a4ff183c23fc2944d0d7246d467e19d9292a0ff29f4599c5fb150919b683f866d25560d0c1b7891c8cdb4abc97392af0cda41fc93b8421082e2ccc35192890d9a0d0c59887e70f9e4ad459785a5221a17141e6801b03de4baa41fc5cd0b8e0f3441f4b338cda41fc6d38a4f148629348d681af0a3642ac19d834d0ab6284430192908cdb41fc957836d0cda11cc2cb841725b6467c5998343165607842d08ff10f7e1f249658622a5d70cfc4ca52db9492291452685a106764b6c508528986862cda4f6c469208919b620b836d255e41fc4f692890cd94b1e31d92c6a513467c351928925d61b343f387c306862cac0f0840920994bae4f589e58a362792944d19f16661a8c36687e70f860d0c5958b2303c206bc826840520892cce1a189ea8cdb29245228a43149a46b40d790d70a3618ec36687f50f721b543bc8589215611a436c92890cd927b65278b3313da2cb459286a30d9e07843f387c3209a3fc42348409234141fe95792e720fd49e60d89044a3cf1ee43ce87930d62479a896c55b0fed41fe97592af24f20dbc89692ed06861b3435092770842105c49987f50fce1e4c3e792b5126216942e283b5079a0cc4758801b121a2484179907ea3cf12042ad91e6a5db0d0c49d52eba4f244b41b789070c36180c1a7833b11d2240c42488f90b4a1b0c11092cf0be2042c7ad512da55e44b4973c4730b2e164c97381b90a5d4b9e0b380f0a59f0bb495dc6c3065544b697592af225a49e435092ed25761b3420b8b7f0fce1f3c19892b5156a) (ReplayFast.packedGroup 6 0xd0452653e9900e3b129f3d3830fd14f9635884cd0db54f8e35886b3155924d62428934a0931ac42af848520921b6a9f0c37f100246a29efc483090a2c6a869d0d31ccd46ee1a191baa7bb108400d509583c2425482652fb8d3e4bea29ec62321a614f29edc60b17054f6634a93d7891a4c0a9eac34111a54f4e360869b228316bc8a053d18b62087c2f853cfa42e006a9e6c50914a54f2e1e184b8a79301041ea80190411133679884cca78f1b048a153c58d1614ea997c37906c54c7698e932ea17342e453453c383da07e400d4969867625a24b2c33b12c946061a19180a7832a441988acea77f1b1476f53bd892640fa799c55920f63ccc3ec53bb868629b294ac3431489486694a8a72862b0d0c90c430f8f761ddc1cb830f062a39da9dcc1a321a147068e08a8aa4ff49fc51e4663a4b629a204fc09f0cc60a9c3a752a98d3e1b3c95449358d7224d28b9c33b067222ea49ac0f512691e2635c82db0f11455e8b991569f830f742f54935926a14ea3d6cfc10879110e36784428117022c3d68560a76f105c2348450a76b1ac4242855f20923b129d9c37f247d4ec635087f6a75f0b6c35c87d4a75b154c3fb5027a04e3b1281bd0370c49110e20e8442a75711bc82253a9876a17029d3c3790dc140c68188584a1eb43d41cb4b3b8ab2156c59d53a596e23cec5a953a38d661fda45ec5590ab622f2840c7e70b4242027dbc5531f6d24d649a84cca743006424d539fa7024d629ced00708794e6e20e843ca5534aa43f053998f2e1fa29cbcf9907d94e562e2804104094e4e35c84cca7231b3c3fa538f892639fa924c49324913b9e20b8ee6a71b0b0c37c538b86f2429e853878a9fbb3f7429c538989261a6a9c3c6a721564e161c987f6a7071e7c29d4ecf877211ac2878ecf22554e063d1937f8f1e44aa9bec55309ed4dee2359278a6f30ee483a53778c7e48729bac41d216d4dce1da9074a6e31b343678ba4a6df1eec40286e0a6db0ee4758536b89224c0a9b4c6cf0f754d9e23485530b054d9631d86e6a6c71fa47328c16a6c30e4c855535f8906107428783b908d6128c9aec43d26b71e0c3c85359890614ea9abc41d1d754d56008801907a540f62d2903c96db1b3c5b653538aa64ae283dc48320f526463018990a6a307f42e6534f8a2e4cf24a3c33b069a251a4c8c61b13214d362d581ef0b954d2e35986dc964b146c59253498a1e2ad29a3c1931d094d16542860712b94d0e5ae848316454d069a08a730a1e29329a0c51b0a2a290a99fc51515454c6619893189827304c60e533d91a6143c45d5339867e21c28c3d31d230d4cde240907496272c4c287851b266d21be30a886ea2672c4c287851b117644cc58d4b139626145499c4b1396261424591533b87ca17ba99cc4fd16854cde2818b1aa66b3cec2aa8fdca667168c31e8624a6631b443678a66a65f223419c8a20a5ef12cc97b84b8a65b18542ff8a84a65719642f54a5fa65629ac2aa8a5ea657156c2ac8a50a35718548d553298c2a2a22993c53109654c960cc8142a647122492453218a42142445f531f85e60bd400d531d86860cc41a0889ca6371b443678b6aa6330cfc4b953178862114a98ac3c926270e8c215531185e616ac34d530f8aaa3f7472e4f15808e3c52986c503215549e628e9278a6171b0c11085a50bd94c2620e88e28eeb1b0c3ba516b8abe45aa983c34325294c16111930387ca17c297fce9704094bbe31f86230cf61b725b6c6cd0da22db2951c6d125454b46237806908813b4e27d8ed2a4370ec42e24bb380d22eca8fdc01b05e6450a8dfc6cd217711ac85f4e3b874610ba5c8c4cb126b1e6c3d1466d8c2a183c5c8435fa4364bbc49a92ff25a24bfc49a921b0d4619b4868927306be0d0c5a78b6b17262e7456584850d721b448fd435f8d7a0d7a336c9350cda486c1b791bf0d463a9420b86cd06862dac4998b7f0ab206bc85583310fd213e4565879f1c76122485d5301835e161297fd21b24194bf62428538a5f7078493e4b398ab22ce297cc55b1689492e02a814aa38719743344935a4364bbc49a519f8bf629f285cc341119124d690d842d233e486c3678417126a29a453990b9241a48bc53e87e921ae1e7c31d8e5d0dce1af452e50b9a33e24d4539921b0d9e0dbc5348a910ab23a9420b920d245e492c3dd87e909f220143cf917d1cba14e45108a5d08fe42ea49ad21b233e42e4906841724e6470c3518934a1730dbc85c52f781b214c290bc6c3230b16c434d50b98cda467c90d90b906da46142468430a30b105c35190d70c761b3c3f4879f0f761ed48c292172587111c3345217882e12cc25c925b252a397497b84f908d210c400b801301ce14942c1855916a9461620b86a321ae18ec36787e70f9e1f843e08ea5230a0ed482681e103be4b0c90b8944a30b0bb425984b909f2461497bcef108a9461636787e90f3e1f9c3e7841708d210c41d8903f219a46148d089231cba2482966c55f0ab22d0a85cc6a3233e486c75286cf082e48345b28b9b16f224b42ac81af0f761fa485588050f3e13e48be90b91cba2af423f90bb168d4ad63608530a4030d3c444519f8686486c90090d124e648348cf4935a1ae18ec49a494f869a253a900c36f24014ab61bf87f6a403105c1a1921b25de1b3c752920d0c1e1a743f4879f14c629fc4808a6d0ab2)))) (q (q (ReplayFast.packedGroup 6 0x4daaa6ac5ef28163d6a4dfc61b0c0626faa0bc15f282d432e24890caa677502c99d54d38b4e0dbca63d4c70b8d533e13583569dd7494c775910ca887510ca6754658b4e171ca3294d180821712775c0411dd60f4aa67cb3725462dca049c02b012553360e4827ca997515ca5754c98d2e072c9ca5135a26a049c08c8c24a98f169c80c94ae9f6300547d854c58c7619aaa61c3a3003552ee21785a90746172aa4cc01100324a72a2bd20b0851510ea218b10a86751bc4e8538f875e10a20bfc37302fd4cfe25c86910d32398c0e38f2c9e2f1a542e5417f82fe3c5c929928128bd05fe1b7817ea0cf146c99f418da95251ac9c7418b9d8a1f64a19417f86e605fc1ba917b031613e40c68f730e3b1454914418d8376166c0a680d52955062e8d68f1724a645ec50392590d9a062c83385cb0d2a1a5c2d485ab0b4e517c0c3818d27ca050c081801b00e251248ea93ff0e3a526420b854f28891c76a168a070d9a46b42a9854b16c21c7419f907507722622833cf1706ea00e410285ab0b891f8e3669457100a201c3cd94bb29860cfc3f1899f137a0f8483354c394ba441454247e3867e0b744cf84810fc553064de833f150952fe4a2833f13a15116a2287f6a35b1a8c8d653ffa2aa4ffaa22d47906fa2d84a229074a9772b648828aeaa95711cc03d417f82fe0dcca1a417f86e63c5c7c58f1702fe17329f2c227277d05fe92c94ab06ea3c5c929917b007208140c180150b56071c0bf94bf219614ac92c8a0712a651247b9942d16c252ec1bc837d064a521c56c925f01e64f92a5fd2590d22126c76f945e82ff00e410281c724b245eca5f8e970d8a14ac0bf945fa8923dca0bfc17f28be152aa5fd2590d223cb2a5dca07289250b48ea86a1297602eca5e814d034e40aaa5ecad913e2520452e54bb8d421294a5cc793272152de1f08df2a8db51b450554b589923c22a59caf706f62b3aa58c4f909ea2c4aa57c5a7295b18dc0e49466a9570dd478b8019002616a42e58373040952a617290caa94f108422754a5884e3f0aa51c3f318b9528624c815f293f10ac2a74b61a7be2d82a4ec42b0a91526e9ef8b61163d47762bd91dca933281ca2491d5292f526419f9496a933238c4de549791c62a12a4ad42d23aa525419f8a3d26be29a2a4ac9a726be2622a49c64d1f85524623b8670a91f265428789aea91b1b0ca45c1830d3534be5678ba516222dcc20e8d2ea913518c34d548795c2156c56c49818f9218924bac97506f6260277ec37f1df952160d08142a9070df4a40c2dd19514c8628d9320a8ff2974a3ec33f133d48a61a19228a8e751cc59b547ba0c62dfaa3cc37d15ad51de19580b30d3551d61be9062a8e74dc499b8b54a8e31a84937546f946209ac545546d974a09ac57b4f1786ea0b4478b44d589aa137474b546b8d8a478278bc3751e2e19c2a34c5a70c6e4824a33c2770c6d51962d386371e02171aa31c2e905d6006a0c1c2ef03053c5e01d8f16a8c327ec28789eaa8bf06d40d0814aa8bb281450089d913a227ac2d186af05ba1a8c852545b820a050aa2cc56f0b2d060e178801a82ff05fc0c1814ca8af1b6c37086af06fa2baa4a7c343129d51562358588a8a7156c59e534f8aa6152299ed34f267a1474591494986860d344a4525f95de191c5754953a4be254a503ca0706860cfc4e3545182b6032c0da818ea89f1b1424a82f10d355136242855f1db1512e731801b01a212d2a24c34d0686180c4ab5435a6820d0c9a0942d0a1e497a592d4350a2a2c928eed1dd170d5116a228ad6a88f1b8482b8b690ab22df2a22c3b915a14e7e2ac939ea8870ee459b544186622a62a1fc10b064950f634c8326a44b4894971c34325c550ee29990010a553f163518fc4a8734d041a18331286f4d245545435966e143c5c354338d5e2b12a18cadd1cc22ac2a14d21d28521b729feca690abe2972702c391072635f2463c37d06ad22fe1bd88a4917b22f4463855f117d23164658555118935fe6bf8391072a36226bfce05072635fa99cc03f07a603b41728f069ee74ff47b9933890c33dcc1a68860a85f50bc19b833910e150be44e834b12e545ce8b98aa890c70d3c19d834d10c550b64ca833f149950ae1bf942986fa2a62a13cad709fa2b62a0dc1a3283550960ae854ea847044c7ff542186fa0d5c48d86e09873093c126823d187102b605680af0d35507e35393e2a83b265427e899e940f281c5484f2d9e5a0c9aa0dc1a10649254e539834d12a550661be91a8a63311ac98c54178932152aa0ac56f022613da5a6c6a9169949664a39258a6330ee42878e38a4b34c6492c5413951e0b1c4ae49478686251aa07caa9166e0dfca075411807201eaa07cb1f166e4ed458d5409892e10aaa03c34314a1278ea048517280d22be59a88e50a022d4243bc5150a4222ba43ac87509fe146443b487593c6143443a4b198a2a142458c540d89064f9aa05c6c10bd9502658d850b1175501e27e88c2a80b27ac4f8850110f1500e27981a109d950062fc86091505461e1a79186a7ff1abc5a5471d94ba29a4548855f14ba29a438e8a3ca7fb3dcc44653fb9402078454251d5a3aa2a2a912d2251521077e0f081df12894fe63058a8ea7ef09843fe825aa7eb17ec5cf52b18d4e201495853f38676274a9f8c6c30bd94fbe2b690d0a7db28240f08a8ea7d7) (q (ReplayFast.packedGroup 6 0x2f5a0c0c36f030234bc8a193fd14d22a1454593091479450e35183411146237ca3a88e09bdf09ac6f74d2f869e45641a1837d1116222444194eb10fd32f6294944a830f03b40bf925701ae54a40c28523289506062d394cb0b8d03b60bf80d7030a54a492b80ed276e05fc06b80ed24ae54a40c281810b4a061c98e8bd716c3060c866418786de09f47648bd7030e13e4a2541878af62d849e093e3030d2d868c08a1728be2d841c987ea97af1b0c1109302830f50d4a1581870fed2d8650b8b6d28be1a7485541878d4650cc5eb41858b520f1c2e24181a71203b60bf80d72a52495c2d385c50b8e0f1c076848b03020dbca5792452986060c258815f021a02e20c0c0d702fe03b42d385c5078e54a492b931d00360364a0b815f032e01ec0c740ed8b4e171c1b794ca81af05fc92b882301ae494c88685a529fa0ed475781fd20320f4ca4983a101da0dbc17b931d0376450c9e381810a9e0614a78818704ae545a0c0c6a5263a06ec1c791ad030219ac33885e5295609845b084f90b2a154c0d08cbd1a5e54bca134b61a63a06ec1c793ff1c0a2db409f818f029e2d84a0753ffa53249be1a1833b254628520c0cb6d263a06ec1c791ad04ae094403d94ff2a3217bc27c80bb0266199c2cb855303025114697418196da46b4937929881db0f4c1d08eaf06de0bdc9e3852b28724c741b7838f01da06d470240ed8a56095c12885ef0cce3a8206bc17f2a06534c06b80ed09f20602775cb5509fa2cda0c0c36f298e54dc03d94531d5e541ca8440ed82fe0dbc06b94c72a0603b4a9b882324ae3baca2981811d5e530c2a74e059c0a380e70183951b0d3bae92b807b28a6541475794c329e103b61b794c72a6e05fca8194d301ae208c03d94531d5e0f4c1d0941501da05fc41194d306de531c06b95032a5a514c1e983a11dd650541da8257235a541ca8080bb026654941bc8b6d28861eec93793ff100a4d1436e4eebaa0605fca6980d728a60f4c1d08eaf00f6208ca0a953901db03b42978eeaaa7305fca69836f298e035ca81952d28a60ed412b9501017654e2a0ac6c5282954e65b691ad068649bca8840d786de531c06b95378cba19aa65ec51525310616338836f298e4adc0dd8823197a153c2c58199030a051aa9ac33b2a67180c50d40d782fe534c98e836f2a0654b4411825700f6546406594ff0a4e1b1c06b4a17a60e285aa69d4d3271154c60ce8548aa5f0df43fb525594be4952a96c5cd0b8e16a41e9531da30e4c72a95c6031459540e0bf882324ae07f49a8803b006a00fc2e3825f0d1e08b4a9595031dd614bc7419414aa5705fc0fe85c70b4e4e22a94c3cf26a1549e0cd8324a8a717342e2825128a5549619282510b8e548e34b868f065154862d581ef2a3f08740ec551d80a6097aa8dcf5904bd54660dd9517a64a063aa8ac6a727fd544e2f2869aaa23180c523550f8906129aa86c5530b29542e09f8260aa1303b4775c1b71dd5541ea8183d30b5253fc12b85c6aa0b05740c7550183765402a81c1bb006a00fca80c107028553fe0dd814b03421652448c37d11212d865b09074a98f169ca6354fda21a1694110943703fa3db2a7dc1a3287d53960ca8142a97b11dc33454998a92525e0ce854ea86f1b0c2f85067a0ce50da0bfc37502fd522e731948aa92b16ac0f885c6a8bf0d0c52f54538d2e1a3c79640ed807e03b2a1ad2cd28a62d729dbd4a100354e2623b91c2a70306540c75345965e191c59852cb8b5652627b9c10501712d3636293888e3b45545a6417f8e3a05fc929910d0b4a0f1c1e7837324b2218410286c31d924c120bfc37302fd21864308f72a3bf0f2480f417f8e3a05fca248f731fba1c7450394491ee63b244a9836f0d9a4d14a7286a3067e0df43f491df133d49ee23590af8ab633ea430c34310c13f7606c81bb0a523bae2ca819d031d1c7638e8373221a494c02085a524b23baca6482050d86088c1e2832b02264c0a38ec3730e391f8e6548b4e8e3b281c8d686cd0fc613e4a1a871d1ee650b40dd859b0b2a11cc2b793808fc746b45038fdd06de42bc23994491ee650b40dd859b0b2e149c2a993ff25961f8a857cfdd140e1b348d694d328be4adc0dd9449285a47548e2927b1f3e149ca7c859b083a11a48575381a38a49ee3fa879324f60cfc9b68a5ca4f74db44cf51c5a4f628f2857c6cd235a1fd43c283b908793f768d69259140e05fc4a994491ee650b4a4a8fdd06de475485794f927221ee4a5e9497276e160a857d1d5285a1564a4b8417215e4a8a7eed465082e1094a7c84830ab24e048e28fdca9f347fc5345381a70247a2a4ac95328923dcc50386cd235a4964a69836f23aa1fd43dd87b9100a5254a7c94bd8aa6156c8648ad906fa52f2a7cd2b90b0611ac5855495a92a254aa7bc20529eb071c9df54f385ca40fa807c26b201d53c601f818507a60e942a754ef84d60a2aa76c56701e153ae20e8e78a9d3036485954e78c062a1aa72caeb0c0e25fa578c6d30d9e2bc256fc6d10da62b7aa71c3c7091a12e2a70c64d0c65537e33f8ec4a9bb1b7c52e51e18d824782a6dce7529a9517619b89d69b4b27ac4fa848328b9330e2359044997b208c95b8548996f32dc6ef8cc3050e36b265bccb705060a2465e4cb7996e0a146d254d986fa0d62a6bc18321954b0e96185cc94470dec511536b8d22) (ReplayFast.packedGroup 6 0x390a64ecc9d02e605bc6554c9d993a05d46aa46178c2e31f2308c61118e533ae6418ced02e233f2672cce902e233da30bccf902e233aa308cce502e233c2302d55f0c0a18444d985fd136118462fc86091375181630286110c2e2e2aaafd55f136a182c4e1555f8c32184c5cb4c258046557a096c11d025604b46125565802a039aab1c0a701f155868308276aabf090c0264cdd87f63372aa7c00f2a9d55761718358a1fb04940d38cd921f955462e19558aa9f005c1ea54938032005c17b8f06924f0c5ca494855924e06c442a5549839e0892751c0311d454fce5ba8b270a222e32507c3a907d9172686e854f262617224efc5690a952776054811493a70cec1a18a0e9397042c0a54873aaa2278443995491396183c30189dd13be494c2d2833513a62f5c0c294fc927f15542c2487393c221cc36293f290e7553c49f89e12a92272c307860313ba277c88681fd066a274c1a4822110e6556eaa58183277d5566020820caaaf088c102554993c255249f95555895202ec185554d807e0c2aaa4c9e12aa25524aa6555383f64432aa8c93f2a9f186c4f0554d869e21caaa5c5af07c617c2a7ac2e529ea4f92aa4c9e105ca551c30789dcaa8f07ec92b8e870b8e0c2c1d3803f019a006a86ec69521ba153aa02c6990d2613c243ac875280938fe2408e3eaa8b1b347bf55438b5a17b2aa0c47d08a954fe1328f74aa7b0b8c69c837b0e5254ee3a18358aa730104a61523d8f6a20142c186610db53e962b98fa4a1031a7c840439b8da648f2016cac506622a12006c39b005a0032a97c20506d609da777c2531ddd546613d827703ae18c2a8bc58b08ed54262248079002610a2a83c5a70c655416327866aaa0711bc76555018c9e18ca842c379210953fe046801f1ded53c61bd94a2a9a7105c31854cb8c5a10aaa55c1531e75528e16e8358a9270c4c6e654738eca0d62a35c76506ad517e06284a8a8b31a5c347832aa8a71b4c16e86f4a88b193c7e154438f1a440aa13d11b0b9527e64fc8faca81f179c113407580ea114a903c62d240d2b7e3668ade95e31b34578522f8d4648ba827c019209d085602582148c970acc3254f05808e3c1282ac3a320a90c46188914a9e13017478453ff88e6193421553fd8d3e1eea9f1c6d328e14f1e01f8eaf01d14f062f785ed0b5e0f929dcc1a91d7d4a069dc8ee495932b242b890cf25022b2a9dbc0df25854e7e01f83d295932b245654d97886a365a564c6151592194494053458ae2165a96ac1950dd54b0e29484b4a5331b4c3dd52818c062b0292ac2c3072d3afe24180c1094a3afc76e52458ad2165a71fc7e10f1e129483a82fd13e70ed44f98e769a1f15643ec444b807600fc0c7417f8c6639d42fa40b186e60dd406b80b108960f240bf444b88e619a492981b78b8a169c32e417f82fe035c0588473036e1c9c92b83c50036112c687852e889719c40db866906de06ec06585270b2e056ca28856b0202112c78594690cba44342d28251260506de0db859a9a1f11cc0db9458816305fc06b872724ae02c41e481850b8a1a5455784b8816302c40bf80d70e4e495c68785c50d2e1a3c2d48e3f0036505c0d0931d1eaf068c1944e3f81ae343c929817f0b8a16a41f385a7016214cc39393171eae38fc58991dd9e42528c62b4e3fa4ae17142d4801b07ce14cc087910a9a1f02c40bf80d70e4e495c1e2801b1c7e1a542d385a50b86343c0af854f0cba4b0a687c68f0d2a006c29991dd162615ec1f492251a1e1c4c6d251dda036460608883e709e5406e116951c9c7f05fc92b80d70e4e02c41e2801b0a66171c71f849902be153c223931d0306535c80d83e90ffa3a8271fc17f24ae035c39380b1078a006c98e8183203651ac5898e3ea0372f5c799c6c3044204441954e3f82fe495c06b80b10e4e0f1400d83c50a664c74393818328d60fa42bd92250b8e1ff49228da59c9210046334d0f917a0d3ca1a4181830651aa058c0d701620f2494040b182fe035c39392570162171434a86970b52343c0bf80b10b8a16a434b869524a60dbc92b80d70e4e006c06593b702b602e408181050a560fa40c0918123b906062bd852b071e4b5450b945f1c7e0fcc72440b182fe035c3939257078a060434a86970162343e00d80cb02be061e08080b8816306042e186970d2a035c1e283b506de05fc92b818704fa20fc06593b7016202e408181050a564952058c68f0d2e02c4734814f16da16941c7914325323694a158f330cba343a799d34520362dfc5658f3316d5343e6f48d0f1b6a0bfca375299a532285c9cf8314a76f032c34b8695162604140ad80b8a713040c19552dd82164b7434c8ffa830305fc2e380d7078a0dbc92b81870e4e006c0c080cb076a056c9db852b16264e229dbc0cb020a5144226832d0ce2095c0a15389a4aa060c0818f0b0292094c19552558af62db41c79255230251ca92ad25525ab50d4a158e2ca4ab46b450b83150ab24e1a922d435068649528a1d1812781406e32392d506622b120c0c49902be06042a74f0b8d221a4c05c418781ae169c0c38cbd87921712393c3cd26a1061e0bf80d706de495c2d385c50b8e0f34a578181a0365144a6140ed8e4e3c2c32440d786ea05fc92b80d72a5206140768181003615aca0b418182fe03b492b80d72a52061465e931d244a061c0c08d2f8b4a))) (q (q (ReplayFast.packedGroup 6 0x2ffaaccc31318f13d060e38c708493029c02e83131e09020e5ff8083055a0acc1538c7518f231dc0ca819f0336068c6378c6b2086321408d870d18e2008c124804d0dfa1c647a09121097a31f47be92ed881a31ea386d161070e414a012c05d1e121c3425e80251efa31ea3bdc045056217543fd877b000a569a781c195034631bc7818c84a2ff087c7d943ed87da179c8bf43ed897a00641f6917fa5da31f226dc40117fd0c6e12a822700aa00cc01a9109006a31ec01995bb18e2004c2e78c6b026a31bc12a830d023a091c435814707e631f42f383e50bc2321c25e84db09c203f4642831b0e4231e43d7864aa2bf04d4637831f2bf944e618e869b1e0e02cc731849a9eb304d4aee4e8b8bae06fc09a8c6f023a085c39e8e9b25da03f239cc1bf0bae085a388c2552bc9086e1f78c7a83cb04d4afb41c3862631aa09ac0ff2272065463c800b84aa002a07fcc73227208bc09a8c8302823d648af8c7d04363a2c3fe8c750026007463895bb03860f9c1f285cf09c61c4463587390e6e07941418c77062e03fa8afc1352bda320a09ad599026a0ff463e41358e2604d46359139022e08bc639821b1d063df463a85cf097a57fc3885139a2fe320c2048ee918f543e62028c7a81ff03fc0ca8c7881ff0504af68c7d01fe3a2c25e913081ff3aa4638824701fe016439082550dee452c6394f9d9f320f9a07fc0fd01fe047408f800318de2ffc7ac811f17fe045c02c822f0ffa31c41c88c7704aa31cc15795bb068244e210dc19518f2064c1578197032231ac6428c6d0632410c10d87210dee457c638800b04ae0a4c168421b8c923e7425e8c8322623a2a005c39118ed0026023831900123c643a8873b0016086a004c007001243e238fc1c30632086c38f8648ac03100463e55ff8e7a3a6c18b80fcabfb0e4c63c55fb9d02165aafcc36d04fd57de1c98c6eabeb3c1c82055f3abca31ba976c1a325d957b67ac95ecabe3071c10555ef87f62ffaaf6c3f318f557ae12a90eda1da0152af4c1070651318602f8c60a097111c989470598d6412c38255e787fa320aaf2c39518ed57761ca8c6eab33102463d54b3a966315c1fd8e38a9670fbc1fa8c6295b71b3c56d533da67a1454290851b11652bb657685e707b60f9c00c83ad045a18dc1c6865c90ff21fc1a0834f1479511e36e86a7288d46c68d88a7e9a531224acc4d2585c632a2576c5e707b65772563caed06f62b1a617cabf06f62ba254bc37f06fa2a5245fc37f06fa2a5a270c4e109ae1a6a44fc8bf1123224444f4c1f983e30bc08f8d24983f04bc60f4c8fa85652ca645cc8b050e0a0c6474c8b99160a1469455e3a80a3feaaf0c1831ff5577e08986c509e15776aee85e707d52b6e36886d315b521fe456834310fd57762f395770cba18dc34b81d3045a044c7fd55db821614aaaecc34312a9575e01f80eeabab0ca4ae9c19b01713c0e2338f02aba30e8c1eb51eb8c9a550a87ec1b90b3127360dc8594921347ac4e68908840f532410348efa1fa06c40d488eea1fb21a40d78846a1f71214265504982a6412266cccd921fa43eaae7c3d707461142ae6c4051c89391e80c83d098cb31942008e46ab9706bc76e55c9891246f2ae3c13f04c557160d79454ab870b8c1bd8ca8ab831b3c82255bf88de1622927c069018a05f288fc7f50e6205da675c48301821292650cca119d530f60ed8c3ca1af4e64265508f86fa493a3afc29b22191c0e34f90d6803f023400f804d0e061d7c1a8491b84d6559c48d921c930353bc13589810e8d33be110826099c701a42224ca58e863982651c401223d327e8478ce29867328c6a5817319dd302628792a2980f05cc6524617993e185a602cc07186630141418c0898670a141438c32ab7b095433551658d264592addcc710b7e31ea61ec2cf054130c611085f10d2e0c9a603cc0718620a2461e55b98032005c17b53a988fe1a1c9d484b8a7bb4074245853109720374a4c80cf27b956de11082cf04b5446e1e4911b1089461635d9184ab6b125ca4c51b7879e46daad9c5ab03e22112ad8c5731ebd56be2fa8f5b0c615006a008a770bfa29eaad6c60f14a951f61a1947c81f7028c07d55ab86fa228aad4c5531d95569e37e804c9f5f11347d755a5845a0962ad1c1b92b4315bc2ca559f9656143c5bc559d8a2a146c59048d5923a030c48348c5818a2a1245ec8bd118a2352acdc6c3065d14f620e853cab330f9c27b559785ba09ac1ae55958d661b341c18f7eab2716b431955918b5a563e3298632ab1b136c7ad558b875e150c2185589815a006aac3c1db1cad56161c49286ab07122ca4c558186f20d5a7b5c0111ed555fe01b807eaafb07fc886557b83ee171aabcc3c9096506060c0801aaaef1af42bc86eaaaeb1aec32985eca25f060c897557389224e3a91cc48b05da05a491c5571891255be362810b09e5133635884cd1d8955b629484ba805f00bc03d4fbf89123efaab5d0930a4655a601f84b29d73440c2408eb8aacf0e0c1718356a11b121484654e182160522a1ec5ad29c13fd605580af0a95390e239844e9bb319347d5484b90b60cec4254c9982ea05bc64c48099696237c2808b2e84330abc10c48018d2250f233ac6cf10121f3c31192ef0cea2002404c8090fce19cc36e4dd58d9e3fd26aac6a10f7533c66788dd50ba63762678c5d70baa) (ReplayFast.packedGroup 6 0x8fe5d78bb123ed08f620e87ad211908961548c60843704b460f4219829e0d542a784171cf1085e2449578842701a47fb41e59f9617220e8c5310969070e1398636837f109431b41358036398c9e5412980ee114a08dc6d10d42503207fd4350db503e634b868f064d027631e85a31301025e0fb910c811344d4091812f0251021e448837f113d02160cd93808107199c169406189b213947714059838e57d2026cee3044d01262d385ca808b152c21840258dc61a6a00ec5e10bd21a6a005c5e707cd00262ef9512800b0db489f836880071b9c3478630800300945ff813518de000464281a32bf900060128bff000a3204000811700a600d487c4001804a2ffc09a8c6f0002000c6354001800a320422c802517fe00740058c7d000231cc022819b18f20abc18c80090b9e0fac1ed84bd18fe01847864045800231cc0128bff008a0a9463b8e8918e206fc6368005190204d4637858108b2002c63e83171eee08cc39087230dee1ec410b85cf07d60f6c25e8c7f0a6e1582022cc6d00ba410c0028c8108b200740008c73062e3c12012c00508263202004c00118e60014640801d004a0abc0058c7d063200243fc84bd045e1dc2012c005190200740058c7d000231cc030805d010e31fc63683a90332066c6358c79001212f41f2401d81320274012400b800a3204af780051902002c63595e70272014c01a821a801700146408457000231cc024800b18de027400e84c9190a068c0ce8c7918da410c157831900ba3c64782873b022e046c5ff800118e61ff402c8c71045e452a00ec0051902002c637809d08ae007463c819b18da011408e8f08808b000463982a518ee007463c800519020fec5ff800118e63a246388233062e3a2a00ec00519020fec022400b800a320422b800118e603fc0c88197032a2ffc6368c8518f2026426487ec800b0004639823d009a002c63b800517fe0004639801d18d6067c63c83111d1231c200ec083000a2ffc09a804d001631dc0008c7301e60c5c0a38ea918e206fc10b801d0026014a041c04d001631dc0028bff000231cc7448c71062206fc63c819f18d60c5c10982170e720ac42e7801d18fa321c00983eb0cce3c7423e404d800a2ffc09a8c6f000231cc39e8e9b009a31ac08e8f7718da066cafe404d833e31e4002804583ca2ffa00ec5cf0bae0f9c63e400b800a3d645ff4005800231cc11f8005012a31bc0c9819518d631e418c864b008a1c8437b81d10b9e0862003c66708f90016b00864b001631fc030800118e608fc003877b190e10546418083081a1cfc0268c7b18e200740028f7d07423a0c36084d70b9e177434d87fb21d64c7c1548c7720a631d2041c061000231cc37e87010e32416463c819f033631ac7bb8c6c8017002c9764081a0c209fa005cf5b07b6111c23b9267212616b47234007800231cc11f80850016321c0038c8508c6117c63e8c7f075210341ed8c7b088e11dc9ff8478800f000463981a10346065c635800718f1002e0428089000231cc2338083190a06840d1870518f1001e2f98c6e8003001c0008c6f026a064c1c28bfe80030004040812b000f001c38c800b18f257dc0c981c300890096637813517fd002e0038719004a00040cf819b012e31ac8218c7d001603e464383ed208d025e0cf819b034631ac82191211909001e00086fd012e001c5ff409780020c6c04b8c7704a231c401181d1227a31bc200819318fa31ac2f3800b190d025e0128001012e10346128c7b082a10046388c8318fa44ec2f38f7d190e138c0058c6a804b0004110802517fe0746206840118f63a0c63e4045832606446358f5d18d900960008007826a1c4463740018002064c6378003833e57f2000c00121da04d46378fb31e0500066358bff0c96000c00084151905000e637819518f2065c642819118da0c6c0018227044a136c2e7830d190e3d7423382b30e4209243d780970049000e637819518f20644636831b17562eb40e881cf18ea0da41aa8865036a47dc476400197fe0c6c04a811b0002321c26d81c718e2008c02686fd0e3257f40cd83ed208603e2000cbff0236025418d808322fe001c000800300463c1463882a7055a57f463b870d18e9001e08d831b22fe0254022804d000e3bea022c64b008a0c6c04a917f1dee3bcc63682b3033631e23b8d13100a90c6e3b8831b1dde3d0218dc7710636457c6354f41848e31c218dcf4106361dc27a0c22f044a004402a877086373d0411180f30636093463b4f41845e40ea3b8c24f17fd136e113940f18fa1dc426d805121ca00cc88495bb10d53c0e18d95e48ee3136c1128107026a0c6caf9464b825631bc0c98385823e31aa041c46508ce118463e8c852b1a31fa012c64b18ed002e117800b032a31bc012811b01031c445ff400b98f2002c63c822f17fe020c02e8001000e0204636819118de046c02686fd0e323e82041cbff023e2ffc63c82b32bfa31bc0c8819718da32142338083004631c41288249012e31da041c197190a1b642338191208631b4159822f008e3bcc04b809918ee32041898fa10e421dc41c2874118ea0d4c20a81cf04ee320c1678f52804b066c636805d0e222ffc04180251e063d02012c1a3190a119c0cd8c6d00ba410c5ff8095010652d40128c7ca2ff0c3411295490456071c63a8c7100be0ab4acc8f0322fe)) (q (ReplayFast.packedGroup 6 0x4b6ea76856724593fb60a78feca55f193cad85247a48e4a2e1a19214a4db0df4a51524791b60d0453e51cfa39e28aa0e5c69707aa530c0e585c6a46348c453d52218d261a64040521fa2c612d290cc0b502d5485e242855f0995484e2ad9288a3ef507c35c8ace8d5b507c35651ed8aaa435a8f3c41d261d47562428b91211945fea1a8b72a2c7033c06e801aa25f040c897515f89fa479a8a5c6b125b544d621095b4951b1a5454644678d82119a751c1311d4544c62d69574a2430734aa850a58a4a55c2841c6c12a953b9e36b95149dab1224ab54e339d5e4ce26d3c6a1214908c635191d0842b08c410a418b9db6062a22dc2f128ed027e22d809e951b125c9b549e38d464eba136c46504d91c76353871c90ef21dc4f14a8b90c650ba544c577255d29e6177921694e3183c923466387420eac25c4315862a198a533c03d1da9296607380eb007e4072524c545086128763168eac88231a448b14249849252cc1ff83f707e23152124c2490822102c2018c5a882338cc2088c508493092471a49598d1e1a5c9cb490581c203448a0488b8da647422eec0df210d035e06b8a491512241454540d781ae29c45459083151a369c2ad8a590ab2299c19d8a1d069e222c864860f0c3629e44ac85dd261514e62c18ee70a712fe623a8bf8a21f156c87b4aaf879206142e286950b5612e44168aaea1f3409498050ed88e21622875c0cf1055177624886c501e215240cc920b1ffe431c2ee9253221a0104a46503b8ab640ea85ac55921ed426e1f984ca920b180c48250838aa6369e06b8a711516146c5468da701ae29c434e9386a0bf088c0ec4d118182344282cc6a11fd1410e3509076a0770e0c3fb50318a523b1a815c15327cd3fde7ad844e9f67169442243858d420e12540c1bb0b2d292630a8a8a81af2a2c06b9328945f06547c640d781ae28bc8688a810c062a2a517ca8b149213e45174a499516035c51785090a2a296452484891a6334c42594fa380763caa618d4fd24a528be5178a4901ae30c47d185949473123418d93ca945f035c51783b9147230c49724a2f945e30c60dc9212945f28bc52c80d725ca183c53c92b71f3e4a8c5334a2f8d3a369c06b834f111606e49728a39139f3f9c9b64905a5022a0206bcc3108e615ac545856f14b2299c24293311472035c48286ab145e11a434e85530fea186c30786030f3a256453c8a810996025c1f990bf139d035e5458c3108e615c406b928a945f30c42398a390b1611a4545869d0aa61424290851514b2222c52485670ada1224764933114ce2a342598905076a42fc4e7836d145e054c1be8bfe986319a454585530c763ecc27c8571151a1a9c60b88070f36470c2b5856f0346299c52c848509960f7430d8959067628743618c309f67065c2cd4fa38a52484a7d0c3c924a53dde1e08481018242d2124c2491c8926b64d6834d16fd3d7624590a31ed13d6623c85929ea70c240754f41818a05da5b8c3d107ae00ec228493996e2054c49c4f19a3aa0d0c8874a1f943e3c36198834315993c267848b9f0c8e2e8a784c63f0c822e72782cba1174e18f45d24f038d8213ca377c5770a9a15240cd86910ddd39be0348e6f05213bee3298faa9de71afc1c683269ddf57e41504edf884a526424c80e9007e00dc8604c8d8cb618c243bc50910ed322e2c8847697572eac6458c8c9d5324541e48e8b8c1624b269fcfb122b534c69a385949a4f09d40ec4cdf85ba0c02643c04d065532160a981a906f63b7441e955c9907107486986229903054caae4c7f8c9e534a0c6c2e5031931f60858eed08b2060ca7b44d986f2136263dc573219131e62488fe298ef1b349f04c7589f640aa639c50f077a487a638c59d0cf6426c3194c6f837e1a547f74c6d877a51c2635c4fb24d931861be86de98bb3d5431b468d8b3e1ad43464c258a06155467d4c238916307e2129498983746e4a6b42978b4e06fc02490c100720a5c03b4bff9db62ec64028baf8eca1e849e28358975b54c40b54a1798aa10dc6294985992234fa4c1ca17130626125d5c0631916349c1448d3097173e641f24b5b8022005407449838772260a5a9c03f1f01285e1de8982930300ec7c0491784aa089a47fc6bb0dd523f6135933291db02bc910489181be219625a88578d32123424793c306151fee312908306ad1fe617294f3279d1fb60c185252ae2122400e93be8f6354c47a847af9fc23b723d6c03700f11dee24c84971cfd1dc636082211dbe50fc0858699034613c23b1c64f1f451cfe50b92188e7b50ac567473b8ab240c239cc55920be14ea391c37b1cc21d8c1cb4719a86a2e1a382d1510e0a183c3018b8a8e0b45443828b968e2311ac9ce94548e1b15ac7ea47058b7245449fa4701803209da37ec4251f111bde2da81be8c9704fc3f745f3802a003c10440578066015a1d8c3b1085d172632786e88ac312242468bd689cb041c17691ec89c70f2c25c44db85ca036c18544d984ca0d5a26bc5272b45082e22c820a88cf16bc1f185ea88b300f4019814888af0b949df43ed874610c21c2c0c11fd10c6e00b801301cd030e06080c311fd0c6618c8917017e290218cc0c1018623f2188ca0913f611bc4f042b190ae222a157c2af19be049c61142af8232047c60d42ad8aaa2d4a154cb5b16762dc2153c4b90a5d0926a59840718b9) (ReplayFast.packedGroup 6 0x27c25e83750db234746a48173014603ec66b871b2a120a643928e4f1bf60d543a241599d1e501427a86d71ada359436c80871ade1b141978b4d001503b62ca819301d603b4690811919d903b62ca819309ea065407584bd01da054c18c837d1a1503b62b18d0b19c20aac053815906fe03b22b1c0bf01822892155cd1b19c21b6429b8d1d1a2a481c7538ea5084634141f382ab0b9e179c38f8d008397288c43d857d013e12f41ba837106da072c2b7922d0b2a064c0ca9577280a223c05f888701d633b46858ce11a3646d41bd81530c92445c2b1488f919622940a98d651ff6227a0e5c56f144621ec04f837106da48b42ca81a703260654abb94051d1e29ac4478a331d7e054c5278d65219a072a46ac60b126d221e2448e85096522060d3950c90f70dd41b8909110f60dc429191ad013e0dd41b688d51212220c44088611b8244ac1da83bd275e221a484c9091b6206a475f8d8f869e29a2484c34f149923561a088d50686206246ad195068623244518de305ba054c3c5874329b121ee291809f06ea0dc41b68a2310f6242406283431b1e1af42b686eb06f20d0446488d51145363e4738af727722dca484c341232921ee43d8a4d069e220243dd1ad1b1e206448480c10d7a15b4375838d10f537063688fe69b1f36c46c786d3069e41dc4414db1a2b228c26c7ca6927722232511c37506e2424246acde305ba054ca9d878a8bf30b740a983590a7648941bc855320d9027e04f94ed0332159c1b885f90a4e4c7443086c5218e0884a9348199032235406080bf1499206645d885b018a22322fcd2db013d072e5118a32813f027c24e81cb0d8a1a3c2488371263a149484384b30f6203741d1916906e24964abd83d4813f072c36286c10d4a1a3c1b68fb906e20a048d691430d9a363c9309259045e1eec3fa8777100a1cc46d887f70dba154c078814f0bf237042888343035e3eec19d91a1072e206404f4dc18fea1cc4ab581af1e8117e61b8836d06ea450c36691ad0bf24974ab545f986e249641ba957b1b8217e41a189029b8348dc4804db186e20db48a1942b117e17e4abd8a969b1f0dc40e586c50e7d306e2488c1a839712440e58c1b8aea152a52cd25d120d260e51883411145256e9ea8a728df302e48a041cb8aea072a2c0c37d0d9a1fa43fb87430cfe53621d4c1af2a610b56a6f94d8839712440e5837506da06648638a790a9213dc1d484f109f2105c7dc83710b023f8c57891770d2e02d40c192211836066c039922f064a179c1108f1912a61be416a846912b61c0c82281af11e1256e917895a8df30db40cc819b064a088434b8c1b14b213e47dc83710df20dc44a9836d06ea3ee431d8af1092229e405a8183244201cc4c1846905ab19a422a82d52a720a824c1d1ad12b70cfc1a691a1120d1be631d8af109f2053c4308a071e32254c292863f235a1eec3f487b50e861be4334819b08d20d8c2c182d90db20d644c146f9a4560d0c4ad458189f212442a4836d0332053c7dc837124ce16b427082d90322066c23b83250bce0884a5a86692b26218450382d512a648bc13282950a4a1b3437c85810fd21d0c1ae8983929225fa2c0c3d1130635fc36c8581080a36024c1c6cd13061b6467d49839c0209046d846f987a21be44c184051c1a09046e046f99c82363c2c08e3c839712442a4837506da066427b83a909e23ee41b881652966499c86385ad09c20bdc00890611d2e01e40e5943d2b260124150863b245e0ad48a1927f0e7e287c366846f0df155ae5108a91146255467b887dea9670db40cc90c71f7212447f18af102ca152427b83a92ad652cc1b8922f260e45a491b87e70fea1f0c3c98c72a96712442a4837506da066427b83a902ca431cab58fb91fc62bc427884f9082e0dc406b955124b21cfc8b482cf1aaa19c433587b508d218ec2c48703296555c61bd955caaa312447f1837101ae55442a4556b907e1694a4a95390b89554620b836d1f720dc48a19259143e025c31f8703152e19d29fcc60f27f145a61b8926122d24c72aa5cd550f6a1a841dc846b0a1e51c42c48175217954c635190aaaa2b06bc855522ba4562a3aa89cca121234244a89834f120d544e1a09090a9fb26d4a7bc33f14f9252e1a1894aa9a72df45bf92b9170d52d6248854901e206647ff83a9296a40f48868201030552d6248854901e206641ed8ffea96729b40d78900803b0074197547788e619c287cd0f922f951561da93aea7eb503c9fa8a0ca81f0d0ca20540d86862a629ffc56709dd4fd619d8a30a7c312442b9915d0d7a06642785177803a0caa8b4d13522d1296689a837114b24c748b4c5250aea13ba52cc375226a0dc49fa93cf10c20dc41ba913527ea4f3c24893ff096620dc9f08a590f620f6c8b4822122ed4ffe1b88375226a4fd43628c2f22ee08842ba90c6a2ef44d49e786c509220cac178949922ee138c851803104bd4fd6362849114f20bbc77183e7065630bc9f0c83709221b1485284f30152296293fc9d324fd4f3e8b19086a78b2e0c0d7893689df1244078819909dd4ebe0fb85cca73b437c2a450898952422466f538786e250b29c0c74324d94dae8448300a68f11ac87b4fb98ae63ee48ae5339a9da159c999c1910b2d4cc62d385c72032430a617c4df033203c254bca97185d46ce8d98a7aa653465c976c83d24d9))))) (q (q (q (ReplayFast.packedGroup 6 0xdb4053944106da029c05f8371110a0c62053c0bf001a027c053834124b6221446440a79106002c00680a7017e1c7c1988ab5110a4f5205fc0a70016003404f888306e20db42fc80bf10fa2d745919343260e254c0a9809704422de4a1f8379110d1c7e0d786d30e3d17e618c83411192234c45d81532b96120c99487290f3e1d0c2fc4887877a528c7e384a690fb02fc19f80a7001a027c443925b163e269c04b8b65077a143c305908910fa2dba443c883035e02fc36980a70e3f1a8c3d740bf867e0034005809f06da2b8456e8ad712fe025c57383bd1811029e351800d06ea027c441837106da02ec06280bf014e206438f82dd0da600341b8845f285a042c110832506f23e3a05fc8830016003405d80c5017e221c0d786a306ea027c2e7837106da0a042449087037a232445186d105ba054c98e833f05fe218400e8d4b012e088414a88db1a9a353c3f285a124f9221e591908711a5220e1b88375001a220c483833f0d82424447a8097044224b430589372b6e07d4aad4885891229e4395488386e20dd4006890706ea003492e487d83b656da006c34300191cae24490870a4a42948b180c3874212ca006c34f11d2002c04f837101861a741b6800d10fa220c44286d3035e1eba006c37106da00344a4836d06e254ac1b68371012e183c515400d86e20034a9a837124b2025c19d860f143100363f6809f06e200341a688fa801b002c1b8934111d2027c0618153110e378c521800d0e5611c452588a52a21221e1b887950e66465c44348e986e20dd447447ed8912421c06e90a50a4a12cc1d087ed07cd030e1b8834306ea002c47c9341018623a61a688e906ea0dc430189030c1e025c48040c380160dc41a180c3035e221a452c57921a1030e04f8371068622941a680c302a623ea061c34d013e0dc41a180c311f7243c4a840c3869a23e41a18371018625343078603148a025c52340c38686002c1b880c3110f254c307860314da025c53740c391f6030c24188f900160dc41a18a0d0e72154c4438983032a255ca1f822129cd221e1b68375013e23ec484810b069a0d0c05d83710286257c1c6860f0c06221a4afc6c51aa650fc375839112be09546a840c3890623ec36288f906e2002c1a1837501861ce49718a0d0aa628461c686ea941b4d648e9930093070d344a9922909061ce44af8957832a55da00ec16b016e005c00e490f8c1e180c531809714c9078e39b81e2921348640cd83628397186c4ab40c39486030c442400d949e0df400681ca91f70cec1b883430c1e28641b89259012e54ca00ec6c5243206640ce9423033600741f348f981760dc41a188f9210e183c90a48f9891212e4a7183cf11f2127422f48f98912060c866903d1056158c0ce88cb87ce508a26cc6531e461364ac948a581762294843836d06e24562452c8a506da0dc404f8343144e289446583b52545232e1b8836d0c1e473c9d78948916311c48d048a586da0dc41ba800b017613e440988a506862892452c511121e031451448818ab2072a22fd31d210e4982006ca430ab22902005c09f06ea0dc41b6800b001a117c440833b0176424c8d684f90f522b7c1988a9114d2241c44fc1532aa1223e59b80c512752206006845f001613e43d4809f06ea0dc44478331152229a448381530fbe1dac3b68731101a1b64440917c911f0cec006488794fe2a1c04b895e90f707dc16785cd292a3f2c33881599f5e3bba053ca3102b22442006c371001a0db41ba809f0016029c27c87a922860df44438553111e0d0c4868ab102a621ec936488f942a23e40e58a20910f13e43d48adf0b2a069c44380bb2126223c07680c524c1223e05d9093144214545084887910e285447c8a210d3a1eba443c31501da054c9768edc8f531af42b686eb032a339a16ac7a90f4e1db440582d490f71dac3b687a7101a48d429d484986f60aaa3a2c56f2bbd1c9653c801a8e3f054c58f80c514d1003626b800c8db329a476e8906801b002c27c8371001a1c942b69224801b0dc41ba809f0016117c36c837d0e3e20643a28553212200345ff815300191d1600584f90e491c7e22f837106ea027c00586d909f21c7c2a987258b2a044c0ca95e28e3f0df43a2871f1092146439288fa8e3f29a4483888d03521c7a3a2c343068222ec42d88c902a6120c86a926c8db31b1427c84891daa424c05d80e7015213c42a986d90e8a1a8c1a183411192216c0a985808e8b0df43a2888d109321240e588828e8b4244392c1a91b1e1c7e1be81531dba1ca4732874305a91b6685492248c93005c00980ee8ac71a5c34a81110171117e1b8836d09ae0c668ac898285630f9c88542ab82a6120c14fd0d52ab9072e0a98bfe8017135c0054159818a2b5a07dc331120d03b694988f8814f5034506408b80ba14dc22f808a814707ac0fa801a808f3abcaeb400b86ea0dc443d800b2126568476a80e70152065c443400b8ade002a006c31911620314441400b86e20dd407581cb144621ec04f84bd06da48b42c9859503260654076815900ba002c69d8cc9008e029cab1950905320a7c7d78e9b1c4a379c6d98e1703820032005c36d10f6072c916859306ea16540c9819506e2027c51180ed02b23a3ca0284f501d61b5c043830d0d8a0cbc5a6800b0146394c68d817319aa542414c8e4d0c6237e431082b08147) (q (ReplayFast.packedGroup 6 0x42423b1c37506e24a3a013c37506e2241c1b689110da61a8c36a8375125a009c49b87630db317ec49844c38a0612142aa8f26804f0dd4496802706ea24a41b8890706da244416e86d30016248436c84c312621ad464a46d9920e1a8c23887bc89871db41ba800b12420db4488892906e2241c35186d30f762014630893b07be1f8401382dd0faa11c482284c31d950f7e1b88375120e0db448882dd0b3a168449984d90ca618cc1ef890c897f009c1ba892906e2241c1b6891105ba1b4c351800b1242245436c892d0f761ed44028c61127621f449b846f2b7e3b2c2a984bf0986325473b89310b42433c329893290fb0dd4005892106da24441b889070d461b4c3dd880518c224ec2fd928112611ef682284bf1d951b661ba8371120e0db448882dd0da61a8c00589210db224c435a87bd0eda21f42ce85a71cee121449190dd029e0664a5194f106f2548c48648838a06411243ec37506e2241cabd924c8f7b0dd41b689110da60dc448386a30da91ca61788f48804f1ca4013476386ea0dc4483924d06ea24a41b689110016248416792810ce224ec23485030d620df4887472986ea24a41b689110da60dc448386a3001624843f48e650e5224dc1c986df0e5b4a0449d472986ea1c7e74586d986ea0a8e1b8890700df025c926402786ea24a41b8890706da244416e86d30d46002c4908931067e0e4c47a850300de248c24285551db23c9c3cd859d0b3e1edc496928903ee009a037c375125206c442d82a300de17ec496406f801601ba151c48b06ea002c49089290a060db44888371120e24542fd892d03ee1b6415185490a9e154c0a79289233a528a36cc4b90b9617e606e90ea8547105c0fb836d06ea24443698371120e1a8c1da87ff126e0b3c3388fcb2095027e2da81d880df0f24ad993dc804f211448a400b86ea0dc4006802700de0a8c005891d06624244385890c80170db41ba800d05462444369800b1252027c491806f0d46120c3f0878f0bf24bcc49645f986ea0034151806f0bf200341ba800b054624a404f89230b9a0ed460445f983ee4932151c00b001a027c037802706da0a8c5708b5d02a60d0498388d30d8a1c2c5919343018a17e43b3876b0f1e1cc43d384a71fa23ed41da843900c6105c2298b028bf3054ca51926d06f20e4c5c386eb1dba154c9c1872888bf1cc43c98edd1bc6069c27c81468547003404f806f08be47fc151850f013e0db4006845f15ba1b4c0138b6900de03142fd947128aa2d9222fc5f900de0a8c0d7800d06da054c22f878d0f6a0cc454c86c50a1e405436c838d2369117e151806f018a117a2fcc06f06820db404f800d00de06bc15180c51e821cb43c787290f3e1d0c19885f906f21c7c39e87631bc64d6483d84f90aa64b74473476395ba4ca45b9471f86da027c006806f035e0a8c0628f410e661cb43c787290e8617e41bc87bd0d7a1bac2a9850f260117e6a518add08bf143c6f142a3801a027c03786a306da0a8c58f8ad70da2054c22f8f71294514f635785591d89117e1b6800d06f251e4abb8b36854717e40068375013e01bc013837106da1c7c29e83410546054c18a42a3891206bc22f80bb26520cc4567889d0d7a149406784b302d63a0c27981931d460a8a29ec71f035e002c0068375013e01bc013836d0e1606f400e83411192237c0a9853d0176204c037800d097a0bfc6a581f70e9f17ec8c5453d82a6572c994872911ce1d0c29e94a28e3f01bc013800d06e20db419883190e162a6236cc1af260240542a986eb15ed17e601383710bf2218438592588bf300349c34587803a158a053c2cf03ee3f2c053457f8b3e155e1de8da686b306ac2898ebe8597054cab842b98d3e4a62151cd57184e0ffc6ac406f813e0dc41ba800d06da241c5348a3102a601bc1518027001a0dc4542809f00160dd41b68a31120e29cc0d78a6902a601bc15c8a8f0596035c40292b915220d6429ec3792aed0d66006837106da0dd404f800b00de0ae45478027150a28c44838a73035e29a40a982cb01ae201495c8a910f6a161c23487770b460e5c15a866f0c7614f451e95771232018ca9e838d14410b2e5348a7305962ebc3bb87b5100a0e5c2c382b508d219bc31d864f288e2a42165c37906fa1d8c54842b9920e29cc0d782b90f6a11c42c342b99462241c534815305471e8429d8677253101be1b8800d004e01bc048d32d151d01be1b8800b0aa6003404f8a6914e6156454886bd0dd60de41ba8907035e009c542806f0eee0e5c15a86e70c76155c1b68a3102a61b44410881f0502197c32780d70b460ae411780a7245e1fd48388731054634e4048874e857309344ae40a786ea07dc9d78671292a0562037c37106da28c41ba890702a61d941ac86792531009e006800b013e0dc41b686c11106029c5398a69146206bc0a9857f0aa6155c2ac8a910dd6434437383790c76194c06b802711160e5c33c94730eed009e1b88a8f06da28c40a986d1035e208440f828128260b2c15c80970e1e48bc53e87090fea1ebc3818731083a34e4013806e8aff0dc4006836d014e28c4441809f14d2054c0058a7306ea15fc2fc888d175e1ed428e93008bf329a40a98a73035e17e45269341141917e684388850176288436c883d2ae115fe518837906fa55dc54840bf8906054c369811b1fd215fc3d740a7801a) (ReplayFast.packedGroup 6 0x43f252fca5f193d325e1a189089867182c5794a618bd217846a5804f1a0a08841f2821f00361254a448d1d221229843078615246129866828d1d22120f942f085e91a96013c10f801b092a52245308a7d0442341468e9109246d29861f285e10bd2352c0278221043e006c24a948927f2182c786466d8cda2e4c3058ba294bf30cc0ba816f192d242652f890914c1352e6828d1d221226ca6a2c74d29dd34864a8800b07c926ceaaf860f229a186c4d94d1d87420f9c38980351a0a0e8468a85e907ca12242928d1d019e3b8c00d4d1d9026345688683d69a0b00cc12980549a030fccae64ceda8be03149b54ce79c920fe4728431d863a042c5ff913880bb017478a45438a864e3a670c93b1246157c4904cc982a64ed233ac63f0ce9324e36284f322161a642634c9185760b1c5044c278d3e1a8459546ad8d561ab260dce630971131e5a68180898b131c26484c51c3d131e71084c71c59259e4b3833b066e267a4b3c967069a2ab260cc6c305ca0ca25ffc69b175f126424b801a95f32be455e896d869a25b257cc33b066e26d2543cacd06f62bca53aca75066e0d344864a7591d60cec47a4a6b875e53ca37cc6950df126166488985192610ec6a24a4f89fe14444cb4a4b959a0cdc4e14a4193860b0c4a24a3382623c3a515c2452279289e057915a944b166c0cb8592944712bc7484a198dd606542ca4a15a2b6575c2e54a0d91ca0d0454749f38d9a1b4c57b49838a620af24afc11f023230624abccdb024e30824a8c2d10cd525360b48949893202e2487caf9077a2c12484ca750abe294a2edc5db16f524062d985b522c523a675993671fc523561af872e912b00c4ac4488782ca306a3dec31f04591e8e24884f08ec713f45aa47538ea61d8c44e84ff11291d8e280851915591d4e4498aa10a1a2aa2396cf091e091c7e23983de84e709cca8344c18982131469b46238d261a5c2f643df88a244dc2274219890a03ee0a98c8280df0b3c335402786ea0864498806f125a188c07d8915004e2474005892109fa0ef438f85a112663764326842507be248c9bf87668e3f0dd4037892d004e24741de800b124213f410c89310c4612041b8890706da244416e86d31b4e1ac4396421986ea01bc496800b04322482151d10d053619c2037c3750016248403786b5054624c2311c3750016248403786b512621c7c49b406f86ea009c48e800b124213f4240836d12221b4c311907506ea009c48e8371120e0ef4037892c8c470dd4013891d001624842408371120e0db448882dd0da61a8c4988c95125a27cc26cc4fd266d086635a8027123a12041b8890706da244416e86d3192903ee1ba8027123a002c490836d12221b4c1b889070d46273a013c37501f6009c1b88219096614a4848421986ea03ec26c89370f7a0dc4483836d1222002c490848b091a1d8c9d7892d0432188c36c4219922a248c16e86d30d4624cc10c87e88c4710a46ec44d986ea136474543df86da0dd44888371120e16841ef89331276564c1be953e89b30dd41b88907067e23d404b88e881f70dd41b8890701f6493210cc4850f3e42342a9855f127643448e5893081f70dd41b689110da60dc448386a30fd20dd400589210c46121410c8371120e0db448882dd0da61a8c3a180fb0b3a16b437a86b5126103ee1ba87bd0c4614d47a180fb121a002c490848504320dc4483836d12220b74369863704ca09c41ab837d12761afc26c89310ea61ad464a892c8ea70f1c1e7948a81f70dd41b880fa8c470dc41ba80271246188c85990908c470dd4491848b0432009c1b6891106e2241c0058921017600fc198890d0f46188c3a98cdf2122076c06794990746530c414c1830fab09c42da951e8f470de41be893b0eff1afc2b486ea8c471d0c732848b2946053c4ef91451276154c3588ec484330dd41b8890724ba0dd449987a306e2241c1b6891105ba1b4c351800b1242086424683a32932188a10cc37512661e8c1b8890706da244416e86d30d46002c49082190c47248c242862312761ac473b462386ea1ef448a87a3083a0dc40058921090a1dfc311863b120e1a8c35f87d50dcd1dfe1b88375120e0db448886d30d4620a210cc77f09560dd449987bd004e08642b4949c84330dd43de891506da24441b889070016248449d86b1043224c404b83d5125a428cadb88d48eff0dd449983710efe42423eac5531cf91e8e2d085a3125a025c498477f86ea1ef448a83b5004e0dc4483836d12220b7436986a30016248444388fb12621ad42d18219120211fc24586f50faa248c3bf87a3211a10742a992830879240635f8887096a1a6c8b185ab1ed508662d182dd12760df43238e790ff61b7420e880512461d94245821924d923ee11088f98d86041c19548878d320bbc90f47bd804e0dc41ba90910a52241c19f88f5066224343de892d110a24dc47c8933110e088436185ad08b6240425984bb0d32123447d916292030f2c1e18183003623ee051827103b123e61ba802706e24244483833f11ea14a4442893706622434219861d11d20884754901d096612ec34a8699091a123c8b1931701460a640ec48e98bfe24c2443c5f712612216167947690fb10947d547bd804e0dd41b88907067e424447a852903ee12feabc86951089009e1ba8371097e009cad9876303ee211488d85a922c6))) (q (q (ReplayFast.packedGroup 6 0x1fac2958223020e3064105819509b6492aad0c6c31e595666284852110cd4036acc95a114f6132c2a9863b0ca255d460b900d100956864aa82e50d8629ecad0956901be14a49618ff309764f042478f6b2be954460729510ab4325542ef95a10a5e566453d863b09964344aba86a70d9a0b94361869d020e0ca41bc8f7eab43132cab481072b4156b6ad384b509660f0c8b155a7891a398c8b183cb0975487e2d886950b5e487a8baca8d22e9568eaba861b0c1e2ce44d44981889e260422855a1837240be8178146ab13068c1b15569899655a22efc4cb12aa0b94acc95890446177c263956902163ff406d84db00665392accc955099629ecac6c37112a1562626584572ad155d630d957492ab132c1a683430c1e255206ac1b501aa050aabac60f136d55ae5b88e42aad30d341a7860f10d5178634a85e109ed558e0ca8328aa7706e40a552c59daa4b12a95c5e702263c0a546d5690969132e2658f9915194f0696c8197101d4b161ea8f92a5171a542749436a3a7299c25c4f9984421b0c085955b287e013c12f8195007a050a265c4cb151b4a2c531c2210fd71b0ca9f44cb868629ec53687eb1f3256b426584f909fe4f0496244cb94f629b41a18f992ac656b411084cb0fd62a343078a62951b54ec1108a8d0ad6474a9e0c2210d864e24a954a6d84421b0c32893c08fd7088436187eb2a7e4a2a3f5c3432a763e641bc95632b5a1fac3078a6c8fd7156c3f555638c1e29fa945c60f2515557e20b872e905b036441654f1891653c2aaec04f04bd54fe1728f2caa770884a9ac10706493e6611086c327123e62a99c1b3052129ee3078a7a9f330b94a398f98899b02ac0b544cb890a1b0c266855f0d2e132aa98c3dd01e6134a600c55f180154ae2b092c3096603748a08bd72a3f0e84a1b507d8d9a49a2798c6d30b4241f2265c6a70d8650dc2f683dd0c76132c7988c168b7712042dd551181a6006a1c2c481070954363618221271251cc3fc44cd8abe1214193832b06f203cc266538985e24e22a84c37328a953ce0af8948a9e3428c7b0523d8ab61a7491e4a5586862952a6fcbaf0ff148f63dd923c972b1b343678b9494f7185453d4ae58d9e2b9253dc9b30e0a1b0c1108343069e29ec46c82e528e6115c19581031f334504a1b8f9917ad52d61a788d6a9670df4a4ec55b204d4dae24080c526d61292a45c21d03da097aa39c1f909b551561a18a76a37b23b48de544789264f4a687c0ab01d12ec61c18d0f0ab2054c5d848918a522242958c473256134c62448d30a883148c7c94d318a4634c23d1c5670f45504e20b8f9ea81b154c97254098ab21fda859c0df21654fe6aa494d498e3099463853f184d63af2197d06104f9001617681a1033a00141974767835e08fe034823e851f16843b387690f821d2c3e785c1051e10e431453dd8f92422a3e6c26b0f99434e0a9848521a53af620e848502a63af429f53af8ae227329d0c531106d4e1eafa830aa707193c33450d3a1a6422a875c4170a9d3a3e8758e8ea22f194c2d68efb0d76445a9bfc6570dd14d9e07280d326b312249e953439cc612d2916c48b13be15a49164d9781be3fca608c0b9181f138c00d4a17a2f252624c2c19d1f9910ee6c68d971b2910d64c2811f142e304421a843b181d4ca60cd92f38ae21baa416c82d02694bb615e872ea5c7194c13d4085810a1baa96ec19f09ed3f76389825e8ac31a542b04d3d9fba036429481bb0976166c2ca803b089a067469e529380d232c2941c4f928e149f62d99248a1ab435431b525d85da0e241b1493f835e1ed449f52358ad23f8a918c56913be50242a646ef8c9e109437746fd8c9e1094a8c86fca42b1afc78252078c9e3d3c373869123a7066c2a551cf829e1532508c6bf1421472e248870ca36b193c2b48ea91e9e467634891958336277a8b4c2e30b4209ac3fd51598ad23d628a6c69705d244f613b95009f8f3f1c03b513788e6166c48c8f2b07be3f1e009843082ff16b40bf4ceb82a633ac7e3955ca23b1fa43fa92a30f3e1ee41da8538a22f3d6c0bf50fd84d6395a875d519271e5582747cf891d1e5402001c64f000618c40d1868f0b913c8e35f8f2321c3068c37350d5a71e1a6a330c66108793ef67de80bb034e018c0c75077802a4e82836cb1320e941762d686530c713c9e82e86911e4d417621285a70c6e0d9c7f74fe983463f8a7e8c3670a9d3eee1e790e109713e3e03f90b1006e12e27b8c07f216200e40244f2786de169c79382969e8310940cd854c9e4f06fc1e6827506ca2ffa78acf550d353c162b48a189ddf149441b4ea98ad21b9a753d3011d9a40b274dc1ed278616cc5ff4e8f8b6610a2745c653219d39ee2b485949c9f1aec47f86e706f218ec1ab86258d121892720c6d11cf538f61e184b29817088c9f84a17942e302a712c52f0111383624090589c03120c1c24dc18a6a10a26d9c699097134f682e818e9a6f1b443f044c5898a34f22ddc5bb20e9249e4938d369b63199c1304243848630ea6c7c4c51a7535be0a993349acb35943038613171935964da85fb13791dce34b86930d321dcc2f84d59aac218da6abc3c92239238e20b88e29aa705a41bb4d5182823ba425d4d4f815a12bc53341c78b56071c2e34d4b871a55da690c3890b9134761b0919294c329842f395bd14c2179c6904c9f8a4e) (ReplayFast.packedGroup 6 0x51220c0c7f110da041c10587f104a6208c0c089e90b8a4d5411383251dd24bca0c0c52b02162c5c4f482ef0b8a171c0208181074250ec11394fa93d31a5c4fb43078b9a171c1e7882a84a7082c6fc92570e4e325c086820b1bf202c412987f1060e34740de89e903f603ac4448da58ffa3362444c603068622224f4c20b0162094c3f883071bf206f439389e9264217342e38f650d2a548c0d1819b00a6152c10d88bd1b4937e612987f110db0d3c4364ddb905657d42e24d3f80ae43942e6486d8c36180c4364d1d8792407cabc49f78d1e504a4f4c30704a61fc410589e924ae1c9c4fb8111192f006c4158a03878a17124fbc72724ae29ec6498e830b8927a610589e9022220fc43089ef9cfe16a40c649e98d8a29ec2e283c5079a060ca09483f8b9a0f1441f430784a61fc410580b10a6614c40c283c91aae17342e283e7007a0c1c41589ab8222476c136c6c51ead094e10589ab1e0614ac94583c5079a060c69f92570036040c4f4826d0292051c1298191082202e2136c9e913de3a24338820b25160f341e28d3f24ae006c08189e913de094c1928e8901623c0c0c19547231e289c0fb89ab0a561fc47b28b13088e153c0d1838704ee52bc32e8c971c9239346ed8e0f1bf209b472949ef84164a2c1e68f03078a34fc4d5852b24ae006c081814b13de19c40ca952493df34fc10589e913563c0c295928b079a0f1492b801b0206052c3f88f650162060caa3918f144e2c4c22381970a9e325c6d249e984164a2c1e683c51a7e495c00d810313563c0c29587f10b8e1a3ca91938925e609544f48195028d27a67e58f03017619c41bc8b130a56113468e82a1196e180c4fb8a0313d2408c4f752f3832a052a69fc20b25160f141e687f113563c0c29580b1020e060c97994b51a7e033473f4d3fa96a3c0c69f9495205e54ae1139509832a0c92979c5c7107e1a5434792f2a96b3c4c0a454138656071c113528b9356082c781852b0b9a171434b868f25164d44415938902063414ab1814aa5171fc410585c50d1e1a5c34a928b10564bce0818c86a51726ac10585cd1e0614ac08384589e0706141e48d570b8a16ac8b149ab841626ac6f8c525042d26ae10587f1021626ac53d85c5078a0f346f8925707ce324a6f8c183162e082a53dc5a9056126ae10587f114f60f141e681831be2495c00d8363092a26aa6f8c20b14f60f141e681830fe22c5e9f28ae3838e4efa53dc10b0d8a1fc410585c50d2a1a5c2d4832913570f9c0d1943a9183186c30189aa8fe3082c3619253221a169402088c114f6230410580b124a64434571831d008230c44118eaf0ff2218218ec0410b4a1b0c53d80410b4a1b0c9aa83d30a560e848798d050fe20c740a44ae39182082c929910d0082169436180b107920f142958b132606060c5eb82231a0a2ffc2bd903d2272235c0de87eb1b32186c47748d78416494c8868041078a1b0c2d288c12606088c00d8183079214ac68280ad17fe44e40a448c18416494c88680410b4a230446b820b24a644340208ae3030a3efc0c1958895c7042c7cc820b1182494c886804126aa0f4c41183e31e0650ec0d18ffd001a081253dc18514ef4c0c111904e91af235c0c284892919235e1e988230a66420ca9584669183494c8868041078a060c2d286c3207a513c02c928b065522de75b80ac8d4f1afc1c692f28417183c1058603296a183c10586030d4e568c45b8b271122515245bc20b116e183c53d8f230c062e2436788c1168a142435383eb09020d0c53b837106d627f4571827b04d641d41dc83f3080a2c142398df09183352c45bc8b70c1e082c30194b4916f183c46b86a72b46082c448860328a9146628c8b170a1a22da28cc51909fe23028d1c48125e92e3e1be923e96bf0f04a3848d78c062d7c105860f14f61a9cad18b452a122c9c2408515171e1b341a1834f14ee235c1b8947323464de45824b5f8c062d7c105860f2a112d7e3018b5ea58310749604b5f8416183c3538a7b0d3a2e3c4958b270d9a14541a18a7706e227f4add8b0507724a8c94f941316bd56ee9e085272969468e239871f254e108c03b91a2a54f197496951a58c1e4692353c20b0c1e180ca84860f04164694353860f0416180c49546a78d4e183c9534f379e6e2e22953ca7b1e461afc105869d0c06146c5c4834314ee0dac57181af0d9e46849539084a7e7031482c4f238c9e3c8a97cd045080a41d25baceb7289d1a9e30186a691033efc85284eb07cd1a9e307820b0d4e2b8c1a1836b14ed1a9e307820b171e1a9c5ba834f06fa235c44086cb28aa0dcc49581af204e177497c48818c1e082c5c78b75069e235c1be86a7164e4fcc1a18a7706e624ac0d78881204e31d45af855321922d12900c343240147461c98584a10b1b4c855908523a156d600c80130411346e0cc832486930d2468d4ae58da62b925abc48909ed176e2ed8b56ab47082c538558d8b6a18caab4c1431dd212e2a21ce630d350d2645e834912114d8e3268668a497122c34d509b806212e2827ce6329194036a21880493171b342ad869d0fd21fd43cb87930902426c8814955931614144c647eb9d22307445e45df85da3cb2265c013209d082e26586c314f61a742ef8955201a082cab480df06e23fcc1b58f5d25025634aba8adf2b4618ec9b1420b8996177c80689552ad2)) (q (ReplayFast.packedGroup 6 0x12242918ed5038e12cc2d283c729190d260ac8349038d177e09e8592869318541a6820b0b4a17141da86c30bbe171c0f982e504062ffc0ac89a5138a264c241834909461e2c732818d133a0dac600897c923f3ba40a647eb8abe3ae22efc15909d30d0c8d543498c2a14544c9402182b200840e343478b5216aca88431d86862a0a0e3c61b0c2a180c4dd41b7949e25520c0d3891cfd008610585a5036e52542e28021013306140e340218bbe082c2d285c5030214ac18e8d3f00420e8475040218bbe14ac589820b036e0c7469f85a50b8e08040ac957d235652540c086c3061a006c0c1948d015a2ffc05980b70af602241a488bd1ada351c6338e51004202641a38ef6863b177c0db820b0b4a171c2e284e9078a0dd418e44e98bbe14ac10585a5036e171c10094950d8613a22efc00d036d13a600d81830e3906de10585df05ca06dc88681f30406398c81e41b78bbe0b940db84e9264214c40c0820b0b4a1b0c886805703e6080c5ff903d0af61d7c78395f501660dcc0de87eb18ce104c72848d79dda22269818223038e17122efc4e90416169436185df1dda222498144e9841613a42d2818d221913a62ef820b0b4a1b0c27490f31113088c9ca44e98bbe3bb47d8820b0b4a1b0c3af80412992523402c84e908211d7e929820a8bbf443410541c78b4a0f3c82741b7841644342d285c500821b0c46b81b7063a0dcc1028eed038d06de02081b7002e124c4fc41b78082060c1e9836303463efa0c0c47d02b3082c0db80a7041606040ac81b70bbe09b40c294951cc621b439ad163258509b62ef94950ebd06de0ac820b016206040db8889123e1cd44fb85df030a495c00d826d0ce1247e2ef92570ebf398c0c2875e911306dc16886708fe315ac2cb45df801e0f3c2ef8306838f071c98141b7841605640c28181016211cc0db92572a5227dc731818300361d7c1bb810d02c602e48b189028ebf1694a4641b7830211cc10580b108d205640c281b7137e1b3490083b50b8a17342ef86950b563ec4a8884b88bbf06142e286950d1e474a0dbc1850d86494c88685a5008229dc24485230e89056610580b102b221ec105818102b202c40db873513ee247c0fe807f0fe219c483485df11123e2ca638047070e1d7c19245df923e056410581810fe219c405881b720d21cd436288890bbe531a444c159041606043f88669016206dc32e47f1841602c40c08159036e1cd448f81fd00fe27dc92b8c310fe238947c594c71d5e011c17683871bb62224083832327ed22261928d05111138961058181016205640db8735123e07f403f95371863082c0fe89f720d2095c3f88c310b8a011c3af888993de38944444c318d2e1a3c415810d06551fc608987f0923f082c0ac85cd030202c40db87352a5a00d42e389f7008e42c44118e83282a1d7ca9189ef032a3364444475f8326041c0cc88770a5e544a39ad25728ee1c9c9538c971f9607ec136c377021a0e1ca9241b78d86494c2d2822118620f147d6930282b309b40ac875f0ce105660c0826d041602c41518735292a208c7ff866b02b2076c0ff8201036e0ed475794c3137e1b344c8800d2932460448f4159a92a17347e581589fff09b43afc29b030209b410580b105461cd4a4a82270b8e03e40cf89e88e6b082c41194950d86494c88685a52afa011c020873520320e848798d050ebe19c480f9499227221844f7c1b902851d7e3af820a854751dc23982a323860a6c7e542a388e60a8a136c20b1ffe476c00c80132a5a0814136836b298d09b610591db0b5217141da8fff030202c413689ef137e1b348e1846924031a7430d8603128623cc85f8986a3b7082c058818104da27bc7ff87351e7f1a5c34785ab044e3cfc4f451818c36180c284899a9fff06047efc2d128ed27be929910d008227bc00b83a513f31fe477649efa4a6443402085a50d864c0c39a818304464b4ca3b871f17fe193445c89f884db044c10580b1030209b47ef8fcb1ffe3d5c4f74fff9f961b14a6494129fbf470c3f8c6c508e6208c3f8858b1ffe0f9c7418fde84db1b148868fad07c6124c77684f705ca09b27d6d10d203e19c445c936324a601042d2873529ae3eb438f501f8b4a11cc411873507c650527abc5a7289d394e10d88bd19ab33546338d4729fe35b2726ccd51ada05c46cc4e0f8b8e136c51b4a6f8222321a532c5ab044e03e252bd12b0952440c05d894d280d294608383870649247e83a8483090229443458483090233b448f4a3793d2040c4154a2d869a211a38ec10306563414129c0ad02910606105825303021c744fbd25705ca07ec74385c7061616a4a88939e8fe3208c53d84f30b8a0e8439a471d8e3a1fc4481c6032401233e362918090ab21540d481af119d1c76105818124ae1fc45238903030a54a473191630306006c08180b9110213e438e89f6910306440a3471d8fe206041058903030a54a40c1825324ae398c00d810322c602e4440871d029e291c3018343146e29bc52b846b221e4cd41be8a65247228b2481c20b0302291c3f889f7041606043f882530162082c52389029bf30e842e24a4785ca551a4fbc34329cd240e36689028e6b171439a85c69207180c1a18a47146e240caa58a6e83031fc4436820b030206143f889f705ca037c7f98e7f03e6089c2478103162f549c05c49f78fe2) (ReplayFast.packedGroup 6 0x8450f46cb80423bda356c56f1a610036006802113161ab2364cca321c631442028c5a866b14942448e3d279d003600680210d5a494c8868185079e0cd475686c903f607cc731873510c51b260108947030a494c1e78021250202c488686c915760ddc98f9257103a398c39a800902c64fdc1b4808303463f5a364d253030a44342d286c11a9e424a19ac6cb0d5a003492983cf030a4434010833511d607cc36495111213398c0e848eb866a00848c34335927a0dac01086ad25021694006893d030a494c1e7931f2b9232f434e896d16da23ac19a89090f761ed439f928913a523ae356928116da1694006893d24a60ed465e80b10c36008434e88eb001a061492983cf263e443440e925722c6398c0c3c163030d24f63569281001a494c1da85a5197a4434058861b00421a7457889a103f60cec475c96b127a23ac85d8962934334fc356496da4a64c54ac146ad8d5a0dcc444490ba8d62012356c00d11121ab494089f70c1e186c34e90b3112217744b6957513324ecc4d046ad91124a044fb8021001a183c06f833b172a1a744858ab3157e146c0d79269210e2aaa006cc170d5a0034010861b0c2a27240fd8ef7867625c26edc33b20cd305e35680210c2a287a52bc6cf2a952726886800c8d5b003401086ad1317025cabe89468d5b003488686ad004249840fd861b12c91ab636586ac8d9344340f981fb24a601042d286c104161a6c24a95f48d5b1ab41b58021001a4a0488686ad03f6494c1da8af10d924cdc4b346c9801a4a045788021221a1ab40fd925300820ed42d286c113151ab63658ddb001a4a0405881810d5a376c0069281221a494c02085a50042450c8c389c9157618ec75686cd0042461c36483b50d3a295c72388230f7649bc402934f182d272692b910d24a601042d286c10a4e478c24983a10ade13b2356d257221a076c92980412502008477b8abb0c763ab401086ad076a450c8c3873f0d9a295c4e9846b13921a2c83a4a57a4ae0ed41e28c97263e058c08083692716295a77bd281221a076c9298041076a169401086c123c63c1c501908305b24584338846913931a748a189d30d9a0cec0768ced217e27226edc00d1a7f4a0458ac0b106ed2aee335916115752c1e17193f095773df42f74aa5975e2a560b2854e94cb09ac83a868720e1262e105907508fe1a6a006c0210c1e18549139281004200343078615244d0036365800c9207142428a8b14801b0034307888906762e5401086ad15562afc552848113162acc481836b152d240e6aa907525620ee454e400d8c2a183c0109227250200344814a4f87722c1a4b6c02112d9240e48189f78c1e00844eac33b069e225a19ecabb067a2362481c0210c1e240c19d8abe92071b2c010888906d60e3c01086150c1e2a5c913833b0042183c4ea8aa515722a544818ab30a4e4f041e88a9d0772385a481c6cd0c1e008434e8ca90d164be41b981af1215235e8a091bc9113183c436c021237513a68a085ec84171dcc1f194628303251c010c20b09d221b44fb8181063a13a41058d3f00421afc4444181841613a443689f703020084940890290db008410586bf1a7e13a443681c71113169444441818302082c27480210d7e54a477b818524ae060c6ed871d82063eb20c0c4e904161c740c088d705ca07cc1018e63207a071a46bc18109d2082c0e385a511ae525452748d7841613a40c081c70b4a1c7469f80210d7e235a0c0c71d09d2008435f820b25020614532818103e6089a532c02109d2082c0c292810e3a1afc7ff94950402398c0c1869b071a29927ffc20b00421c74a6492810d7e041ca09471d89d2082c2e683cf221a28dc2e344e989d2008435f820b0e3a0b940fd8a4706160dcc743803f01d202a47d6c38d06511d7e34a8569273a3aa238ec75f12060084353820b004213a43af8d3f0a560c7435f8ef703fa1c7441581032712548c68292f28e3b3bdc0fe92570d7e1c7464b8fad071a506c375471d85e21c727d6d06929213bde35f85c70d2e38961c695e89377116c4dd475f804213a410586bf044234fc6a3875e89d313a4353802089d321b427481c69c1f10a47bd486f815a03a2274c20b09d20b94010903d0b4a21b469f86bf0b8a14ac6a3910d1a0a016405680b30e3a02241a6886e9adb02cc19444e990da13a26a3c5a521e60e84981486d9a8e35b4010820b25021afc0f9822704060b946ed8017030221b26b6cd47041600849408e0f10d9351e0109281289129de24485a514ed2d3600d882b169934fe6a5802098631a5c6434c018ae6431a541c495119d29de53c8a4f813217124fbc1fb1fe63a1c4fb84b1097d25562e68955096527e673184b292ab123446ec48f1039056681892f680430d3c30a820b02b200841a189550c062a0c52388dc8c4f09acacb90d90c4d26fe2d28221137e43ca4e2c1830036040c06594f292ab008410586c3044243cc2d28955137f37e45eb49bb9bf220724aac615041600840ac834912aa180c1a788dc933b1b142d38fcb1f163d5cabd9257103a54e4afa83a505da35624aac021041626740fd815912a92676010820b133a27dc7f989a5819a20fa4cec159041600844aac349063b1854301831c869316941109083289e4ba2010c159038e0564010834912aa082c4c9c5a50d8622260c2888892fb398c39a49558416)))) (q (q (ReplayFast.packedGroup 6 0x16b4ae453f7889e4f461ed86c8a797169479f4c4b84f60762121c243080a10346314a5f8c9a37649fc943c91a319340bf46118cb217ba11aca5f046a1842455cc4907de312a1cdcabd121a2ad4566839b153122a645588d108da22a2990cadb174a2e4c4998aef26422daa9b1c8e50c16236a990c69f113d4406acc9362915711ac23888aa855b4c841564dc984aa45926cec04929863dea62bce55161e2cd498c8b82953b196c3194a9b95362a7261bcf550c65090e71c841318ad08e61219101186e08e46d642439b92090c6ce4c43807e21ba61dc6e50d8d08ee01f83d6846f30ec11b823b188530ee61d824b1b914ece1f583b2a73b2cc41dc8b0c96332c645a784fd16614e564998b3115de0aac5b5538b96624dc4a384c53802e004c0744c3f987e31643108c5299bb049c08f8cdca6c721c4285899ea6bb267c1f089bca6af4d3c3058b4716ca157c5cd534f96a22dbc2af8ba6855b0ab428e850311850ab6469850b16850aa615682a8873711c434f839aa66b1a5c1d940f581ea2af298ac1a10dd54be61dc936d083a4d72976c5ff13792b561358d3e93cf2b5413589e6a5d3247445d8b2303562f448f952bf91ce2e1c0d5893aa563230c5a181ab12414a461dc939a968309ac4f54b3b925a2b9c55e82ab16c9155e36785a10aad0aa65a08b850abe0aa2156cb3b055a0aa2945c6d320b149be1dc90bea493475c5d247a38d8a149c08587a296c320ac5b0511ba2360f24a7193170072306cad980768eff0e243bf522d891641c41d1854ea44f44d40c15217a07e1c92909c529245921160a9900e8bf3446c2fc8844a40307ec42190029b6736cc18551f7872253ba8edc7b9242524f606f893ca3a7446c1e495b30402306a7cec5251f252a860a98eba92871af49f78f8d0a4e2a847ce89428313203c0c48f36a3770bac17485cb232f0f1495f4feda6023fb48cb4a3f890a249227fc4ff147e141452151abab66569cabc51a5879255e49a695a69aa306144be491f8a5212ec8718d51123d461e501871f086206e48c0c56b25c944e62b490cea1c714a40dc814ca1b3551c0fd90b38d2e171a49ec3c9068e353c49e84b8a103280c73f883ea0e3122ca4f4fb383b63eca834c5a52b9128ee2358a3aa0630f1ca31502b81c20344415501fa4ae1c9c38f8a030036221c21848b7916e03a27ffc47116013f5e87383689f9b06840c985969f83168c4924fad83b63f72557c34f10950d1e42283472235262e557898a830f0bd40c34a7b8b4a29ea002c3870009359635194528bc31a3c2f04a7194e23592355c6ab23ed3d7e3589216960b1a4c5824c0b8b62302a79bc47308a9327e2b78c9e94470e945114a2b804628aa77bc0172941280e2d48a02984f1a746134d4f891a4f2a6a6c6d3205534fe36790708f5f1b4c3d74c258da23092698c6c52ab5258e0e4952e842b00a410a48098d9e4202346c69f0d191ec624887b08a33146440449258d464a42016c9630059233617293e48a2b1454a304853919a214c0d8892493cb00dc98b45158a2a2792550c5271f1a15b40cf94048a130cec28a850915412e2636086971712518a651c42b2b052c1634c8b04914f0ef41dd88a6982f1aec60b4c998d363c1c257939e95370ef454d4c5b8912424c76a80d327a501c603880428f53149c3d44c518a5e294a60bd1412885301e2d7924897130f8c2fa4b6d89224f4a58ec5090a2a2c725a2c5a10ff52bd634c93cb15e92ce62458b058ad23f344ef4af585d254442719462958f15a496a924495871234a884ac18c763f0252bc21f14ad2afe31f914a956f123473f4ab38ad23f2214ec29d00f52aae08a89dd091e12d2553c4850abe40aa52bc26f03b1294e35d8f048a231b3c70644ff8a2213fc5294a2f8cae3b4250dc69127a2398a2edcb390bb527f634a86970d1e02e44fbc1a11393067c37549b98af23d7a4d1c1670a9d22fe45f8ac6934315dc397416385ea0e2c0b183688c23184464c8c071a9925ee36986cf12f52266010833b069e22624a6c2f512992646131913b04c1261e10f90e892db0f046d349438346067c27a492b82a64d5a479c6870b81116622c820c91833a64826461b8d2a5262006c6150c36180c006802106762b0a3e6c2e30f99186e4b6837106e623044b689f7030a186c0fd952924ae518ca88830a8c37180c30d800d00422722460ca1b12da23044958a570c06186c006869d1322250c4798987134226e41dc86cf253e4a8c83a8417134612047cf899a9257230450d86030c1e003434e8b27125627f4582851507722e243678b05253e41d420b8f3709023e7c5a248c1801a286c517896d1182295e0fd85c70d2e3a1caa6952c9183180c30d800d13222304479898714ae26e2517c6030c1e2c9c4958b89160a295c8d24a1b9436003495393c10ae24b940dc8a2f0a5d286e19d89f70c06186c4b6800d00421a748338aa712de2b0439381fb1d0e495c36787e1192e0ed43c782eb2aa927de301860f001a00844e9c33b156d272619d896e9343103c20486030c3626e43679200931711cc1e4947708aa22e42e6490f8772243a3afc68f0ebd25b6301800d12d700844b1c3430676286a4a3c55325d924f62478e7e91d7154caaf489b817605f2365c33b11350036010861b0c2a0034365860f244e554c475493992722bd2475c615001a) (q (ReplayFast.packedGroup 6 0x6f401a905516ce22a46848d85198e27540ba885a93ab183c4ea50558332068482a451786d60e3c28b800d15e2323c715910d2c1e51aa715c00d08ea19543968be91c561fa472a8e65174e4874566560f86d600346478475071e0dc488695cd07a22c84ae48e551c29573618293668a2f145c7e5946b86d60e3ca358b130a562a5ca7fc3d11602572470b546b86d60dcc06f80e5037a14c44ee82bd00a653fa45fc3d12c011a761ed83e7075a323228bc5171f961c1228bc8bf060a02ec1b5838f06e61b0488685ad27f21a6c2488adf0d3a57340de886f0a6651ac01885168d3b2c0427c869c917f0dac647960f0c0622fab07d10d152d34d608c8d34ac1b238445688db255222eab03d60715a135e65d7854a98572cc459b9063165d257e1c88393185635ec1fa8d7892af257c4ab560b9bc236bc1438cc4ac13323c5788f212b4a1c0c5d253a586722b2a5c2d3a51709581e54f89e1222a2c326a0cd4115d558167118401189d379e589852b1c2e37346f34d4194022e745d08d411589580e5988b2f0c8e2cda92fce1b1bd237361de85d49683497c57b43fb9c4638ac1fd8c4e8bab2cc45a08ad68ba717542e98dcca66b1a6499a5601a6c638442028e1cabff07ec02455bb95ce2e6c55e89ff2b762caaafec7e728e241d43e184a0abf316cc380c701280957de2d99466ab3f51c4554559dab3a18fc3058b9aab3b31b45cb4e8dab3a567a632c6cd1d19317e632841307f2317a87ccb2321f22c7c2ac8b36abe717bc04182609a0313f45954b278c06183c59349d38c06183c4e94b3f967e340471c83f91c6957be21383b2a1f32c8c48e8b3721f22aa2af6c1532a7957a63058b509edb2b7c7b64e2d8a562c4c2bd87191c592a5e54b860f191d57361e884752bd25726ae495cd165557a670a8c571caa04f49e28d80a483183c2fd95c92481579e0348cc4a48333145858a0100d224c2790c00d191e3c828d1c7e12482468a9ffc52727fd579665491d6abc7413433655df82a624722d7c5af1d4a4caaaeec22d04bd557e3479466a73b281449990bf1619468e5988b0d23462d3a790cae7157a2e4c171955e9c4f109c6f2cbaf29312ee64f98c271e421f847b687c123362c8c59b8aa9163e2b5c5d8891c93cf385c4f38de695a757244edc5fb209a2e72489c6cd0da62ee44898ad300d2276a6edc3d108ea395470a8de513cf4e74ae495cd13cd2c0623a83d11bb6385c713860f149e11c458055cd87720ef458455c987760ef457d55bb9a822e4a3f1cad90fc627c2aafcae7195227fa6b3d55f13d52ca602494c31ab11a7634e87e10f1e183c30a8b2897cf1c642bd8be71ace34346658173124224ec91f89229db7353ca0d8a1697331494154c69d15be1eec30782a90c2a201454b8edb1731569e5aa8b37070a24eaad2d41f1efd40d647088a311ca21e481a88e6979b06f45e655a386722b3aaccc1a929f5562619c8accaafb0d3c6475575993653ea5e6c69f10a62f32ab1cba116fa156c5a5536387f20fcc70a48d991b24d8a365c339153d148630a86ca8a2f3494290906f0a2e2aa456b8c85163d557e5988ca915ad313670b840d1899236630a860f11b110d621a955baa6e2452610c00d071e51246478123824634ec08f8c4c8247048c0978c20aaab389c62683fb1c3d33760069448867b0e3c19e8c8f26c60abe4af82af19ba308219ec60f0c2a0cf215ec2bd2b053496626812b1b0d2f9699e8879114622744708be51a49553600688a3113a0b8c006808710f2228c46d88e12a8f1a7c654553795a22a7c6428afe985b00349b14b6796ce04ac08e8c2096cf348c08f8c2c85cf0b9ca31870116cd54be45f85fb152d41e683c884aa9b750f42d68dd90c9a536a44bc8db0676225aa89d4c328cd53fe1c782ad0a62086c043949ea9f70d3ca73c3391219532662683f51c3d528613b943d1f0708b47c18258a93f15ec45e8e2ca8d711d4299933d1152389aa30c2d32b49514e1698262a893238442d88c31192228c46d88ad21a621e2a1dcb7720b150d621395829eef28247bb88e496772cec5954f398da21b4c56e4b678d2e5014a31460996fe156c5a745dba26a006a154c2a90bb618245a48f3916cd176e15486090bb52a7613b8a9c8433247458f8ad715f6086458d541b884e526275fcb3511ca24dc5b78ebf15e53dde5878b35126e2e5c7bb8b50a2ff14648bf42ab966a2b3449b8b6f05562bcaa09d41f0fed501e56f947116362cdc48e8b1f154e2b5a96ec6930d32068c96e5405884618da9cac5f711b52d8e46f8b2f0a262df2594cb291bc62d8a700c93111be2cbc7008b68a6432c2c1098930a2ff2da46f18b2e95d31b4c5744f6d9eda2e6a1acc937166a2dbc57988e506b22e0a38cd4350e3245fc2aa8b54964328245d18af3159a2cd46a08ba6949f293c5944b0196420ee458052c58a46510478392c4a3bb148ca2083a12589475e4ff860b141141966198ae69edb24b45b28ae7113e2af2790cba51596475c9ca4c55a6422b2a276c4ed09ed1c5e72a8b0f08d62e0a276c13309d908d611a871684873a847b68243082a10242078c54915747747909064880f501445583f5080e3872a02ce15188e0fec708506fa0de145c290891c99ef16b467c4ce98c2e1c5c1fa8c9d000233dc0b88ce899f34784a23801a99ef33dc1fa8cf8a7f3) (ReplayFast.packedGroup 6 0x36cc07280df00a651041b5800d191e0dc41c783730176039406f89dd2b060e6c10a88d887370034227807f086a5122022c17f288244341b581b3001a323c1c78f5b112201141cd891390ae12e21cdc0e500a50116a20840711b208540cc8115034202cc00b8044842b048c2c88b66836705fc2be836b071e0dc41b985ad0a2e0e6c10a830903da07e41818c2d19ee3d6c54b850908661c049e183d700ee148408b8a9b1226331468381b903663602580d5f31537341408089ee92270dac1c7817f0a2e0e6c10a830303da07e467b8371185a3d6c54b85ad0a121c041eb85211226095c0dc83f31269244e1b5838f0a2e0e6c10a830303da07e467b8371185a3d6c54b85ad0a121c041eb95f32c01102e20583f11891148629788771b0a1ff4a644509952e3d6c1c783d11225085628b839b06d605fc2d6837106e6085418586990d260ba46ac850905ce109490c8521009e514a527c1b9114f52142cb4521952e229c5278b011cea0e3ca298de11e3657ac65a852123ad293e54d8035149d2a6e54b861d0b9e0e3c11794531b963c6c54d48a7952e16b41c783b528a63c6c22a8aaf1cea18cc82388a7280621dc64dc3f31c3d229e2c888a6955f0b4c12d48a799362abc49683bd123914261b58371042a0c2c1748517073605fc1c78373045e0f442848a97114e16b473a8633208e244e23c9600914f0dac1b885ad0d321a4c6ac84d71eb617c2284c3d10c3a0e3c4538a970a1239d403e85210fcb582c8eb450985d2173c6e5827700fa1f9210ac51707360dac0bf85ad071e0dc41b98a970a1210cc380823b1226033406d801b043e0b4c12c8f1b1d3a04fc2298e0309ae3d6c49a83f11b5e33146e582151bf924d66c183951bfd244e3f794528a130dcc1b5817f0a2e0e6c54b8305184e0e3c1b883d11a76033406d807f122624d46628ddb043e135c70e8e170a12389c584892d00d227fa713c60b081e475c58790bf126d387609f8a4e9bb701fc2d6801b1c4e376c73a86370c664e3c0044ddb8c3a173c1178dcb153709dc3f2d60b0fca378249ac5172b9224d41dd833b153534ee28b839b07a20dc41b9836b152e0c142d6838f16b6314c4538d850d8234ec34d8e752ae618da6c2c52f10ee385a69dc5ad0d822254527c2d304b1229eae488a7126b185452748a7869e229a28bc1fb1f950e6e0bf889106d60dc41b9839b2126215c25a84b909f2145c0f68c2d2a72553c21288d929f634942908b6515ce2af45a3935702a624d2692cadf0d3e183c619860b174e2b3444f8b6e985b16b4a5645178736215c25c836b0b5a0dc4185869305d20bac6c28d5887370dac0bf889106e20c1418480e50736087ca8e4403957a0ce446d439b8b5a398c15482770c650aa6004951c82ff0dc40bf81fb05520dac006840306e205fc0fd82a906d607b428b81f90612076c1b98c1b1cc60ed41cd84b497d324cc48888f7201e24ea1cdc4f9001a323c1cd8531022e2f9c5cb8b9b16f2462ca0f8471221d2f9e34f8b99918219b21cdc4f9001a0cd4616833907352c86573826b13fd230657888c11e4127561eb868f0e010aa60bf8517055222fe0fd87049153109455242a9860607e40fd81ed06d60e3c1b88cf70b5a519c21288a9152e0aa471648a98af63d6c1b581fb03f207b4184838f1836398c22384b50a622a5c4548b990e3122a671483f91c41145e1b9837102fe07ec28b830903da07e418192c90e0a0dc41b5827d001a0e3c1b98c8f1bb6398c60d917907aa553c5d68edb288e2f9a28bc17f03f611d40fc81ed06120dac1c785171152306c54b869d117d22a61ea954f298616cc646451783f60c0c0fc81ed06120dac1c78cf70b5a2a5ca358c1b2a9e530c755863682ff145c0bf830b0d2e46ec454817f0616145c57a870506d600341b8910d080522a61b983710a2e05fc18582e728a63c6c01a954082ff22a40bf836b071e0dc44ea800d0caa1cb45908c8f17d230ac2ff8d4093ab3f2c0bf8704915305fc28b83470e0905fe28b836b06e20dcc886817f13aa22a488685ad28a63c6caa08701047527561b5838f06e6037c0de8531055a277454b8d871a760474a4f9583084a30b20bfc36b221a0c1428b838f06e20dccae68a9702fe22a60068403ab76182c590417f8d8244345a985ad0d36124c24884cd02fe100c06d8cf7043e0b4c12c8f1b2a81100e0de933d16b621bc44a80371a4a41e20bfc5ad0d8244345a9853309c204fc0bf8407000e098a1fbd265080638541fb8e1088070fc42018e1c8a2f11d41b5838f06e20dcc28b830b0d321a4c17482eb13aa0034578832f191e38ac8868ddb097222a4858917929ff52645d68be69bb7376c59048a9801a323c578838f096a12e429288a909f242c40de954d179a52645d6839b0fd2315464d95a31cca4ddc49b49d58a2e0c2c17582e90d2e1a4c34c836b071e0dc46ac89d51f962a5c82a946b962614aca7f505589723616a618b01806a514a4eac36b06e2145c185869705d22a741b583710a2e0c2c34b86930d32356420b82eb05d211d41c78373221a2a5c45483d1184e27544f995c91c2a39541888937253e2c3a4ead10d06d60dcc1b884750a2e0c2c34c82e905d61a5c3498d59152e22a41e8838f160214cc4ea8d09809e331e03e804293ab0dac1c7946307c65802454c38f096a12e429290b12986))) (q (q (ReplayFast.packedGroup 6 0x13e47c982ac8013008c1b5838f06e20dcca6d800d191e002408e8123055e1c4c09742af83f607e41e883d705530e8c38f412fa9b644341e884ef0e3d048e1b5837306e2008ca6d8009023a0034647838f1d0e048c0978f1b1e6e1ff40068c8f071e57246838c2706160b649108d6708160304a7d412f9d0e0dc41b594db0552076c09784730cb2113a097d5c9025e5832154ce8706e20daca6d837306164884154807d08e6101c22742a99e6e5724205812f988e049c68341239d0e0dc41b594db06e60c243f78b5b04fa02ec5788ef11e6e57242058c471bc204bca3885d4823b0034647838f0a6606f499e8be52b32361a004c36b06e2008ca6d800d191e0e3c08e82a907fe1c4c849837106d6536c1b9843703f60c0c55d8009106e4f04555812319b9002631d9093001a12ac7be80092be63f34157889711c2227443c9169114510de84994db221a2a6c185871f0d320bac08a949912ae3372154c11d06d60dc401194db001a323c1c7891306d63a1ca20837129b600341b98305061203944ee951d00a601dc73a8f370816048c10a84ad055219a2205c87911b622b41dd960a823b0474389811d07fe0dcc1b583710046536c42b84b5256a14c41da840b03b607b40fd83032bea0034647838f179a06f40878cd911822382205c11d07fe0dcc1b5838f06e2008ca6d800d191e215c0de910d15360c2c1758af5175a42c4aba954c87ff0dc4011836b29b60dcc1828309007e034c25895531fba014c10f801b29864d641e1958313ba308208ec913060a0c2406980e52a3a087c19e93590a61046608c8125023a336a08cccf50232348a043d57d010d0ff60068a0b001a2e9457b9115159d0fee0ba884a867b03944fc426984d2102ca6440459f0227541e840238046011445f42699c22311c1ff8e1682ff384470d8daf198a358c6e58d8100961fca011c04502fe0dac1c78437067a00346478705004607a6859830a83cf0f3c81840238caa1c143968db506e20dac17c822f01761424011864b1d0638bc1fe8e228047195438285b90e5a0ed4627802307f63a0c71183ff271638bc2c88d8b14561bfc39b827b03ce07a41348de887f73a0c1fd450981a60c1a19ecfcb0a1201141b8836b07a20cf418595f904751426022833d0616039406f8cb52a3a577432d8e5f2b1910de022836b071e10dc00686550e5a323c70d87050b961a5c2d4830b0a120f9c711450987ea0fc4627864b1c5d10de02295ff0e090cf61b8836b0d2e0ba454e41b39056172a022c1b3001a0dc41b9836b008a076c0fd81f9067a309c2848437076a0f5c89a88c118a910de1b5837306e206cc02281db03f60cf428481f9086e04a2284cc27001a57245cc4437808a07ec0bf833d184e0dac0d983710606076c0068373082e10dc2848d050ffa19b47ad85ef0c765822284c04506d60dc40bf81b306e6076c0fd833d082e10dc1c7800d191e196418183090a4219b42848f5b226a2c049e1466d8d820b249ff4437984e003462a8f6d086e37348cc452186d60e3c0bf81b3001a323c022833d06e2533418181f903da0c243368baf0fca3d6c29047e58d82159ca76819912ae13dc2f190348cdb3a942188017288e148232cd60124ce3a947ad84550ace0cb42cb433d808a05fc44887fd06d60dcc0bf81b3008a0c240f681fb03f2224442b84b518360034647838f067a3ebc2c888d9042a18460cc9574867b0dcc0bf81b306e2011418481ed03f607e4181889110ae184460d9093067a0f7caa7433d861207ec1b593c3022a198c19e461198360e8ca61917907da16bc0b28c108b5f06640d09144886f00346478be717262e5c33a8b9a808b05fc1b581b3001a323c1b8838f06e644340228c27086e16bc308830b0d320b64a4c8c552bca4192308c3d1184e0dcc1b58305007e08ec00b9447226a3db49ab860b055516be82583a304760f5c01a8a4f09df412c2778f5b0a5e21dcaaa44efa0964ce41f64437a21a0114613836b036600341b984ef086e0c2c34c94991eda182c6928936886f13bc886817f008a309c1b581b3001a323c1b88af1071e0dcc2d78f1b08a657247098cc50daa1db4b03843708f238522d7c30506e20dac1b985af0c22036c03b845308f118468868b5b04fa184401b84532b921f92308cb5b04fa03a405480af042a0aa481a45afa21a113cae48c4708263852277d10d008a0dac0d9837106e634ec78d861106161a4c5b6847909de013ca3184210b5d13be69d836b06e60dc40bf81b3221a0114308830b0d321a4c197869700a6004c21884ef1eb64caa277c2d9184e00346478af1071e159c27784f90cb240d4a7d8f211ace497c060959d0cd92db60068c8f071e1154ae4926726c63842308c37106e634ec78d8417008a44340bf836b0366003405d830500623a746c187ef019a11e41cd8f5b16da44d400d821f0c21360e22a859b027e314c2154407880e3a9499c8f5a9a770dc4a294c2d843e312a5b6cc2715e231547b691990fea17543c98b7725c10e6e3608b6d23f9011688681b302fe01141cd8c2d006a32d418586992586014a65ac0df0fdd30b61b5800d191e0e3c1b88373185a424c18590e30d320baca4c811512ae2bd4a244c2d86d60034647838f2b9a037c4ee84b1024623621cdd04b07362a6e1858af522f10e6e2588a24808b44340d9817f008a) (ReplayFast.packedGroup 6 0x12040ba830e81430dc41b983050612036c12f809b024a0f441548d14813717a45c54061810e0dc41b580a103d2309c54b809b001a56ec0e6836b06e2026c578808706e6003405081e9184e1fa43a183fd0fc21e3c3dd88050eee0e3c54b95bb00c2002408081db03da07e4a668bb9226a176c1eb88871bcd04060f48c2706e20dac185869905b21a4c6b391c70fc60404027946307c6119c31d86e102124df2080c263056a04245ac814281370dac1b983710046021c05081e9152e0184004838f045e536c20380c903da07e4181804500ee114c8608423003604147448d050cd6287431581010136051c0cb94b11936385a04dc38f09f214ac0a08495291213744e990f9013624b45738abd17362d945d88b7881370ef46fe8e191bc238446c08dcb0bf6026c2318224820b09a42958105092a0474a2d40c986161a5c17482eb0e02006c02794a08143002486c811906d60dc401180870612028461383ff010e309c1b581190012032409f8e9d02620dc41b98f1b00460c2405080db060a0184219838f080e011486084cd034a154c0bf8e0520ce4e8c592417f87ee0954333817f1936419c1f8892682330dc41b980c91e360dac01180870612028400480db019a0c14030838f29b6554c00695bb02323454a2391351c590466229839b04f6379a064c3090232032492b95dc819304641b583710046021c18480a10012036c0668305071e309c06483ff801a56ec0e6cc2b0bf63502064c407008a09a4064852a82330dac1b88023010e0c24050800901b603341828061071e536c12f800d043e176c46b8e2c8143323c00694db1f9654ba030c08706d60dc41b980a103d20f4454b81191e360ffc0e680a100460464030830b07fe0dac1b881e9010e2a5c1e8838f081604640048139010e14ac1b5837107fe101c1c780a103d22a5c1e886990d2613dca8b960087ff002408c804f06d60dc401180a103d2021c54b8c2707a20e3ca6d9491001a3c8412b827b04aa0c2c6f3908328c504661b9837106d60e3c0118087014207a41e88119152e01f40e68407024904661e8838f29b6003464795c9188e104c23b8e1481430dcc043800900460dac1c783710612036c03f952d07a2309c050813f07fe54bc08c840b880e11dc1fb43ff87a20e3ca6d800d04f6323cae489e72c161452050c0a106e60dc400480db00fe021c1b5838f07a2309ca9783ff04d20464203c3db07ce100600c95f687ff0dac1b98371010e0284a9783d10012036c03f80cd060a0e3c29580c9039b0e3c6138119a4823c82064cf5509c20492050c3090176021c011836b071e0dc4a6d955304be003457883d1184e39d464787e12b92311c6f0878f082a12a42ea40878012224400480df210e0734363811906d60dcc0438af5061607b448983711e3607a41e58d4f0866127408b838f10ae4f0ca4484b5014216dc0a0952f115215ec4e980c8839b002406f80871226008c08c836b06e62bd41858e890ce2111c0f683711e360f2c6a78433210e127408b838f29b600346478857278612d40508aa5028215ec064c7191a1a36240648cca8233002406f80871a9e215c57a84b506164f0c08c8137023b064405c41198202050a043c0230012037c0f4908706e20dcc1b580871ed6553c42b88910232536c36393870d2e0c0ca89803529410466aa790b1071e00348bc8c8f29fd021e06f891280c33a24a484009839a008c03081e9010e04741b88373023211cc0048f1b006a573a004c02300c207a4043811908e60dac1b88009039a54bc08e838f07fe3e8c22883a307ae00440fc94a109dd0ffe40792e50ade14ba0e6c11d004601840f480870796353c004837106e6046484984730d8e215ca31869b061607342db86690c561c7a08cc36b00c207a408e8009071e0dcc0de87131322049c45c952f0232225c2fd860f11bd07a60fd81e8824f0c2c17495dc810f04740048713010e0f449aa81fb2bb9021e08e8009024e1c4c7b595dd2a9e0c0cafa8061010e424c363412783f654a40e94087823a1c4c7b5954f00c2021c1b981bd06e20474858800906d60e3caee811903f254e4aa68f5528cd021e1b580868233184408c411d9d0e0472092c125188e10047084125881a0fcc624411d86d60dcc1b880230012018408e83ff024a11cc22a8f1b27ed0496a97838f024e3c6c92083fb1a0e049444b81931a690feeae48b270c06243a093d52f071e01f492083fb1a0e311c093889687f72264ae44125998a341c6c0812507f50ffe1c781bd0a66021c99e8d0b1c2e361c092885310960ef40b7817511662284a9e8892823b244c030c37300c20024184803f03a604bc65a802300120c24030803f03a6047425893c104773dacaee41d3a4ae406a08ec06106e60474097cc5304750476030803f00a6018425784b106d60c24004838f06e20dccaee82631fba00647b582b51cbe3b8c0e983e70d4a3a8400384470c66560c0068af1191e2f34b028b410daa1db41fe87f72492191c42a888a80c31fbc184837300c22d6c00495dc80c30c2400480e500c25104363951d00a6577400c8ee307d212b44554061825e00341848373037a03942e6800906d6547402995dd071e04746478c4d0a62018425e8b670e9e237a097c0e50612034c004951d00a6397c1318c3718ba001c9e8412391c2237c73c88e6823b)) (q (ReplayFast.packedGroup 6 0x4861dd86d9035201a46448c03195604842588cb0823b1b2ca73840d196233f4034811c9c3306449184e178006118c270868f2a01385606080011b1601a4a9b458d8b1a4b52709c93703523dda708c9310bee24b23b3c879115a216c3b388d281eb03d45a34e03925a2af45b28c8515cd376e2b48dda9bff2e8c5878acd16a2282449b8b6f160e2bca6fec6910d1e12e47a186369bd31a4425c8f6b04ed379e595851316f1378636986cf15dd0c4650283112b8227ea6edd1790e5d34ce5848b6515ce2af45c98d3313fd37360de88ed1146234c42d88ad11761b4caa54c1d8a664cf460e48ed822a44cc4764dcba73e57fa6dad58911c9023654388af01190abeaff82af1b5f4d5413b4d8b93b221e44eb88f7190a27d2155ca870555362600980111b0f09dc214863691db14b460e452186e21482278c01b11da02a42784d858aee3f526c1c0cd08ae0eb610e83ac9b033bc498b4d678aa631926b1c479144935065ad8a9c913300fc0568b25043a0b4c44c4d3b878e544269ac1e72645349678391229a4700fc2d393551d5e23b45944d158d7a0c2c34c8fb91e8635624e9cfcb0019148600685170a42274c006928100123436361822123d5342ea45801a9a0f1b14172801b043a044c1954cf5819a0eb2429c0e501a6214a66dc0df1fe607b46a7947305ca398c9e18ccb82063d240c881431a0a2c5a662c0770201326e36292c498af19743f743ad8d8a0b94a398ffd0216068c26388ed00360eb427b47b1a1964a143d84c55975e2a92626c5b723c92f96626825128ee07e417281ed17ca131a627c411162d31360fc81ed05ca1b14263832b0b6604449e14c49964a040c9c495271e15311ea3b852b020e0522610c3d52a9e530cafb4b0185ca3ff40858b01019a1254ae94be7975e57ba5dcd509028d0f667a683d92a7257da3f7c2510cd518ae172837306d63fcc5ad827717ce1fbc5ad86c5177218ac2638c43006e11525f3c6330cd211cc5f2c4070a66044c8854bcd8af6394a5dcc451089e00dc7c047ef8fde2bc25ccc1a315da508a5b6c4290c69192e10e8e751cc6519ca618c370966192c5784b679fe6122ca0d9511043a2d8e55285af06492d6634a8aa52a462c9e0cc81a10a950116778804508a92c967aa870100352c06a3982e508ae08747aa84c695e3020c1314abb834654d22efc5df0b2d23067aa88c10d225264213801b043a2aaea9a8aa58336068c2a54a9b8036109c62e49d38042274a4eaca9b13aa002254dc3090012453432781f9240e235c0d089490a8a54647c44a978012295e32789b8949f28ac004492788c6249c34795f709c25402515c64f20a2540434789f9a1c217224f3c6fd236a193ca5e49d588c61a3c4abd0512a01249e23184292abd243e2bb9206867b034c072801b1e0e0cf246cc0af119d235e0f68baf28364f0a460cbff1167087479648a18d7e13e47828fb922652266195914904b1225e7aa801b0592519a449c69b09720e9c2db45878b0e513a429c71d0035212e42b8c1b0d363adc9c347f38916492c3f2d28529311d3e92590111d6e57d239bc21d2a391c761e182c902511bfe35f8c1b0e3a57d2336c6bf1eaa1a6c796821d1cc5196e29792148cb316b4ad745218042148226ec46109b9184673d8f050bd31a440c889de8bc7194c2b890ce8a4300341b580090e0a13d635d86530b5a17b4277ce752b2113ae245941b00121aec2d6924b05d20baca88949927864152270c277003210a226ec5690916152c24ec19108f24912243c64f0d7a4abc74744638c9e3a3a230c569246a3d049554437835205da20ac26b11c10e761ce848688270ce443c440d835206c4494440b8bf621521ffcb9316122e345cd94eb16c90ff636686d116e50fee6f184a907822bfa1fbc4f909ea21da1edc3db0e5e0f9c27583ea87e33d5492543ab89662a3478f439babfa4a8c5b242af8b4e07646ce42a996c63802134c5b114ad0896ad388e6839b14041c2417f966227ac56b91151551047606089ea823301a4146410596ee1b3483a40a1896204ba046caf3126e2b344728b3519d62dba043c8db16562d9457393b91259018625a88130d224f62011cc572b9238e2004c00921b20dac011800900c20dcc1b8808701423c6c0278101152e0e3c04683d11e36274c92083fb161224b4af389fe820311cc22a95d107bd0286011800900c2023405086c706d60dcc1b88087152e0e3c1f5812507a20abc08080c9254d04061828b528143002426b8060811b0dac1b98371004600240438061152e309c1c794db001a2bc426b808d1e36028415794cd1d123cdc33595c90c763784ad2946c81430dac1b9838f00460024043806106e22a5ca6d800d09ae023478d809b06160b6491080a128ee1c7c7ad8dc881432bc40068c27071e57241e88f211ace3784b05946d13e2507c27e85ba813704fc74e880f0b2a57241e8819d198a385c82d892109fa2472046c36b071e008c004808700c20dcc1b88a9709ae536c00685cf045e028418182af299a04947ad83e50136390c1d595c900fa178c6628c471bc2384c6e58e1b011a118411240a186d60e3c0118009010e01841b98371152e135c05094db022e0c2c16c9221020211cc527410184c60ad40068c2715e20e3c11795c907a201f47908d67198a311cb058daf1a0e27c479e89d70b7a) (ReplayFast.packedGroup 6 0x7ec80186990d2e172c989949887670ef4836423f8a420dc408e81e9047e1e54346811507a20ecc0ed8ad30f7e1f143a187c90f26581c70d936d169e1fce4f8911515b11e565848b9315ce24b455e8b6513fe2c1c5a343b386e20c2c34c869705d20bac21683eb0766342400d423f8a4204741b881e915b60454448823f0d3e1e540ed87bd07762c0c48a8afd15fe06bc2aa930c8f7b276c2fd87bf15d62e745b48b0b27ba28023cac52106e20c2c16c85fb15d62e7430dc93116962da458593f1140108ee56d8c271bfe38443f487430f92581c70d823b0bee2bac1658b6884772e4c573911513fd04761b8823b13ce186c08a86a70a2e04743b3c521004508ee1b8861b0d7e118c6f4411da8e61afc172811d0476492a08ec2e502391b665f3801a8d972d2c59784fb16f9008e1e88b130a5611d4011461b9bd213761b8914d149e0c2a11fcb0915ce24b455e8b7916ca27fc03495ec823b0dc418581ed03f2047413b90d504771a542d9909c823b1a4434784b92a9e530ca564115847608fc08a811d05ca1afc21c8c5316b60dc4abf80bb0d4e06f429083ef0a5a10ac26e8ef3116e00c421387bd043513760fd861b0b8d10e665182c92b0508ee08a823f023a1a9c0de86bf05ca3fcc0f681fb0fe63bcc12888a10a5a0e34702411d823a148411d8439226614b41b881bd017655fc1f7841329ce1b2c20692928873047408a823b047e122c65180d301ca560c00c94c3264d0fbe0de87668477047408a823f1c3239ec2978ca301ca006411683092a3904862b484dc823b0dc408a823f0a42378409081bd274244cc296823b080625b408e8f1b00fe003c476423b8a4207ec18586990d2e0ba417585cb2932373401a94c28243045411f8e191cf6376c29741158476048435f823f05ca04545ad8c531d221a6c2db81fb19490456290823f02420dc411d957f0d7e0b9408a81bd15b60394779821d272e544473182c91e0e0ecc2d483ef289110d66828255196d109e35f931506510fbe2068531055a36345e88d951b2232c4601843907de4684581423b82420b9435f8371022a06f411f85211fe607ec7798d052892336418f93148243045411f8121047602ec56d85212266109c2018b5f12d9109e89980bb0a4207ec1b8957f1b16173436c83b511764f8c451423b8242045411f852104760dc405d957f1b161b64a24423b81ca034c0fd81d19056171a090c23f02420dc429081e9289208ec34680c129cd048608a823f06e206f4290841303a25124a73840d0d9601a409092c9299a329c19c8acb04d62a620e8c1fb02430c2c34c81d0822b0454213823f02420b9435f8ef3043a10d46298c4c886b048417284271de604547f98d05191104862908115084e08fc09080bb06e208ee28094491b16556c34683c116ee129c3ca8733047504862908427022a140411f837128921a34297887707a20ef46888556822b1a9c08a80bb084e148411f83712892362c701955b077604840ed89db0f8a1cc411dd4e7035228d2090c521022a02ec213823f06e251246c5957f01ca08ec02980bb2ab6380c4ee81210ae24b5211dc69100a602ecaad8e0313ba0484216823b0966164421a4115884e08fc08a82e51fe61afc0f6858d83f2212a08ac52106e208fc2139449112e045434c8693096a27dc2c68da4822b225c0fc81ed084e08fc6c4837118361ff40f685212892553c9c3811519b2022471d83b5299a076c56d8591227619a461d8d331b671a7c6554d89884e1c1244bc30b1b660ba444b442783f6109c0f48ca5a78e17324eacadb1c3a50ec33c8b31163e2c6c57d8ad7123a175475e45099c663a1a213c1fb0a1207a211fc23f060a329411f82eb05ca0ba434c8371229a27545829499084e006c38285212bfe00d46e649d586e2329411f82e513aa0dc411f82e9229a0b9434b8d8900a65182709d5ff1bfb383c1d18f7a994b08fc17282e906060c146d98897845a3f72336cca50fd113866ac8f431b6513762c69032847f08fc27084dd121e1c1226ec1fb2bfe4f1c185423f89c20dc42908897017655fc06980e50cda243c26e81bd08261d9ca73823f0d95225e28b84e10916506c185901103f20f5242ad2b107c22152270c371112e02ec2708b5b18a6249c6e583710a423ce461385011bfa1fd43c985f722fd138644b80d301ca3d541b88de90c9e540427086309bd3145c382489786e2148418581fb1bd21afc23188971e7237f428085f70a323802280cb4711b6021c2808b2a9bfb384c47248979bd20dc418581ed03f607e435f89132a9e225a6f4c371061627540fd8de9130a27dc05c49d5a59207ec29089d51c46539c70a917281730c2c0fc81ed06e2215c05c88969bd337a46fe4e2991b62d945958de72085389e1f388aa9c4723949ca88de9c3f4cf42998ca10aad33962fd8b7c993b327467280008aaf24344988911123a248c499892d20de1adc17184830aad387698d943b0fd22c7c5988afb165e1f249ba496d92da22725afc6cb16be0ce45544e1b95322af44eb8ab121162b2a4b6c8a305c625b2346cf3915522c7c58d8b2f16562b5c0bf93df05c61db43464cfd8d3e468a655ce9913b525b644e88ad11be230c45d86b70b3e12044b64c898a5e0f441f588aa9807103449089291246141c92144138826275a36cd55b037a539c11fc40d047d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c050833d289202ec65a8a252a3a0c8c1908215025a10ec1ffc69f15be1fd439885fb15d624c476e8b6887b300a4124809b0e0a002407280d306e20b9441585cb1a760e6e10e8c4a8493026c01480091fe607ec290824902410c466308b4e8243076cae48120849300a4004809b1fe614840fd81f903da076c60d83b502432b7c6d9810588760ffa04dc105061200a40048371020a0c4428b809b0022004c26d803104ee0f9c1e8852f16da2bc4124409b805200241b8851706220f4408284cd2afe02ec1728521184e0484203839b019a3d541ec82770036519c61b82c90c761a94ae4861b0c960c8c19081b9034a154c3ae809b087631943dec5fb17411d7657886c88c972aec2ef866704b5186e589940687b31484004839b043a522c8a4813f064a068c4e68719162611dc673439b801213341b8957f061a08bc297887716b6314c07482770152361ca918b6d00a606545788a25179904860148009020a0dc405d83110a2e148409080cd1eaa070455741218a5e358c09041058a4200a400482e51fe607e4188851703b60e6c08286950d1e3d5408181419cd23d22082c02900123fcc0f682e506e2519c08282c908510416014800906e23fcc0f69467020a005c2144105805200241b88ff303da37a429085170622076c0fc839b020a341412883230ce205246458142820b05ac0ed92c90736101c1ec8277186e572430d8105020e2ee2082c4f90282327449d81051239186e6d886c88737309c56f8877010e57241cd890e8aaf1a7c794431180520454184831089e70ab42068d98862300a400483710622101c08a80e501be034c7aa87372a2654743258671122e1b22243c55f18c910ee8e48b9a862300a408a823f81ca037c0698f5506e208fc0f68a9c847f00241b8951d0383087454e411580120dc428b8ff303da07e4610891280530dc40148fb9022904760de933d0a660fbc2068d8c822b070411f8029022a1484243811d149e17ec5ce8b2f16d22c2c9af8b7c847f04540e08029090e047411f86a70d7a250c45b8b5b03f200c47c1423f8d4e00a408a8521090e04740e095c907a215b435e898512864b542ab807d1939070601490a90382037c290957f022a121c05d83ef023a293c34f8de10bf62c2c9bd8b7c838300a42448115090e047435e81c105ca3fcc10cc1ed1125070601481150a42121c08e8a4f0432076c84381c084331a7c6f087bd077627845688a9f161a09ac33641c18052122418582e9045a3f7425c411d8d7a07ec0f48e870b8e00fc92b86971a763e5208ac7050382047408a80290d7a14840fd821905ca3fcc7dc80bb2afe4dfc1bc823f277e51cc066821d169908fe6f081bd06b214cc99e83ef081a2f441888f4524a908660e08115023a00a40f4821927c208fc299421983d207ec2908115023a070423a80290432036c066882b047e10ec2e58019092611d410c86bd074213cc0989460887707ec94e423f81b6033441580bb03f61af429084f90c36172a10cd57f017606f4299933d18a64f1c1f7842f081a10ecaad41e383f616a42d595111fe507060148705091207ec0e080d301ca20ac69a85ca83830c2c0f384b882433ce41ac8e290bee0aa208ec029023a1c1435e81fb0b4e57fc6918d14823b00a438285a71a6a57fa08ac0291bd228ba014c371022a047406f823f01b602ec08b957f0242148411782f9162614ac10c83d12b9233344ea830d05ca1afc13d835115a637b43ae802903820a1c0f149d5ab92309c4508de128e2243e2fd8b2e8243048408e823f022a037c06d852104321a9c05d890f0ad2177c9188191033639ec376813f0cce2642487d5c90f2a1a345bb84a70f161d0c11dc5fb164108660fd952c8243045408e80df019a036c090823b0d7e0b9429080231f2a086211dc1210a4208fc08a811d01be033406d80bb1626008c0fd823b093a06cc30dcde1076a3e54acf947105b22cc45978ad70baa2cd42d1863d06f61fea24ec6910d1e172ca4c9355298508ee4ea8dfe8243047408a81210d7e0b9406680df01b63e54382821983f606ca090c521047e045408e80df019a036c05d81211bfe08ec0fd882b093a172c6f083b51f2a275416c8b190c36168c31e82190d421d9e5bb91f48c37186c575449d83f6405a11fc371047d0abe32789f8847f045408e823f055e1a9c4f3851701be1d9a157c23f121e08fc08a811d019a037c06d85210242008c0fd85a72bfe372c9aa83a5045a2ca434982ae824315a48ac849d0a961a440904b2195d624c45b482cb158908fe08a811d01be08fc70b870490972b9c1bd8abc847f57fc6d78e12823b04542908371023a08fc172827b28e63fcc801884b11da1a9c0ed86bf15a7309c6f0939716263e04ae491a312d9293e5848b9315ce24b45b28a3502a610746ea484b822a047411f82e50d7e51cc7f981ed1096076c1b8900304f614849cb8f8115b657244b686a7162633f2425d003109527760d7871091432e4c5738abd2b8627fa11fc23f13ba228251acb211725228608e88a111da14ac1e883eb08ee2cfa4eec115023a08fc450852111da57241e883710ad22c1418581db03da07e4a668baf0a92105c507896d15a61efc3e287430f0a581c21e8469037249123f9c17f26da2d3c3f98aac92db2e4c57389ff168e2e3413583e11bd523b62458a169143) (q (ReplayFast.packedGroup 6 0x45cc5bb92f08c230fb400e85310c220c14325958307b6407422387131d41192e0e98521080608ee79c869f0daa1db411d461187da14c443243ed811a0074090808d003a11cc1f68569248a06448a243ed803a0fb407293c10962163e03b8f368b1b380c46d43ed88e6244c334864f07da0f7a0e9c01d03f61c9c0e9408d86e20232165cae7125a2d945bc82cb107a572a05fcf390fc21b5405f87f4881b2d945a3840d0aaa2de22b1cf39286219b40a9890c8a332a6419c88a2874f131c00d8b25250a0e9c094451785ca400c38240bf8f1e1e9c3b684f3017e142648e8921205a24a205fc5010a1202fc0a995711569142659e902d16b9140658d8b1f29562c8a279cad715b240b45704437926e2bcc5438acd19022dba206c84b16750b2e5738abd05962d92046c08d0e090ffe06f8af506150d66a4c8fcf0a990236046801d03f626941ac43fb96ee129a1fbc6a115ae2cbc58d8b1f07c2577c5e34359803a400c90082e905d6465a043c3590c16021a046c08d0e090b9e1738937115e23940d48ebe811b023435f801d023e0e349bf408791b6379c04343ef912e0394a8e83ad9dc608b2046c08d0e090b9e2808e110bee2bac5978b690a324ee446f408d803a14840fd8347011a1af408f8de1145e14cc99e93e1075a0d6208fc1fb068e57fc2d383c5079a21bc1f7830a811b00740fd83470a4202346da811f0826007489a81fb068e14840de852f10ee0b9c6f083ef061602ec9748de10d421fa43e48e0d16962b6447e8b4e87df1a5ca3183cd0b950b9e0fd83472bfe3b7c1e682e70615047e2908db5037a14bc43b81fb1e72047c97480bb16ee0c2c83a86972405023600e81fb068e14bc43b85210c223ce404683ad8bfe38020c9c93315de2dac59893b911c104b6157827a82473e342b68fd8824314bc9e0411f837a36d479c943b25d104564eb89d911ee27ac43c89f506f633aa00ec37300390286396865518d2047c0958d490326366a014d4791855007e2368ffe803b0dac00e8029003e028408a411d85ca2d6c3d8411580120b94865849121ba2a940cc8ffa814300a40048371003a007c082957f0176148405084910a2e2c041e895c9023a101ca0a410580120b9486584911fe607b40fd87e500123fcc0fc81ed0d8a0b9474d811118aa3fea050c02900121b1400e82e50142034c07281210871028600481150259007e1f780a1075a1484082802900120074091837128e60b9417c83f7043a315400f8329033243745ff401f8e0a02ec03f89f3061a0c8c32e86692b7a57241e88117045e007cb01847703724a0c0a543f78052002400e80a12a7e1a4455543ef81420eb4066802900120074a3982e511810eb6290802900120dc400e80a1020a048c61395c928e601fc7f981db03da0fbca668de513e6283c65583ac87df00247f9947311ae0b940f68baf02ca3d22091d47305ca07ec80180cd036612747ca4105803a00a406f811511d90286014852113e6028443b852f020a0f44ae481230176314c1f48e3528e20cf658d83e1165d048e050802900120dc42908105184e57241e8852f10ee27cc00e8ff303b61fd43c28123067a53348d18a351bd90cf60fc81ed0a5e101c5d788d7167e11a421e84171529048e6138b092bfa2bea082c0a10052002417281fb06164f1c2e5868f0a11028600e802900120dc4172852107b6028406980e52b06041415e89830962048421c833d07b20c8c1908d050d920af4ac184170176048a1ecc48b16c50eb6584892d13fe2d1c5c68a3500d20f8465d433d803a560c01480d301ca048400482e50872041415e841701760dc4290951d06460c8438291c30247163c2c581a5029e048c34f8b93171a2e6c21d8e78824727cc3fa87e90e621d0c5f482490f7a10dcad5812284932e4c5c68a3523e1048600488d716cd041607280d3003a07ec28b8ca3078e06ca050c01d091600a408a8a1680a754fc004401d8052002400e805305ca02849df80cd075902862908029049202841e895c902420414004837100a60b94613801d2afe02ec56f8c53023a0f9c3fa856f02261e4c7fd83f707f60de46154121805200241b880530d8a028400e8b0118a62d6c172953f04ee2db45ad8c5304ee361c34a86c51732044c194401d805200247f981f903da014c00e80a104920b942908121098e158c7aa42498052002402986c505ca07ec185953f043a33d4014800900a61b1405081fb05ca142418541e38d4217545ec40a1814200a400480530bba1b141b882e50a4204b405d957f03c6041434f8c9b07de10342fd8aeb12621ebc5b442159a0e00220f1c48903c652a2096c2e51fe607b40fd858c814300a4004805305ca045404dd0cd01a603947aa4053849202ec04d802906e2148402980a103f604b2050c52100a6026c0148371049202ec050812c803f316400f8cce825b0854613810515be501c2fd840f12622c2c85f8a008143014c1248e87007e54b2029c05306120922029c52100520dc404d824901a603941ec81d1042a028406f94490176014c19e91c307d611a42168af102590cf612480df01ca547210ac105077617ec585412da27e25b434f8adf273a30fc09583fe8143092406f852100520dc404d80d301ca0744a2480a1025a1c642bd81bd09e504b601480090a42026c1b8824901a603940e88f6b05ca) (ReplayFast.packedGroup 6 0x2e6aa9801c81434e94470408d8ad2014e918819b11fd00761b58373003901165588339119100a65798a09150e32a45d1401d803a0234004837105ca014c0508029008a02e406481ed03f22dd41d340c980121b14172801d1fe654fc10e87b1024e22dc629812c817300241b8801d03f6171c393901f03d216a46c180e90a662362022c08d001200a436280a100a60dc400e8b01023e2f94315402981720c2405c80bb008a0284029808d00120dc4172852113e600740808c2701922c4c3f087e90f1e1e7c27985090052033406d81050bb60874a9f868f18950416a1d8500805327cc61387e10f1e13cc112802906fa4164706868b0fc503261b8801d0192036c6624101811a002405c80450142007402983710b8e3a1c39392a700ee2c4c2958a470d2a0c3411780e91a1e1c4c0de80a9179a2a94a9140b9808a028400e8053011a00241b882e50a4227cc7f981e903da07e46138cc5162602e408085db021a2524295888082031fa4732871929a633ec2348077123102e64f98c27198a1fa47328c57044a02e42ed8baf021a2c5a05ccee703260aa432380fe808b02e418480b901420074029808d00120dc417285211f96309c08080cd01b623042668b2500320874a9f80450d4a11cc03b8d0b162614ac2bd871922923a740d28e4d06f21fdc49d41018142014c7e58c27011a02e41b8801d0a423b7c06481bd0a5a2c4c2bd87191b324afc1c98ee70fed0326297812f031102e6050801d00a6023400483710a423fcc0f681f9080e2c9405c8c4904a2341462340b98a5e4f0445481bd0a5e21dc2bd87191c9221546cc40a1811a028405c80e501a6007400486c506e20b9438e82148173028404680090d8a0b947f98105223207b42c39386814302e418480a1011a002466d801c8143023400480b90142014c62b801d05ca3cb434884b5254e14c205cc0a1011a00241b88053003a0b941868ff301ca037c05c868f196a0e6ca8e8323019244d4a8840c9845e133432e866908e601dc0de82ad0a622f32050c08d00120dc400e80a101a6039406f8b2503da1cda050c08d00123fcc0f681f91cc600741b882e50142332c59240a1811a00247f981ed03f2398c25a801d06e2014c1728b250a62026c0868c4e81370944a3b4053917e040404d808d001202843628053003a54fc10e812718a6032445b811d025b00fc4f240c9811a0284080800901361b14a9f821d024e14841b8805305ca09ec396865503c600740648491154a3fec054883e819327cc7f380c8824f33d400440c998a6032401f8d808193314c05d80e911b202a46c084f91ff60ed41bc84a91855028608083090e0a0234004809b0202148402983710192291c396865513e62d6c43b852f04fa08945fe8dc31bf63b9c09380370062335c050828710f1049e0748d671fe9032604680090136040405d852100a61cb432a8a4713e621dc297822528762ff4014409b803a1c140fd834680a7023400482e506e2049c58086c50192026c02981c10d2a074c0fc812c83a702340048371024e03243628b010136014c0e0869505ca04b40189452825b1b1407480a90652068c34e942281370b9404d40c980121b141728ff303da07e4263869501923d52093c01d011a00241b88521020208fc093812d019a036c7aa81c10e024f0c557412d9dbe0b9a093c08d020208fc00e800905ca0dc429081fb2bfe169c1f583b51a8222643488127183e02ec26683f70c35049e0e082d3191a0964223813f1449040604685170011032608695d4811b0dc404682e5071a109a05fc6bf1c4902e6172801d1e5a0874429408d803a023429080bf01723ee40648a970202033426e81268203023405f8fb9152e02e429081d3024d032604681e9017202fc35e8521130a04040648127984e08ec45040c98d7a04b400e80c9229a49f4a8093c30d2a3dca091cf310a310406290801d011a02fc09181e9017206f435e89850202387c78d812711722642080c08d14ae02fa05cc0bf0d7a177424480b906120fba05cc08d017e1af44c2801d0bba074c244881301722bd410c830a81731af4327914d0172137c37340bf87da177c06680bb0a42023400e80bf0dfa3784080832d16261374613864b18da22822efc52102020cb4046801d017e1bf40f4864b184e228489a83ed0a562c4c2ef83bd03b607e4a6683d70c21192e6138de115ae2aa42ea866c8c2337846f695fd0ba9177e185869328c6013c0a6840d832e4b5205fc40d07da033405d81010a420cb400e84dd184e02fa26ec1fb107d10361968101011a14840f484dd0d1a0ece2908b77081a3ce41d9432d87da0074046893d01be353c489832d0dfa2bd418581ed27861d3c2ef84471341177e33486e302ca4512196c01d011a0fb406f8913076a24f4080832d0bbe11a42908f39003a2bd442b830b096a076c27c8db315ce24b45b28b471ade2de22efc3ed003a023406f832d15ea0c2c48c840b917219c2196c01d14560322080c3ed003a0234239889121b2102c2b48b05248a177c18581f9065a0402205c473081615c42ef440b89ba102c7218fc71e6d102e86c889108e6102c1d184511e363e8c453440b88622dc21f6c01d0c9644d41f68611226614b429081d3080645cc1de875d037a102c6c6475d87ae00440fc80352bb9192e1f6861103a6148479c91330806))) (q (ReplayFast.packedGroup 6 0x240e340c98616002410181db0192003409681e38c3237fa064d33129c603220e0c30b004600240f195b5047e070423981f9158e17a492241f988e607ec89b84310a5255aa0e0c30b03c608fc00495b5038215a48da842b06b10706011830b03c608fc004916703f60034216819303f2247c61381c1023908fe004860483c70c2c01180090406078c11f84730e3e0aa4174810d08610aa623983a31e6e45ec79588a6847f002448f82a90596002448f9167047e0034216819303822474350811c8597002448f82cb08e60b9c174c5690ef6431492242e7801204340068de1138226f44cf8973128a25fc4ca85a30d6a0b8c88a86a116ee3d9a165c00925920b2c2b4877b236a152400694cd141e086610c88f48597002411f800d055707e44a2423f83e6249a0f1c30b047e078a154c5690ef61d7c80c8548847f002416b91671e2630e20f1c30b03b600240f1800d025b04b44e141e38012008c48f830b0b4e430c0f184612031078e18590c3082e0024011891f1f160ed40e3899f132a13f40f141b7836e26bc4cf84fb132908ee0cc85770a99089632782252a0d08a619b8ab4831300344bd81891289089682892cb04ed08664e0894512fe26249ae826b00d232ea10ac9a7135e26d447a899f0a061a7c108c1af248507ee32792d31c2d07a64d389af133e15540f441a5801a0aec0d281ed29de09ac3a3879f0e86581c7309431156a427c55641f9934e270447a899f12e625fc583898883db0cdc56541e9934e265447a8973109225fa0f1c9a7132a23d4550897e83a7074c8b381c083a74b2ca5d82290381047679c8923122a24844888931121a24cc9ef841d0d6a04720e0c1930246069419b8a9f155a2ac456583b909fa24aa0d2caeb15322b745688aef04221074034807d1971064ea2e8944831327044ca897312fe05fe13586a10cd904b64e089bd128a25fc520809c824f398c961412395520cdc4ca411f884a430a08ec5a30f99045633788b920a611540208c36821b169c4ab4105994229d2064c9631c1d02e60f982031211021e0048083801a50ba011c009285e0076431800986d60074011800905ca0884022c1132575002600480231f720dcc1b88521003a008c0048087114a020c02280c901be036c05d86c1020a1a64a3183e309da154c15580b90c160b2a082c01d01b603348a08023180e46f49e18c2c8193033406d8009004600742d6865309de483c5c493d309ce433a043c08300121ea401140458a423ce40048023003a0dc405c8045114a021c61386d50eda10dc064860b020103261b88009004600742d6865309de483c1f1958f01920ba413b40f5809e098a064c01d061647849e140878106421c01140838012008c7dc837106e603d4290808701920c1404140f5819202ec0048023003a148476890a90bc618ec05c83731b1616346138123023903261b980c90a420114043c0b9003a008c00488a5010d01161b88009004600749f78ed11f1a067c169819b008a0bac96e83e30bce4f0c12d4045803a0c2c0f681f90089032605c83710012008c00e85212152229406483731e72043408040c9804612241b88009003a1b042d6865309de4fe45c48af503f21382050cf8d033653b2041c0090046007424480d301ca461460b40458df233e2011c01d01ea008c17280a10039008e1b8801d2502148401181151bc202e461388a10c96309c3f0878f077a3ac4af4402386e6008c06480df20220ed429083710172020c00e80451bc223b457a830b03b64a04080869f1d32578a080c92d172e27fc51a8b7915ce2af40d782c30e4503261b8802301064e84011848b003a1aec022832f0172020c06980e52b060404a31913513050116011801d250213aa011c01d008a008c00482e511f5008e2908f390106007406483732aa6047c6138a6d00461f843f480bb0f1e1e7c28484f316260412011c0c91fe6007411080450d764e2408f95530106148401181ed28e60dcc1728371003a1aec7c0950d003601dc1d78452823f0114064947305ca037c7f981ed0dfd03261b983710a420324041811501720ecc32540c986e6011406f80c9017214841b8801d2502047c57a8dff0c161e5208fc04501be215c00e86bb06161a6c0fc9141130a27f208ad1170039011600e804501eb298c0044045803a011417280a184423bca022c3730a42020c06480b906e23ce405084030d3e1fa43cf86d50eda104c28c826b008a44542b18ab51e762ab2064c01d06e2445a046c19f2575020e04182e5003a0884ad0408386e6023400e800906e2445c29095530d7603d461380c9022a294c5828ac71d5215a489a808311fe066c4ef84992786571c1854115a502309c88b8de10daa1db421b860b114103266288de10daa1db408a817f0192146402282e3113a24343a993b8822b21d408a40f5912203d208ecaef159223844998c8516d503d600e80090d7627dcaa98371222e2ce42908de104f64a0407a810d8d3e1b543b6860b086d03266f086d50eda032428c826b0ac60d72080c01d22821aec60b869b03da261a07aca3511b603d45e188a0811b0dc404640c995920ce4470408d803a00242f1808d06e6148400e80090bc6378406488910172309c36a87f50eda1e4c3f996068193148400e80090172178c66e851906720114a7d89d7153e2af456590d31559) (q (ReplayFast.packedGroup 6 0x4bc5ad82770a5a079c0048f0f05a20862097c01d01a60a0c0f3801d0d7e00240f4822700323b8c25684af1e1e389a080c2290d35034e0f3830906e2007435f81e701a607e40fd8215041e0b9411c9193017604bc00491330a5a0b5c00681931bc2070408081dd192236b2097c0d3003a196c0f3801d03f60b9435f80d303f208e410a8c53025e360211ccc530b5a3b7c8f241fb86e2083c0fc80d303ce02ec00482d72afe39d4ac882090a5a44cc65b81fb069a0702107c371041d08562d28c430b95083e00e81f903ce034c5ad82e500120b5c13b86a70a5a086451992ba83f3079c0698b5b001207e20f4c01d0d7e54fa069c01d05ca079c06984cb0d7e54441118f2c81a708fc00e821503ce034c172820f03d2132c73f81e701a600741728215041e07a481e84af2211083eabc8ab7097d07a60f380e501a6007435f82e503d20fc421c41e983ce034c00e86bf05ca07a434d848d1cfe079c00e82e50d7e07a434d8a230b9507a60f4801c83db00247b441e980123cfa0f3c371003a079c141820e83cf00244d981ed03d21dec14e820903ce07b434a82392b1e021c00481e90406015c99e81bd042a0a9c05b80b3183a0aa403b8ca08553216430c8846854f079c0f6869504720a74ac78087003a07a410186bf05ca126c6928a6b00ee114c11c429d801218140f686950472171c1018209053a44cc10a9081016e02cc03b801d0b8a06f4650800921ca3074010885a83f3007435f82e503f10a760048239042a12ec1e48a708473083c00e823905070e347724239847208ee00489b2847307b411c801d03d2080c34a86bf05ca3e542e2423983da12342478e7f03d108a60ec8e62844b194ca8342158a620826353801c83f3089c79641ed86e200740f681f9041e0b948c281e9001208240208214843344cc0de823911de07ec6ba8d77050635f210ac2e5230a00241048033042a067c213421585ca1afc8bb88aa841f07a400e86bf05ca00243ee8f2c83f307e429741fb841e217a0fcc1ed003a1afc25c8ff300123a5c02090f083db07b400e82e50d7e1a6c81e801d0d7e0b940f485c303f24e5c45541f98012015a0f6c01d05ca1afc34d81e90b860a9a0f4cff30039079e1b8836b003a1afc1728e751e59078e2928ff8813b0274438899f0a0e26ba0e9c8f5131201a44a2401d86d600720e0ca0513e214444f541b396122d9420e8b92834b033406d801a83270b5c4e081b7128a25fc52081c083132b8456b84fb15b105fe135811d9952425c69f40a180720a72041c337158900761b9801d0d7a020c2b986eb033603c2041c0a125020694004801d0106177405089430d7a0dc400681230d42064c56d8189023a517453a81b302fe4d240d782bb210906ce3508aeb15322b740d782bb0b46120c18740838012020c0d2c0a114ae0072082c6a10fcd02860508009020a292a050c619020a028400481b306e206920d9c01d001242a41b881888143028400e865313710416050801d001200342d686532816194caa4959281430dc400481051496002405081050c32069616b89af12e625fc47a8a4106f606bc4458bcb032a2f6a082c0091cb20d34004833b0bfa25ba050c00903f2292c004801d2152028409186a11e723e340cf86bd130a08ac08282d712e625fc47a8a41134e054c68f83171abd00761b8801c82032cac4968b47070a236a00ec01d2502040400e8009036606940c481d3066e2b320e9c0090c3206220e0c26b1bbd06ce27a800c82030404940801c820306940d9801d0d760024080942f01be40440e08f5d07fe23b20e0c5a503ce492a080c1c1034a06cc6f08009285e074c0f181010d3e1fa43a1860d086d078e004942f03a624f40f141d39bc20024155893d042907060e081c78a524eba0e0c009285e06ce00681a589ea007207dc5a301f500761b8801c832708a44d7411f823e2ab435a8ac4823f1adc35c8b4a803b00a400e83032165021e805911a804727c40348afc803b0074043811f004504b637e8224823f002405d812d12ce047c19b8aa915322ad43508dc52059047e0db897f023e2652096c9671cb60d3419d896512c2047e3698e0c803b008c06f8009285e037c00e411d801a07b2043c0870051032627e8e0c810f008c0648087021b0c244d240c98046021c06680df01b60024064810d0ebe0c240d9849d1931043600682ab0326048c350811d085a074a082c7e90e8618045904087810e032601183091f95027604e851f0a0a219a04ec9970a1a21a2011c02300530024538402383820c2c011800903e6080c014809d021a14ac58994b5033203245d7854b023e065c082411fa2f63cac0a640c996260024173896714ea00340f4409d80520c2c0f981c10012459c0ed8023127a538c96483e9013a0034a66842b04320324245872f0476065cab440c9801a064c0d28a74813b169c89e402983820c2c0ed80230012032449e81c7025a07ec08f809d15e62b3459a82e30d4200a204ec2c7066e275c5628a99013a2b2a0fdc1fb12ce048c19b84fb156907ee53a896703d33ce409183371aaa2ad449f8ab0825b076c096811f03d1032606481c10616008c00481fb0a564cc4a5a81990476437480c41fb8192070441b9011076a07ec20b89a083f713e40fd834d0c3208a49e28711161d07ee00481f9135e26244ee88f483f3) (ReplayFast.packedGroup 6 0x1c445b81350af61c641fe80a502ae339414586091cc50a2e06c8d4f1d920fa476384f90d3e42ac67d81b503c20fe46dc41b5952229741c9923e82af3b2441640a59d9217ec4168b6880f700840048ec90d3e16e4052807b114e055c5c38b4316ba48fc1be836f15c1055e2dc80090042229c1fe93fd0f6a16e4004814d01b23b24459834f0e9d053606c834f0971029676488a880f7008400480d91d9205b434f81b50af601ec38c83fd029a11fc3f387e9160629cc4198b8716862d743a5879f247e078497e853b072233fc1458291083202940338156829b01ec3048e63009e097c110804f07fa4ff43da8ec90e3203640a6874f897612ae27c844b8bf6233a0a6c69f01b212ac0a681a72156103c765407b81b23b2476384b90e320ff444985b909f21a7c8558cfb034e11a403d81990336050c3a78255044219c4382407b831e112c03d41b581b200842dc90110916553c7b588930f8a06d2449c5fb11262df23e2c14f01b220dc764836f20220ed427c800900421a7c46888cd0d120bec16e85c115b22b4457b91db0f8906d62a781b52985234606c88371d92122c1b789f3001213e434f814f119a4ff497d87b50b3e233c110819b0e9d233e585956325111d3e3a7825e919b2a4452e8a310ab61602465c4e303d9232657094a314e5230656e94a314d122fe06c8d4f00e2060c05f48b993e2282c4fa8b8f13b122de76480210d3e27ec4f88a0b0a061b342ad813513ea4d8491f41358b720dbc09a48b3820e39b2038c0d9009e0f2c0384609843a16de083841086232e941888aee82bb18245d2413581b240441e58d4f030622cc09a821d1d9220b424585b70d1e057462548b3820653ca3a7c139064905760ae8fee8b6f03642458d4f0e9e1a6c2db821d154a0c9a457c5c90b6d22a645489f513e2282c91f837d06de2762454c0d91d9220dc27c836f13f627c450589e113e649ea453c0d9069e4042452cf971fe5228611092ba913f00f41064747a1461d1a197c6c52282088c19748998a4e4f02346c2ef0d19225e29493c0842b08546ec482d81b2353c36182210ac22f5c9c485b11059224e06c82210ac2097c03084b9005e546c09c9527031d21a628c86c310d1212e11090832a3a060c42580a2912308740f5825a90ef3f7412f909b2a390526774814890eb3b5469882230e5521ae36185290a3221a690f9303044656b20e5c3430395219e0fa87cc90cb068c46548639f7e14940d18197287e34144e5485f90aa006a42cd389003504964af812490af489c05f47cd809e1f3242ac2f1017d214e5358dd89097044495d47458a4e042c73687449093041c910832a908f08843ca483d820e4bcc19247f3820e27ba3bacabb25c91cd629485190e6a065408382212576052c02781828e6b08843ba880105de1cd23f2c48b226a29e48b18c0e8f9b01cc06e83cb00851ec61e184232765050673187b105e2040c06781408f63398c00d8f150786108c1f593348f2b0e34a9a475f871245b23aec2ef11651d4e2ef8a708e9f109424594248e8f072410647378a52166a391c15320f51c7606283008e231a7c0f08e708e0311cc2128eb308a200ec14c8c6f02ca317237fc47f09691be616d936a8d7318ec7d5469d884a1c7a1a7cf6b2ab1086610c869c83f30d3c0fc421980420862355c6cd15d11a764e988888d1b08749df468b8a4e1a643a2466d80160dda32dc64f1da1194e1a78a2c8c970f04253462ba3ba429230dc6bf0ca6088432c46118a520e9a302c63b2b2518061be8c708bd30d0c19d8a128bcf194c89c45df8b5a297a2e1c6cd0fc116ee0f08bb28b1b12146a6426983d609a22c3c0171505056676481588ac700244664521801253d219cc5b10671147e25e86aa8a3716cca024519891a38f228bc6a114c9144635085ba8a1b1ac491e45098d9e4b02283c6d3113d14066a78c1089ef1b449f344f38d6240ea0f6c1ed1ec1130e36884c289df1af4600428f83c20a3a276c94b238913ae358910e89cf56e416444e18916407453c809889bf122ca4644dd8d2e02fa266c3c7079e060c77b882b249506d60da844a858f0d0c16344ad87c23342254cf170965127635f8455800a49ca21cd01d2022458c298443782d248b21cdc52507350cb6385832c884f08746934413a7ca2182201c4811ac90ffe085852702910fde49c8b8487e31a5461843ef8b462b521f6c489078e233c1d9c3cf078e2d821d3d583203a0e8c651439b891242941f383c709650e160568a1486f70534aed814286b309bc827433985de417a197ccf900361a641f184f6865b424c76a84890a460c6c46780e68647098ca9680350b990c5e741956e861f27a42e343058216149c53d42e98b9640aca1342e78c9e541a165d35b25650b1e28d93cc804b109460a81bf04e2006c5d7854f1fc602d401242ab84e2383a154c6c123c50a9e54d94c3175e3f4214fc42519190a760cc8f348507088c47c424998e20d5a11ccafb00d227aa114c337159d08664e980090c1e2be210acf5b11a1083e1c18153053d0826326895083f72d544908ad917622ab20fcc34d10d507a60d9824883cf3244520401d86e600720c9c24b072a30a2069c22720ee3b8a00ec01d05ca02fc069412f90562ffa069c01d1a960dac0f38309003a034c0f38009025e2d6c0c98283044d064e1b8820903ce)))) (q (q (ReplayFast.packedGroup 6 0x2da4257c1af0a0612140a9873881eb01ec0c3845503c6008425780f509bd161649d8b550a06545207ad3710d3e1f9c3e185b9076a3dac4ed81db01ea0f547318edb0b7503d616780f4895f01ec0c3845503c6008425784dfa02216ea257c5b92a9e3dac257801b096f50d42dd44af859e07d407a4455859e1b0c110938904b6028c6a79490889707ac3ea44279a9e12e434c848f01461f343ea8c1a830f01ec0c385b91a9e1c140dac6c304424e2405187cd11661c920c3c4ab00421a7c0c383fd0fce1f0c0da83f9116612e21fcc071044201ec2dc83b51ed6578c0ed825f009e3ea41ea8e6324d60e8481f8dc904fe0a820dac187004201c43618221037e1a7c2d686590c7606d445983fd0fd21e7c38c84b70d3613e417683f718ca1ac44909515168506d611081bf0b5a16e40da8361aa3e0f520dac5ad00262f5a0c3c22101490576586815d01ae4a248d340a589162aaa03dc07100f6029409ac6bf00120ddc1c485c908a902962dc807b014a1c142dc83e30ac2037435f81ed0269055e06e83c3095e060c0ab40a58b721c14052807b210e353c35f82212712137c052856109c5055e89788a080f7029403880090042055c385844b0e9e15ec03d80bb030e06d41af80dd02520f0c3a39162836b0ff434f87e91cca1f843aa8719105a05341808cdf0cfe2bdc5a08c64830f01ec06e8021014a01c40ab870b12020fe43a391631cc61ec203dc0210896029403881570e161d3c38c83fd0af6002434f807b0fd21fd473287b929a6061c1af81b506c212ec22784f9102d0d8634f87e70f860ed41e589db1cc6076c10e90e906c220020dac71907fa1a7c3f48e6529a61fd43dc87e70f8612e425a83b509f2276c2c285bd084e06d453441878d3e0ff43fa87b90fd239943f3874b0f86353c38c8311105a22e482683b509764c5c27c80630b0a0e54148407b87f2224c05283f9115e0bb46a7802100e2055c385874f0e320ff42bd8009097212d427c81870b3a1a3c8908f5502061ca4194814f06f201ec2138cff05fa4bec47b89fb141606bc7739026884f1a7c0f088b6830f00242dc81870e8e55620c3c2ed084e061c00d48b793f627c44fa8a0105f6130a457c4e311271a4427243f980e20fe2416c3fd0d3e1fa445c8e6503c205323b8c1032a4e1ca23a7c0a5004201c40ab877101ba489c611882d0e9e0f0c2108ef108a520b634f93710fce1f0c06780dd0916176c10e882d0d1e224c80e88a98266229e552832491270ed44ed81db189520b6193829d0f8b068c8a2477189160294010807102ae1c2c004869f106e353c80884e309f20ed460f874f26e21f9c3f487f519ca1f0c73287310f72276c0a681e105fe3fb447b474fa472006c3a3c21d14a1112e0108071014a12ac0abc0090d8608840df93890fca0ff43a385610896055c6a784b922422f5a3a3c6c304424e243f281bf00121d1c05d80dd0e9e0bb42b092168e9f1a7c1fe87e91cca1f843aa88b9029a078466f8c328e8f1b0c1109389037e353c3a383cb09bf45045eb43f980120dda052c0710042029400483f924ba0dda1fcc3f90d3e0a2c0048a8906ed0fe63a780cf01ba45041f18a6d0442037435f85b90012137c1fc81ed155d0f8e34690a507c6458a26fc0dd09bd1d3e2dc80090d3e211c255874f03c60a2a231c6bf1a42118a3a7c6bf20223dac1bb82ed07123c1c457924a895716e4382410194e628f4ae28906814b01c40108101014a112c3a784ab0e1616ea3a7c6cd0f7912ae385869f0b721fd43dc8ce50e9e12ac80e474f89620af2225c0cf01ba00242dc86c3044206fc8a0856123d62f5ca1b937100323d6c106958302ad0296080802100e20024052844b0b76078e2448525062e078a2ddc69f0515112e34f85b91dde20dc80884f9069e42c429d87f50f72112c672453b8d9a24ec5488a0b0b762c42052c5b900121b0c11081bf0ac247ac9b880a502ae0d3c3a341578e3215ec004869f0fd2399436182212712045c117830d04be096c02782b522822f5c935816b1172053408381e10e2234b46cf8ef51ab9029636180090b7253c4052410180e200842dc853b0e0a033c06e85b9001206fc8a08101041a00645eb4101801208848a084df0d86055c176928706c2040226fc48b09be49ac1bb453b8b72002429d834f0e0a1d1e2b084b887ef0ff41fb893b11622e1a29dc5b90e0a01c405241bf8a4a1dc20abc69f07fa1fa43cf8e650e3215ec23a88b9029a07846df8e55126e2e0c5a88af329562dba0a6ca9114e629746308a30814b088436185b900120ddc1769287259e0d8419c80a51e0e04e6aae83d4814b12ec60d8139198d01c61ba807080f72a4452e93b514d101c606c8ec9001200842dc80710d7e01ec0df85fb117e53c446580a50ac21b445a5855502ad01ee0048ec90b7201ec453814d07f31a7c2b0828b8bf60a2a03dc07b1d921a7c2fd83f905170a2c67243f99d9204d2145cb6916162d2c2358c24826b08845368aae80f7122c6c24071804201ec03881bf01b23b2409a871907fa055c05241bf9d9220b4672415783b603646a78ec90d3e1f9c9fe87e90f861ed43cf93a91c82105c0ab84bb09f214e20abc1db001216e41da91212ab22f5c0e4863713b504d60ed80090d3e16e4808836f29e21d1c1da912113e61b0c0df8caa80e301ec01080091d92) (q (ReplayFast.packedGroup 6 0x3bc64e80268273049c35381270e8a01c4004802113e60fe4619860b151e2d445d382dd09fa1ac42884067824e1a9c150812700e20024010828f16660084038812705420a3c48789f3001216e41868423097a042c34685270f46116444c83d12b921ef409c869f0fce1e0c3f487430bf6103c02d8aeb14024fec5b48b0b087a42f493682dd118e34ac0aa841900ce099c3a8442393e617ec5a58aeb22aa13f416e8510851f27cc00485b90e8a109cae4828f149a136452e428fa9b60a3c34f842315b22d5416e837d0fc5108e4f9848109fa4bd45888873161a108c56844278442041c0dc832503464b92211c37d08450a3e59b89eb15ae1754598837d05ba16843fd8f750c760a3c9698afa854316e4382802100e2049c3a2860b0541108e16e954685430fe4004869f05422d449f6814189fa05021fcc60b16690fde24093f2854b1b348574157a01a452a093c1570016055c7cc82a5024d0cae34f92de854b008400485fb0d3e2df49fd83bd0a1e0502093c1571a9601c4010812702ae2cdc005810b121e088468692cf11425164a058b3115ae51e42ea82d90c762d120abc157077a0fda0abc071024e2c4c2958009004216e40ab82cf07f20a9419585fb00422a147918b9d0d9e04e2195c02100e2049c0ab83f90b7214ac58982cf054a17ec5898b7d16962e848af910310161e343da832a854b045c11785cf0d8608846779389009e45042f88f11020e374c7038d43064a0a947bc819b1ad10fe621183f9166d108e5918b1b1626156c3588375123a06bc813836d28f1055e038812700420fdc2118a6d02ad108e0048021084634340abc0090bf6055a211cb1326e21a7c09c87f514e629748af8a9087ef01c4093802107ee0fe6536890e87ef00845918b1b16261a7c0ae8b36874f1ed4402828a871b11f4759436189f605721a7c48127e60dd4498432b96961b2c1458ba084d312049758e0c84ab09540fa91410be23d6c1344321a6d624ea158c4810fea1fa49f987b91cca0a2c49d4127824e01c4010860b05430ef459a429989021ad46d3428b8ab6474436f426988fa113a12ac25b04be013c8a084e9260617c400383a11fed078e2d982b0830f10946ac415d8d62156c366938524d1055e34f93fb0d960506afe86810d062e042e041278c1616e40938704827b04ec1bc837d06c60bb4579413b973e1abc29e8ec516de154c864412780422e0c0388b350a1e0024547812702731a7ca3882ff2bf9049e36686d3174e561457941258da63a4a052ca7323062932040c6bf0ebd01c60388081112e01c404080210d4e14a42dc862b014a0b3c0928221139a154c335863b0d3e1ef47738c64824b0b3c4488261009e03d409340a580e2029410e8125091a398c8b1804f0fe5049601080710102029411085b90c5614a469e807d00121a9c34f92c309660d3c29d812504aa04ec2cd859508d2154c1da81391dce531463241399276282c85f8b10824b041ca9d40a58b7214a400480a501ea16dc259834f04bd03d669e8529001204ec751859503460c92052c5b9001214a496184bb091a0d3c09c408180e2020405240c3827611e42cd40a580e212ac2dc8529243e088445983ab286d02062dc87350e0901ee004958506ed01ce1d18d5880e301cc03d80a501021c2c07a82cf00e21e5410e95ad027e12c409e83eb071a0492038c07b01ea01cc052808101861c2c06780dd00e20024010814106da1c649b8869f084e137c3f48e6529a64ae42c24141859e122c00485db03d6087412c8ea3114d040606e800922c6060c10e825f1d460caa061c70b1202028c24687b081030294385807b00e203d403980a50042030c0ab869f0516030c1b68de10d7e122c1d394991946020427c82c905b2002416780bb0d3e1f843fa87550f7204040a0830082af1c2c010836d0d3e00249b887f50f721fa473287e10eaa0b3c05d814d0b76122c1d3949909f2105c0ae870323322d041328cdf0283076c3d682a081eb16e405287048187028c38584b68147033c06e9163014620a2052c07300f608841f180a501860b3ca8588688187211c010807100e6033c05287e500f603748a081871e7200241f1869f01861fa43cf8e65044206d4213851909f204cc0a083f7064a18fc1bc8b830dbe2d42061c157036a108c28d829908a5029603d807301ba033c8a083e304421b0c05282cf11662f5c2f8950b01850296038802100f601cc06e80cf2282061c1f182210d3e02946f087e70f860fe43ca80f4830f1b0c1768269288503d6010869f08ea088445980f50af61c640c383bb116a4f6a07ac8a9074d029606e80cf22821a7c07a836d07c6186c11080a507fa1fa43cf8e650d86196431d88b30966050638c84f902660fdc9d3832481eb08842dc836080e701ec03980f51a9e219c3ca821d10bd03d603d80f508aa078c03982cf004254140a0418795fa2c0c48a8ad115fe15542c641418d3e23b414540f58b721c14423807380f603d46a78141030e404425c9317091e01cc304801a830f01ec1b68021030e03d403d845503c601c419085fb09bd109e06b91a7174a24cc5a78b6b095e2bba190c3cb00f60b3c24588910bb60594394414181ea353c03d818708aa078c1678021084e0f2c0c18c230af61c64225801b1cc605043948771064206446bf44df92622e845be8b4b15d6) (ReplayFast.packedGroup 6 0x84030844b03be007434f8311013a0dac7a9820913e6533436a874d0b7e06f443888ef11ea26544bf89c1018209ac679409d8042027436280610896077c172801d0b724fe47ae836b26e21a7c3f487430c26271c47a897f138221144d3409d83be0dcc030802103be00741b5809c88ab0084030844b0b6e077c00e82e50d3e0dac7f9837313e602ec04e86c52a7e39d420a820926ce1b543a684550a2616fe126834b114653bc4704513837a23bc4bf89c104d635c2225c44b128911562df824710e226bc4ca897f0a264f8a20ac061062316e4538409d93e61a7c04e8455049a091c22582090696105473842158d8600840ef801d00c227cc9fe8805042a0c422fac8f713f6282c4f889eb205227622e7c8f713f6282c4f589d905aa27d22d9c9fb141627c420c89ea895f0d2c47044ab935e271c4ca8419133d0276477869f135e271c04e907d133d115634f829908960d2c47388d310b6228c0d7837d0576222a225c34b10f10a6647789af138e0a6404e899f296625fa193c9c306962392046c6c32be20234193431f863e5392046cf4701190c4618889ac83132b840c48ad902ba2bda0efc5b903be0184255432b86da25fa0efc02100c212bc22583750042018422a832b0b7226cc69e942d14e2077c2d984ed2552082478c45b380c20cac2dc8fdf1365112e0108061249a281c366832b08aa1a7c2dc89b3089650b406285b309da1f843c7864b0902120ca3e87a323fd16ce9e084f90a4e3834a3e444b80c216e44d9832b004229c422a869f0a5221d42d9947d089613b415e8f1922a647fa2d9c52910ea21a2195c06100420cac257c61312b90cae257832a8a2309ac3698e71072232a2257c0610b7212ae2db928114e10cae255836f0655112e53886c3287a112c6ec432b80c2281c2558455004216e42d98ec913660cfc4ca837500c200844bf82dd06fa1b3434f81df0a224ff465486d5100a3c643ad876d08b212bc66f89bd0d5e0caa2ddc2dd0fc516de030858c8957018450385b705da16ec19f836d0d9a01844a9869f00421f843c787c103be11542dc8a7109563c64826919b076a3e744ca44aba7f212aa2ddc061140e254ca3e869f0a0605722dbc66d0b670184a3e8a070d9a00844a993fd100a0cfc29d458d8b7226ca2c2c80d0dbd0b561be85590e46054c16a453b98c225fa288c33f1289138e4f9869f11ea25fc4e3899f154e269a26fc933018a2cc225bcb2f018a24c2257c97f0c02231a0dbc8f5132a06dc1fb899e895731cc4ca448f8d9a1a145c38b55166e24ec27d936a891b27ac06288f6890f24dc6a68b6e88b31b0ca1e8e7523d5105620a88a288ab0184430434594e60d14469444b9eb618ba211c6fb0f15106681183931da50a6635786b11335092e614824b1ae505066d4824b1869049e177844a813f0bbc10e8e9720c2027a038c22108320c92033c63f18c90186033800900420184093807102824fbc14c407180420024033807105310fe68ab864a80e30084004806707f2053403080710272049c0a082212106108c85c8009244a1b341de869f25461fd427c840f0f0a4f049cd887e884753b47cf85670856064497243f98042019c0a08d0d07f1049e010806700120a640a08a6d0042002403381411a1a05340388139051e018409390b9001248942af84810d3e39f443f92d30c760f62093c221024e067c20cc41115490f663588486824f2004211407180c2019c0388419212612243628221024e420c533887680e30f64010800900ce01c414c444f83ea17fc50643d98042019c1ec83f888330084004806705310f6603086a700ce1b0c3ae82210042002414780610d3e16e49128419029a113c1ec90b90abe121473e887f28ee158443b82cf041a00f4271444fa44a1ac434f8a0d0c7e1c0c63284170aa6157c39790b8883300840048067051e489435882210d860c6436980610d3e16b420c90b90fc2157c242923f0f3631941bc863b064a54c42fa43d984420f62211cb270649106611086c31e5a1a642b58aa51a36152a1fcc00905310a861c9901481c30a3c0fa83e10a620ab44ad80e10a3206f484883e921fd0186010800900ce018414cc5fb03e90a3e52e8341118507d646f83411509038628c944b0796038425d406180c201c61c3928680c301840a08d4b00ce00840048d0d00e205342d086cf12b61a7c91281f506820c644e8837d036249e4a37888b08d24b1c69f41f591462234a41887880e356dc0fa884a80c3019c00480210d3e0504686814d00c21b3cac29287244a0de414740618282018468680211bc200240338a6d00e1053691180d680e31a7c3f087e90f821e3c732814d0682234c63988ba80c3019c29885610d861d74110806100e212cc0938f2d00360e848b2428f8fd23994147834129ba29ca147c8d30dbe230a0aac879068227420a0c0210012019c3058a0c82734fac45d412785e202a44504071951a1a64796406780ce0db4093806705da01c4004802102720e1c1b14139921e0ef434f85fb16964fec0a0412780ce1b0c2724079951e17dc5424067824e1a9c0338139059e01e40388021121e19ac31d800b0bf60552133c4fd053105565a58ba115d60df48aa90a7238d04e6255807980ce049c0388009004216e43618221271204e4adb842703ea0f44ae4810703720c940cd837500f2))) (q (q (ReplayFast.packedGroup 6 0x4ea049c3fd006e2d945cd80930a063a345a386c5037e1394928843b2811024e01b809317350626a26879d0311024e01b87bb02ba1ed45a380931f324942112c3fd0d4601c401b8a0d244a42e42ac923b0162424411284f90a3a4cf414388ad035e11ac7654225806e48ec0589091244a42e42ac83fd075103fe80e84e107d903e601e85cc80e3186403840d5891603e2038c0d512a6008406a803716f229cc4ad807101fe04ce886822103fa34c2038c9fb0d4600dc5bc807101fe5614985910d25c6089457081db234e0b7428840ff8bfe2df2038cb4306821a8c41a8833006e2de41868b870d9a01b43dd8b23100a03fc2ff8b7d0d86169411084e100e243cc5eb81330cc503fe5a18b870d621c6407f91ef0c764c2c5be40f9a1464bfa06ac02101f2197c16b886108e200dc4ae894503ce26d4351829d02160dec92e897f0da64e3431d85ff137a169453b8c0b2222119ca27940b285a298400d850f01aa22c447a437b81f2197c16b81e7006e26d44a2829d12ba1a8c23889c706f60c449c6863b0c7e302c78c84671eae3e2c8208fca853b2574351886108e2197c4cf8503184a47fc1df84ed08ea2f7470588b10a564934245829d076a05621dfc99f0a0621842ff8f03137a50b429585a509022f7c1d7d3730b890e962d28a0317ad0cbe210812881f30084238832f0d7e03e41d7932d08e203e435f865f0d4617fc0fa8a01074a267492e8b9d15d60b74654837926fd0e9635186bf08e22d2c6128b69074a0bb41c4808106520874081812f03fa3f2c24e43a588e21a8c6128b690a06280457586d305ba4e348f9863b072632a45ce85a70d7e541c60a94a51cea116c40e80492ac209dc245935481f31afc01b922f14fa27fc8a8958504422b9c36982dd0daa4e343b6863b0bda44c407c8a352b010cbe01b832f074a0ede36183af8b4a443411089bb0be10e9601b832f06f61a8c996437b88e2197c2ff8a0117421b349c686d50c761cb43a695071f960994ac3432f88e248bc4ff8b9b0d9a17fc9c68b8d0c7618fc36182212a862e4a188c9f307fa4dc417685a721950a862c18cfb0f6e1b34341879b17423b645aa429d99f623ac3ff42878a3212fc46e9578846736ac12282331882371c8bd906b19820a1c6ee428b8b4e3052126c24d1d7106a62ad81a8817b156c05e424d8f3608561da87a10f6e14e2104c26b1be9077e4ac8f650b8907162d1826881ef280c7e58c1f0932207205ec583204a47ba049c2a1281101b636684fd09024fcc35882c326f241d43fa87e70daa09a470683bf076e1e743a58779017a0bfc72b8291038a1bcc378871b0ede1c1c0368093072e4e3407b837d0e820fcc26841a9a2be44140c4c80b0f361edc1454017801e005c088849510ca57820a0c2dd06fa1fea089c2ed018317142e38041098d02361069559105d018616e826680a30f141e68182808b1a843518a44806f023401b84d703be0dc401b808d03be018402283091e261fca022c1df006e0dcc01085b900c2023420a82e5003a1a7c1b58ff31b2e136c4f980bb019a0a0c90b91410036537c1d283af11f239d431b84e30b1a390cae482471b421d9c2ea403783be0dcc0ef837103121054361808d03be0b9403080210d3e16e410a836b277a112c01b81db1ea6014413d80c1008a00e4020824d06f5011617295f10089030643888f5138226544bf82090352030413594ed032233ca028c06103be0b94010836b0d3e16b486594a90412044c2088e75287a18341934037804201840ef82e5011a10540c4821508964ef41b5869f1fe605040288037007e0a741049317095e077418881cc853b0b94361824da5b6159c86594ed185e178414e4051882a077c0468189042a0dac0a0827b00a105062dc806103be023420a8189042a3fcc5ad802105ca112c9de836b0d861a7c2d68cf7219622546218037041207740e6832f05a202741e08140842b0b9462d418983be0dcc0ef83710042077c00e821526e21054361808d05ca01842dc844b049a02bc25781dd039a06242f995b51e5a01647a3803906f62d641888f3707ca4caa1bdc1cd095e4c5c188d2a901390626010806103be00749b885b9015e073422581dd095e1b0c172836b04f63fcc05d8c5300a200dc01f831116b21a6c23f8189065f3cdc4d94311839a12bca4d931703130fe404e40af90e2062447a405183be3fcc030836b0042112c361869f114a21bc05480af2a462a9416880511de208241278c04849b00840308215082a1b0c0ef801d0b720dac13d824d1eba184c271424d85ca3fcc19c84cb2a2108562dc806103be0b9420a86c31e5a088c1b8836b04ee50f44d9420990e223d44d3897f132a06a406087ae839b0d2c45d4189933e07344ca408d83be0dc4046409d869622b2046c5b703be0b9403085b9013a02340858ffd08ae17741b582d10346065473a866b15da26ac538832f09b6036c019837a811b077c04e83730b6e105418881db011a0dac01081df003a018434f89f3042a17d49fe86d5031220143a694ef049a26bc10489c6811b16e403085b7013a105418886c30042077c1b9801d05ca0dac7ae808d0af61c642718033049e09341688c44862300840ef8373003a018434f836b1fe6365c4f982150bea02ec25586d5031209341238d44841314ec4cf409d83be0dcc2db845503b6) (ReplayFast.packedGroup 6 0x26d405889c7133e156c07b8989079255e492990110a6226f406e82970252238c78c40f78a0611ac15240d38126034c0df80f7027a02c409c8f99042b085418886a3002e09f43f487e11cca1d541504139a67a14cc09c42a1802e495c05884910d8a0ab4a96812f0542076c16c893b0e3a2cda156c10b002607f419188652a490a8692b84910d8a54b4097882b0036076c16c85c507420c0480084b726a6137a13ed2570e4e176a10ad2571f96169c7ab8f8b03fa432ca6b953905da100209ec0d301ee0c443518071174e283409987e91cca04f207bc0d301ee1b0c4df42138442351a07bc0d300e2085405882a10a562c4c09c86a304fa03dc9b882130fea0ab43988b1b12422bf40d7924e855b1a8c3dd82b1074e2cda109d2570e4e280c00d8103070e1974a92866a81ef077c058852b16261a8c7e585a701ee3e2c0ed9019008e123c7bd826526420ab4490821315f90ab635183e11a26223c3dd83a684fb077c92b80b1055a09f41bd8107065d0dee5aa8b4b15b251d45a7432f8a562c4c197946d296e2e82197c52b1626156c152846919ce3a840d18f1b086a0c92156c0f7298d0a8624685b2842b1a8c5d38b5106c22cd20dfc09301a606fca94818524ae221c00d41bf8126034c0df84f906f60ab20dfc09301a6093424586a300e208540589529030a495c0c1801b087240f41da832f247227cc0df85530e5e105c15089f115fa42ec49042a193e645541f1855b12764a7c58841bfa4ae54a40c2801b247227cc2458183207a02c40df846b05410f8e50589d913c2156c1be9346865f0554912887f237e424210ac6a3174e08545a8424d89160a1c1e48531269a40440ac843901ba0cba10ac7170549034e01b80d309f2140c28e8e8d106e2d1c46d83e30e15034e01b8b9b0d46034c595923b042a2d1c7cc8b8d049a2e4c0ae906305da4cba126c03717363e6492884910d9a0934176836306f23fa4584954b0fee3edc496424d806e2e6c7cc92510876101c9d69000842b1a8c1b0415d946a2e4c2d186471a7d03868af87f481a700dc351923b0fda00dc5cd815d168d024e038809312ba2a3c06980e10a0607a66a58a5c81c34a0453480e11a9629345428a5d0aaa0efa070c03714fa4a0454286bf24ae29a4a9481851cc6060c34d8d4b0b4e297406b85550d6a0f848ea8a3d053a0382069ca69006e29f406984f9268214741bd888c81a700dc53e80b1120e06bc54890150f6a1e3406991ad149a4da489580d7076a3e2a069c03714fa02c448381af152240543d98e650ab2495ca9481851cc6006c0c180d31eae044406b88a125722a12069ca91006e29f452e8189207a2a12049c071006e024c0f489c3136a4a0443080d30a1e140c126899481a707a404980711386269c01b89b52502218435182151a96034a18bc2dd0d46416417f851081a71afc0698794842b26f410a824d8736267a10ac6d10aaa12149cc8ed883d3024c351807103d2085418b83f9049a0fb485c43f99a962c4a18bc09300e207a410a92810d460c5c85c83ed1a962c7c5b486a3167a14ac0ef86b507c22fbc71f43eda4ae1afca948185053a398c00d91630306118c081872906524c6c24e87e9029e0de43a188c0862f024c03881e9042a09346a592810d7e1a8ca4d83ed07f20c5c2a9927124e61b9c1bc8ad90c9e16ea18bcecf062e2bf21fcc5551d9e0efc18b8b0a87db1b445978b1b0d6a0f848f643bf8d6a0f8487784051d710cd60fa8155051e077c1b783e1063209dc1738df304d6053209cc139037a42440759190849b495c94086bf2a520614731801b03061a6c2ce85a71a96215435181f5051e127426182dd0631085603881e90d462dbc3688a0d042a13e42878503166a2d448d28ec91f7e1c5c9e295a8842b1b443518215166a120c126925d0d1a09dc19a83a5a6f22c3a19acaf314120b7424186d10d464a8c82c83b505fe14445d18f570a362074024431789061b4488e424d96a215547678b0f044a0e945cf42258aaa120c35a8ed907c209343cc4215842a036476494e316a2155424282251db234bc5cf42258da24e6210ac6d1278a24dc6618b0f1be208445a841e98d4600dc5b28b97247608542818e8d168e1a3492e83351f32118c0f44215806e08945958d4b090629b45a38b8d0aaa1ad488283e11d9e1e643cd8eb9042a2c22112c03724761a8c09a836f1d922b9c5368b4705ba2e342aa84851db2130c3cc859d0b461e845c98c7f25f9024e038803707fa024c4e189b5134e271c05888f510c208940d785590d464c0466187b513121e3418b8995018a378a18bc3c91be2494c4cf8189137908962878503132a267c09dc863221a0e6a049c6a300e20894049813b09f20dec589810b026629ec2c385c70b8a2074249831686f7495ca9481850036398c8b1810311021ca209dc3fd0d4604ec058925706f62dcc49d81af19862c4414e8b3709064fca1d4c6af204d0dee92b80b107fa1a8c3dd87b506f6248c0ae95c5167a2bfc08581330e4e280c5b4801b2bc23d5c1bc906316d50dee35183fd0f7620143da92570162156467d928908d206fc3938a030306006c08188a1053a0dec7ab95e106f21fdc370853d0cfa580c9f9893086f715ec29581df19cd0a7650191631aad06fea8a891482770ff43518ba716de15643dd90ab02ba20141c98b510266)) (q (ReplayFast.packedGroup 6 0x2cac27e84810fd241d43cb95c9281a44120f4c037168e13f424089ff172e1c140f481b72b0a186c5738317172507a601b8341107220ec186806d1735038601b80e0836f1b4436981b6838b013403d803714fa34f491d407b806e01ec53e8b47125a071459580c509fa07a45c68a6d1a1a2e5470641e989fa031424084a50f161e5c3a18ed90aa607a45cd927124e63c8c1bc8ae7146a3dd20f4c4fd09021b349f941c5806e29f491d892d168e27fc917804d0a521a9c44b8b9b16121b3435880690daa1ccc0df817d01760bfc41b8e6f16ca0e4491f41bf834e0e4c9d6859480f700dc026830d00f6011453e883b107227fc5a3892d172e2cac1a08481018a13f4706806d25161b445cd81b795ce1dfc5b2407b806e01349178a7d13fe2d1c4968b97247614a4382886b00f62c245cd806908da1b343f090bd057a1e6c20483f31ebe2d920c4c931030f17fc49b413d8b4e0a7a09dc90b0db90006034807d000104ae656812b181904e65048b51173e2bcc5d183e1041104d63cb84ce82673f2c396412d8da2155485641138da20842088c1db04ca39c207fcba528da01cc5d040e186f24a1c21d4093a4ae169c0898092809b008402640c1a4ae1c9c64b4093a4ae3f2c7ab94af2a723e2a040c53101ce20da038c34d2bb10136026809312a6352c0268071170600dc5bc809325022df45a186b50d7e29cc4fd86a324ae256c09e827916fe1b3c2d180c101020382060c03716f24a045be8b7f0b461b3c92b8b4307c21ad435180c101c32c8c1fc826881832d745bf928103be061414e849d160610bc570841d1bdd024e02680711706024c4a980e1018229cc01b8b7912b61fb410a40e1806e2de4929910d008203844d78207040a2b8c1a240e18442420c0c18f33103903064a98b7d006e2de40588b8714e61a8c92b895b02760384176836301820de42d3947a81c324a45398b23018a042c5be8b5d170e1a8c570801706fa054c46490630ed62dfc22f85a71429024e026803716f2027c0498953170e2d0c35886cd14e61a8c01b8b7912b603845918b131c7d038692b8b870d9a1a8c2459529030a458c00d87292472053c57080d5a7021fa204fc6c324a6084c04f4093809a2d0c0388b8316fa0f844a9857b0e3200dc5bc80b103be256c049852b16263922049d257125227eca94829d00fe2c0c0348cd280e7168c69f404d809a03540398071151e4a04070407380e60134117803701aa29f407f8491012601cc02680d500e22a3c07f84910d8a274401b8a7d0162241c54886cd045e218408587ed035e321c8d6934119860b641768a3d1462061c1be8ca91e3103fe01b8a7d045e027c070c6071509027e3619253221a351c020955681274434103903c80e70134117807100e6024c06a8a8f14d24a0454281e90a0615542428ed90f321e6c3d087b725fa160c944841708d228f41128eb52859024e01b94f680e7013411783fd00e6024c05880d514d2241c5488559013e46b49a09514813f027c5488a690162241c52e85030d6206bc0c4873b150a18ec9298c0b0131035619f804c81a7161c2e58a150291027e09d8860812700dca7b804c80e701c4026822f2455013603880370126013453e895d13a22a3c92b8073250204f454280d70b46027c2b995b124e249cc31d8379146251bc69f86790ff5027e92b813d04f24a0454286bf13a229740ef850307c20204526852b077e37cc2a9927328dd020692b9529030a09340994073a4ae2a4405886cd120e01cc3628491010246b452693412a9628f4a8a87271406489c2a9801b207a044486340818d8a495ca9481850e5603fc5b094d70306223427c81110b4a0f6c0d58b571ff62a142a98379075101ce54886cd14ba156c03991ad01c22932039ca5d0a06495c4e88185049a10e451e83b508d64a248038ce2809b024c03886a301a601cc4e18945250226f40268573255e56c493989c10c760fbc4bf404d8126034c039804d132a143c03889c3006e26d494089bd128a267c29583eb07c212045f7808106de25fc18b812d1e31020628793f311e9013603889c325021afc24580d5009a0204ab0809f0e16218204fc94512fe01c44e18037136a0b9c4e0826b250226f44cf83eb0a060f846d18df305fe14c468180d906ed01ce6a58073013e29b4589852b026a495c09e8139066a06dc95b8823284906de92b87271406271209cc073013e1afc09c84e506ed04f635f85c905ce0e2413b413594da0fac2958b130d4600dc5a38b8d16560f8435a8bef1e4607145c94133a0e210e400d84cd1aa5027e2458d85026901ce0388037172e01cc506813318f501ce03886a3141201cc59a850f16a2120404f8ba30d9e0c5c7068af306de46ba04fcb510a562cd4287861b173e0fac1f0809f0e2e11d4722409f87d6143c1f08bef09024dcc1c6407380e201cc2b98fbf141901ce2458071006e2e5c35f824d16a2283438b850300e62e8c3679045278a13340ac407389161afc2d3861b013e492c7dd83eb05e20bb40c180730db1034e351809300e200dc06989c3136a271c05886cd11ea04f44ca850f036e1b14248954b131206fc1769311207a104a0dfc9450d4625fc0c389c104d61fa49f98fc50f921a1c0a790eb0c51061e2d38186836f271c36681b6827b00dc4da80711386024c09e80ff0a4a218209ec48b006e) (ReplayFast.packedGroup 6 0x3b9c366804d03ee17e44e9871708ea028c32a872d17f61eec7bf87db07221992051c6d70d9a0134000801f03ee17e44e98097024e169c7c591b7078e398c00d80a302061ca444084f90bfe2df45428b0b2ac61a8c856401f806e032c00f80e1025646c401b8133020212040698021036e0482095c0e101961b3401b813302021204069802102434de458440e1806e007c07086a72361038600f804d019614a401b81330e0a008435880370dae48bc070923f16ca251c3fb4101a52a2caa00fc00106ea00dc065922f236604cc095801f0a0605540c487048197048401b804d0266032c0698705108e46c4366802114fa24b41fb8b2a81a7240c68040cb809a034c39a8001009a034c29495ad03d6049c10e82ef0a3200dc8d9922f0d4e097c8d88609172a4b0c08081310d1e0c940ec826f154a032c2fe945482430dd400040d380020dd401b922f025604cc28191b308e204843828189027a034a0c4c4710a061b5c275861501c105568d88705027b561430d8ae50042468449641218002013409086c3044206d49c483c304a904ce52a8b4682574eec5bc4121806e453a069cb7b125e2d2453f8b2d08e244a2065cb47125a2b9c5538b64812335b434d405987921732026c04d000207dc4e98097089d013601b9246808b0d0c7f5400180420134353800080631204099400181220114000804d00b20c4443085270f46042c63e81bb1d92272ca7c8147235a50b401884830176032c41587f50f26480c25340598122000402680d3140e51fc36680591a7a13b48d689cf2859016600080d3008a024405881210d861694501910d0b8a4c0c7d8820700b104869158a0728fe1ac4366812081a700044304091809a1a9c04840c3a6da0ee41654091808a000402688610122030c2938c7d2219030e048809f008902460268001008a218404886c50a4e042c63e839b07e2034a048c001009a0114430947f251e52fc0618091025611a423984ed027a50b41dc936d26b6338a09ec529020e40ba095d47f02561cdc276942d090206245034133877213f483a412ba8fe281c773928f101e4b9427c85290aa650b409586db0c760b44337412b89022014403878d0f36129488288c48123281c77386cd251e52fc16b81e724560244234812b09da01f40348bb50f7639bc3ed81db02661992095d22b28fe048678191ad285a13f471f932c812351fc5038ee70d9a166c27c8529235a50b471f80908187013400081b910c1026e03b800f007220fa049c87111ea26f44c483e100d204aa02dc9bd0bfe270a022c001006e53f2000c04500b60d2402686a7008a026c92b805b01260134058832d254e000429383050b0e048204dc04d008a016c227868d0a4e042c1828587013604840dd89cb0186051a090c72b0216149c50a83ff009e006c6fc8c9281371a343958527013653844e581bb1429026e0278c9680f7148c10b405b808a0134353809f008a016c03d804d235a02c4090809b027a055452e8a3d152212040c4c4fd0d9a4de20aad1ad027a02c4411815513e22d5457e89210d9a0ee403480c50fea4a7c4188793082e053c2a783fa82ab46b409e8189016246b47e581db02aa1b343428763064106269b891ad02ab455427e8e3e827b02c403e882303be27ac58d833d165e247459b8afb04721ad45de86d50e6604f46568395072639bc7bf81db1f96580a09ec91d034e065c0bc8cd3029e157c2a58b1e8137461c7e581b901361dd2090c1210001016e02283b70122016c353804c80db11a49c6405b889e01ec0268045235a016c03681bb174e1b345a88b3509fa12045cf83e122aa05541d283eb027a19543968d93072a0b4c7044155974e1b345a88b3509024d3c86b406d974e1b345a88b3509fa12049f9893680b7045c8d6830d0bfe28045a58b2f00b621040368ba0829b0e4c927400190fe055484880eb1032000203dc045009a01ec04f95291316495c0ef818512fa006c147815503ea21fc1f086a701624894848807d0d9a01a41bb8189177622343f0850b0f36053466841898162262c92b9529030a25f40fa83e110fe0554848806906ee489436686b50036398c35186d50fc21ccc3cd814d096a06fc44d414d89f23d7c85c856b24ed01ee026804500f6274454782c3029a1b0c110930b221a16946a38cbd0ac24c0c31d81db1f1628f4259926b01ae11b429483190cca1d24a77414d812201ee026804500f61b0c110910d0b4a351c2b0930303b607f481e8f8b267e12cc93582d9017614a418c8301141a05540a6875704d61d2c72b407b8d460134022807b0d7e113c2948d3d24260a1c50c855303122d445cf8b6f0d6a0f842428d37090e1e6c57984d305da0e240798328831317fc4988b690da2071203dc04d008a113c29482871a7a01ec5d385ff174101ee35186cd0312071403d85ff16a107163f3878314022e7c585846d19c60ed44aa407b831201f435186cd07c217fc5048b0f00d225541da8f65217e103c6684045809a00dc022922f14fa00dc91d87a316ca1a343958b2b09061b44293810b0e8a2e3403d88990d4e2c24ae48b9b0fea14243c98b93094e078c05d868b07fe013c263407b806e48ec3a28704808b00dc026807b038a011453e8037168e2cac240923b09fa07a41048b8d084e29b468695c9172a41d2104c1bb04121a9c5cd42098d9a))))) (q (q (q (ReplayFast.packedGroup 6 0xdc028807b069a24b45cd8b4708762de415d86df035e43d203dc999135223c44db89b512f226c42ad81af0a0a0df41d44071847e0002028c941069a27fa026c009006e01160fc89b50696236a00fc92d15ce2d940d98a3502a63582000c00106ea011405f8001006e0134093801f00e2014408585270b4a21d40c485c480a3042c29385a50d8601ec8dc910d03e252d432484f103465782022c04d0d4e007c0da80bf01a604cc24084fd140e1b340798037024e007c03885a5000217141da910d0402525435886c3140601440808bff02060114194855f22560de421140f3a6f213b2069c037009a049c00f80710b4a1b0c000852909c246dc8d58d51003207c4111833905560d6442440bf806e0134093801f00e202fc293810b060a0cb42c38a150292050205fc01f024e0554000803700e206d41f086b501a604cc27e84810042181c05f928f12ba0ed4062945f0f161e5c26780f3061e076c844832a81a700dc0268127003e01c400080d3024352546a840bf8b9a17141008a36809b00041ba80010016007c0268125036a254c0c18193026602fc361928124a6169450383b50ab61ac40ab8ac11d7102fe0c9801f030606d443081550352048417780be8243007c02681b50306064c0aa81a90d7e1ad41f081330a5621840008227024212041da813d220606243c580f3026906a609989530352281a0c9c04d000209b40268001292a007c00081930d7e0134430822702420f1c1e780f4832701340008193002a07c41834193803e01344a981b5140e156c0aa86b507c2060c4308001032646ac276846b251243dc3db83790f3613440798227064906d64a7947e8327000402680a3003e21840c291630326080400d8103026f04dcab4419390c20c3c0818306824b000402694950249064612081928313011c0a441258002002c0924133a45250b2022c04529f1049600f8189009a04cc36181910306169409381b508ea0494009910d0b8a351c6828242836b013409986c3032216940938001221a17146a38a031a0a04040818252832314ac0c4c04d132604ca0c1c953058e140ca3f41218b8a16a4090415583965302099c0010016000400f804d024e04cc2958227107a3ba478985cc828352d42e54137826e54aa09ec3c5079a03d2099c0a301a6061400d91630e52040c0c89568826312cc1e39162824f007c43040e18d2a16a40704125809a0e1423a8001003e049410085cd13a600d438b8d171b7a318c17f824512b9049600d83d3020652d42e641218b8a1734347820110b10406a4a801b040220fa07ac01b044e4e22070c6c5030629bc00d40d384020f3c2e640cb8b5607c42e540a38d2a46dc731407180e253f2026c01f006e01c401b94fd003f0004005801e804b40547668de2803f008400f8001014e0094353801f006e491c0008025168e46c4366804d0202034c2408885024101361678037009a08740f5860904b203d4961404d8a5234f41b695ad125a472457382bd19922d92012c001003e029c01b8b4716f248bc000804d161200945c986cf0fea1ee428195c506ea24b2012c037003e009479191b0809b00dc00f8b4700022de401291b1248e29f491782cf06ea24b40268101254a44a2026c03725022e3435f82af1726168c433836d15ce0b74261885716c9009601b8001168e00dc5bc855b0d62140c36b803716f20dd449681af204e0db421d401f8002007c0fb89d3009a0004012801f012e07dc0518a8f024a032c07081270d4e2e9a093cb9f1746168c5a88b350dae3c2432a85cd07c20ed47b2815504cd03867c583b516a22cd427e8481024a41d2065c097173e07dc294812709522e8c1e783c70b4635440c1821d2a420994779826f174e1cb40a08af28147000400f80970196007c00081f7012e0094098813301461a9c77540a3803e00040fb8097004a04c4070813301460ed42ff8b9d165e1b3c99b40a38002025c0fb85cb0b3a1a9c0514133819617341da813d0bfe04ca0aac2fb1b7504f636685ff266e2cba099c4fd165d04c6000801f03ee00940268529095200040fb83cf1aa200541834127824e169c8db8d50814746b459b8a9122aa4dc41344025804a028c52d8b50814700840128001003e025c0654025814614ac5898001003e025c0fb802513a611d438b8131161e2cd45c18b9f26320f847b28e44826314ac0fb89d30e2e2c4c23a8bf7012e17fc5858b2f02570ee499b4025804204ac09880a30a562c4c8d68001003e025c0fb8b35151e2e0c5cf8125174e120435a83e1004a2e8c2d1813d0b9625640998db6827b0f841da8f6504ce0bec6db4025812e2e7c59a85a71f1646e41e28025044a2dba095c02101462c4c000801f012e04ac2ff8b9d165e2a14367834e82670bfc17d90a08263008436b8001003e025c0708655014646b40fb8f0902622cbc1b08b7c82632c4c29581310b96256476041318a562c4c7b28ec081c30004095801e8147000400f809703ee274c0708001009a007c05181f70bf2274c38b8131151e2e0c0928ba70d46140c35f812b184a46845b78937099a0ba2098c0a30002007c0fb804d13a6025c2ff8ba109ba55ea095c1f71f95028e000801f03ee274c04b80a301c32d44065c5ff1695028e0268001003e07dc2fc89d30e2e0a040518b830a0613ac1be8e9481471b5c000801f012e) (q (ReplayFast.packedGroup 6 0x2de0f081dd144200244b940b383c23e1a057c5530ace507c36d409b959a026c056c60b1579026e56685ff158a169404d409d8bfe2b1204dc6192af625ca04ccd3f0f761a1c3ed9075081e199204ac1db0b8d024e54c8091012a201404994291596404ca0f409585ba1d943e5926d118e053c1328c6f1596189c1ba89d681270dbc54c942b28521b84a0f855321b5024631d863f0c822b2c43e8ac48113078416e826b209a1efc3e387430e9a47dc1ab407186e6288202bcd3d00ad016e004931c80af0dcc98e404581b255b201ec03d001229cc40980bb042e2de402287c70eb6015c00589fa80af0784000830105b62ad2022c51909122a34022801b007a002453984b3076a085c5bc800b13f607849ed8ce5209a1b0410f8b7f0c9a13a2022c03d001229cc40980cf27a900f64d7803d0696234a01ec5dd14e60ccc0008ab4806f2c74775402989821312010cefd12e9007e164842a802f1a8ca404001802e007c362800105ca4ef401085a520d2513c0c68ff30b9a00fc04980890035008600f800105ca005c9de80571ffa115c11181a50616341418f4017803e12f400082e500120be4186802106e200a400b811706e6158c29084d71ffa115c2ee810b019a16ac0e7836b13a6432c0b585cb003a173c16881951de23ba46028bab01fa4d5438d872108661c243b08351032209141258cb31ab602547cd40178002007c01080170052002401e8036802f000400f802100521b142e68017107e0ecc719403783e603840c6402985ca002418581f30406038426340218052000200fc0210d86007c2d2800105ca4434929804103e62ffc1b88009207a57d404c8a230166116c04880b706e634140ca81a3063e01dc66c852f0b2a44cc650865310b5007e01b800100120084022805b019a036c8a086c3003e0064982401f8002008436180370012011402d80df05ca2d4c00f405b806e00040048021008a0b9447c800105ca00841858009006e0114682831f020e306200fc03700020024010805b008a033406d87f92282037c00e8373017601c436182e5034a2ffc735885314d6390c00f83712b69007e01b836b04320dc413d801e80b70084000809b00b60226172828280b7000401086c300b6022404d82e5034a3c1c18485cc8137000417280210112568402d82230b4a1b0c81e80ad1586024c1b980f901d1024e1b98c428113000400e808900020b9401088f901120084361805b00020b9418585a503e6341418f8091017d022602d80890042000417285a50d861a6c185820303e6398c1b983710a5e02748408091032a068c2ca40898002016c172830b00421694361869b0ef615ec10181f31cc644cc2968f2d1a0a0dcc1b8830d013a420405980b7011222f404d80b919a9016e11d800080af00dc00080090089008600083730041013659b8b1b163e157c62f402180420004184804c80a3319407f404d8042000402680510012015c02d80db2a5901eea0e80ae80b74f2c9e385ca80af0dc4abf89d30012365c9e5844b0b9612c47b2805706960aec46188df07c20b441194057937a267c0e9910109590146000804d004204341a389d306d602ec00e80092796172c87283cd0a5e01ec45280a9278212ac0de81cd0436234c473841911850086000804d06e20b94185805100ae016c04981f304060dac00e800900424b246a881db13e60404a0e80f50d42040c27e892101a627c2081c4fd15f9024e172830b001252d4081908080b70004172804d003a014402b805b01260c2c0f9820300120dc41b584f9004204069648d5103b627cc05780f503b627cc080811516aa04ac58841158d4227cc3fa879305760454490936d1229045635087e70e960a4436a87791cde2bf45688e0d06fa05d41cb410193e204ac4f040f593e6247457d89eb04720aec73782d1176903ce674891c815f26244ca812b133d024e172830b040607cc1b88009044e163c09e90810d221dc202dc05100ae013400082e5061607cc1018d5106e20dac00e800903be024c998805a8127013400082e500ae002418581f30406280c84080f50d22024a02dd4cd0042195402d872d0c3204e2049c7dd0ee1015e028800105ca0134185820303e60dc402b934301264f0404ec02100020024172830b03b60dac00e844b13e602bc0e6809d0d420d2c42d80d3857639ba049c00906d60074010807b93e60c9c30c80ae80af14bc028800105ca0134185820303e60dc40048c1b07923d9403d82e500120c2c01082272592015c22582d10ce230e42c88093133d01ee02b82d700f61f7461c407b80424bb4193405180f6000402882e50616002408394b4817f4e1c2e2407b80020134028852b05ca0c2c10181f30012398ca7184b5026e040c73f40518002013402891330a5a0b9418581f306d600741b8800900ae089c03d82d1046d02e61278c6680f7008414c405185ca02e4185404d80020dc40008009006e02fc1a68037009a2cac000801d17362d1c02884fd0d9a02ec7064071806e01c41a68b9b168e2cac20c8b7880e326644d489b70832263a028c03700020024028804d00e20074172836b061601ec05f834d0be6076c3558c27125a2e345cd8b4715ce0aec737815d161211cc34e811516ca18ec82440bf804226d2026c07100020074026800906d6365c06f837100f6225c9e4956c80f7) (ReplayFast.packedGroup 6 0x1b340ed8e6f153e24f402b8aa915620b540a98ab5276a135c556410180020dc44eb801d159e1a5c16c86cd0d4232a43f48acb1cca1d0c46382650c6618ec7bf9057283e040404141b38002184c4b94117822e02420d8c0571561049e16d83b919d9024609380908353000450f41a58d3e39020c9c3e11241064600c8013041901e6a008078831300045518331066e290c004898c82571aa40954183a92e15ea052c4ff014905d62f587731b921b24455858b000d01860fb85cd012e002c1b683b52af6167402c8fcb06ea21ec0048281001a020c6f085ff021a3a5459a8061151d057600095dc82af17fc50f415589fa4412049c37d0125052627e810c828346bc547413d883a19d2041c001005a020c00489bc827312144f141378d660e0ca0440838002020a09ac00115f104ce351929882571adc3578ace824f002405641258002498208fc90d018a2aa2014c0291b1d04562ad88032295043600085e914ba0cc4556407980f229f2085c0112ac9017e02f8f84820f14d42bd41038d420d82080cfcb1f1601040f9820b19ed03e60ff89d281a700041c740d186d63bb2050d20b0852034c338920b0142151c06880f924a61694020948d22c210ac32694d481f3034c07c866921be406207ec20103e2006a07cc0a102ce034405080b901a619a432e9053214603e40b28a9a81f30a6c0f98b1481e3000492c40d181a6171c86f86688143034405091452031034690585a7085502862a2854303ca034c33490df053628742e283a3008203c4074819701420b441bb881d031e034480c40f18536002416840e9a63e0da2070c851109e21740ab884c81ab034c338866921be17142e38f43008203842b580d481c3151499940d58536152c16881ef175d034e05c80d50b4e3e2c7e580d31e860e8c23b8e47091645140b380e10d5a03a4a1e809a81d3532c071d0530cd5038634d8e97016a54e206ac42b2096486a069cf8b1e8615ac23b40b9a56e3d3c7c585771e8502ce00e86bf24b102be000801d24b102b60008a8a813b038c06c80908137000436340038852000a048c0012639022e000802c80eb0dbc828407183920834004914680af015c55a8071159a1bbc56784251bb22b146118aa900ea2af40698091183d01d603a89d700e22b343778acf0d9a10946ec8ac50b3e02dc1de855680eb01c456680750dde2b3c4868057156a0db4005873d155a06bc63a8c23155101d60388acd06de01d41ba86fc80eb10940388acd1bb22b140588abd0b3e2b3c357836f153205b41b98a2105ba009c4eb80b700ea2aa4245872f231a154c39e93e880eb015c55a836f15320b742128071159a376456280b1157a167c56786af0da602dc15c8c950aae1ed423f83b5093e23a202bc42500e22b346ec8ac520261c04721809b155a047c1b989d7076a015c1b78a2115522a6437e848101622af4059859f1aca1efa038c0ad084a169c03882970b9601d41b794ae80e30274045890d06de01c2045c3c915521a8404e8acf0d9a022c55a9067116102762128efb01390246245849115522ab42ad84fb2296055c40583b50f72205c759408b812210946ec808b159902460b6846101360a7c34a85a71fc62af40b6809b159a1a7c2308acf0122404ca0f8d6681371094380871e811702b405789d70136022c558836b003a2b3c32f800905ae275c16185ad2bf21cf41c78fcb1cfe2f6c91f82eb23c22ab204dc0af02da0ddc510809b0b5a49647d0910d1552495c7c58a0303fa031415483b528e213f455640af812e02e204dc6cd0da22b3c2f38ab081331a2412440938d461b4c31f867525321fa440287430dc214dc93640718e7a2b3c54c816d06e6288404c809b0aa6024c55a855b155a12447f18070813702441b98a2105ba05b4a1086e104ca20143b2926d029e31bc038c071004e275a04cca9906e628843518acf0e7a1b4c54f809b0aa6026455a846f215a1eec3f494130b023b2c27c88050e8612440a781b10dc23dd42a7889d0c7618fc13284171d8e2b2c3ff8aa92a0e0f0455e409b953e0dcc51086a30da6026c55487e90e8649b40a780f100622ab204dca210d461b4c8a2814f01a902662a985670ad22ab4567851f0e7a4ec455494e900b7016ca17408b803a022c567807106d62a62045c0090cbe0a0416b8373121a25cc15f801d06d60e3c39e808b153e3dc40348cbe81170a04212946880e32b2c3058abd013601c454f826b0c7e1b342ff8619158a25cc2d28fa1001217145548a21235a0ed404c857d104a0b1415b826b0c7e1b3480287e70f763f1428b87cf100a13f40459036813701c454f863f0d9a17fc56285a51f4217145549067076a145a038c071156a18fc13580af1fca1f4c3a690fd03b6026a057c26b0da6105c20e8ab11f3e507c0578aa90d4234fc36a8c650d121db42a991cf06b902be245872f0a9e02bc0a788050eca1f2c312835c813718fc7f287d10f961e143ed846d0bfe1994562828922120ed421f40718136275c038890d08de1b3c16180e10012288435190bf271a39bc1da863d03b6442456240e1813601c448689d7058601a432f86cf086625cc16b80e1048e39ba070c07d1769036e35187e680e301c435186cf13ae0dbc54c87e704d61d2c3e788fd158a169404ac0951cad034e31d8647017f0a2c56540b986e2496204dc65f0135))) (q (q (ReplayFast.packedGroup 6 0x2c41b986e7040a3e9c0008990811b00bc02180f3264a0232079c05501aa1a5c294803b1f2a16942938959005a0ec42ce800d00aa02ec29480d50a4e13e4017802d0106526c07982f90d9211a409282f9263612943c8878b0f062494000831524fe4a4456540f380aa14a406a80832a5a0154294852701aa00b418480d714d228f45268a5d083a0ee41f08e30811b015429480d5007654b434b8f950b4a149c4ac802d076200bc021800d01064a6c67480f31266248c48a8193083a0ee4718408185b6099a01dc03b26a202342e6403b8b52015429480d500864e7c01d808101624ca40c7408180aa169406a804113a6020c01d85a90a524e7c29389590b5600bc02181430332057411380810c0e23d2074cce1020102b6a6885c680ab011c0218594805f011c06a8043015a00bc2e385cd0d2e1a3c01a8f95006714a42ca402f815a011c06a8043005a076c7448d05006610b433586710c7611a402a800903ee00bc2ca84f92a16149c294800101d2003406180f515fa2bec37c8a9e81eb526c000812f01ea2ac40938b1e825f00045988127159503d620e8caf1cce320c3d2859d0f0617141da939a8187035c5348a3d13a2293452e841d018503a6338802d001a11a406a802d293603a44998923123a245497c892081d300b498d8001008e010c2ca84f901620214930868f075d02b63fe87130b9901c683a80f4808f15c40588071015a03a492b802d01aa029c13c8009008606740d181a106ee0da434b80470b8903a60389257005a029c13c80092a5206140ce81a301d20dda023c047028e0242056c0710b1600b42b892570ce20b3c13c80090162470c0ce81a3221a494c1288f6f06ee45941b4407180e2010c05682d10ce206842c5902e820324544998921047a248a06ac04308e64d1405880d481c7047c51040d581aa11cc016910d238503560218473005a03543f8891881ab11cc205402180020082026d0750099033635786b516a902de2d485ca8137000493f402d8086169c016847325ca026c05b8009059e17143938669078a4e0c0d180b1033a0f7c1bb862d01d102de04d802d08e64d1416882a30059026ea3b802d805a3f2c0fe808d840603c2040c23526ba185a03bc33700ad01c61b880f0808706e4048402d805a169c7e59099008601c431b90c324120d9403b869b2a0a026a03bce63104500b601680718b4e3f2c2e280d51c8e44946fe804f83361f12016cfcb0b4e18dc14982d11bb23f0c2d38fcb0c6e3a2482986670012010c2d385c51eca3f2c02083b52412193c75084f9000202446a88eaf24c2450c016810d054e3b9c1f087eb0629010e021804f1f86199c64f8090809f01c40274043809e010c038d45702ce53b2021d0990002013c02185a703861ab47e585c51046519402089910ade3c7438981091d09013e32d80b10cda010e1b58fcb03fe52bc2d3818d0cb60e3c06a403d8a4e024201cc0e32a0d00161b5836f01e200141b5836d0072109405b8f2700e2064485180768073020401e958b000a0db41b5804303222924756804f29e207b401c804100663cdc2ba8f5b020100f6040836d008600141b581910e3e01dc24590a3025215dc046854f2242060c0a794d709aa003425a803d26e202ec917800d24c62962040c00506da0dac021819106be235403bd1d91e4a114a021c04324ee0302021c36d000a07bc13c8a03000a07f498f80c102d2010a002c36d000a3c9c04085c70e4e1a5c34785ab04f204bc0b4804324ed001603b80b7000a020205bc16718dd001603b8005016e059c96b89a2816f068c0b3854c802302dc55e400580ee0dac210835f0a8a013c0028011034603a2027c35f0d26010e0d18368800b01dc1b5835f0a8a0dbc210836d019a065c2b581a3034215d4002836901d20bd4021804f0796575c01a80ef82860242027c5750d2e0f940ba4043801a10843388449088e02440278439008614ac58980bb196e0702066c36b06be15dc8e18447254e00342a98421245e15d49b88439238611a406640e18a1e545203bc36700ed033658987f519f61e4c0c48b43238e2de2040c36b01e101de03b842501c215dc2b5836d00ee109421080e104f2020433491c30c76075c0ea836d227e154c0d181a10aea0dacacd93030d4a48bc632914281030db41b78077084a1084070958b0aa609e40eb8015002244fc2248447032e15d41b590610d4a033499d922f001a18ec33380ef09660204808950b01e103be00a801101de2c4c2958c65194224ea066c27903ae075489f80cc81c30dac1af40cdab16068c0d0857523121a6a03bc36f06ca0d9c2a68f510a9e1a44245849700ee11442298473032e0ed45a983d7002200d4066863b034215dc589852b1942051460980e080ef0db41b783671ea2153c24b83e509163c6c03b83df007611cc080c52b115503362a78695182a439a02bc117000222745108973003a2b3c36681b3157a0dc44eb836b191e0e3c54c82bb00ae2b2c13580cd20c639c495e8082819b09ec5ea4057800225cc1b889d705760dac00e838f191e169c06680570d422f6c55482d7127a0284a3340cd83e63f2a02bc00112e60dc44eb82bb06d62a6400e8c8f00ae012406683cf007e2aa4080830a819b06d418580cd04ee36720dac5a70d321a4c1758b2880af0074567836b15320dcc4868c8f13ae) (ReplayFast.packedGroup 6 0x4006822b0246000400e800d010604ac0c2836b07ce0e3c64785d3037e551407f41bf97a6175c5f041ab926a0e441c98d7a82971ad420140eb814e03c205cd0e10dd102de29585f90a6102861ba8038811b00e400e91ad0006003406b89d10d9e4a8c36a907514d21db4240911514ba28c40268fa480eb06741b4404f878e02da01cc04f00724a040c295770af2067c694404f80ea000c0c2842b2b0601d401684770cd21944001800d01060074000804e80eb01d47d083c9000644640d5920d1ec6114a03ac3c9005a01d422991df09724bdc7784075803a0f24001802d009a0ddc97b848b241900e6001868f197a00e435d86bf001a020c35e802d003a013e042810d011a07340a240398d1e06142e385c5197a000c00e8047086e06fa001c039288a482c7c583c90006511402780b88073169c2e2864f1372193c00e944524160b9c2d38209007200fc7e580751e02207451380eb231e541410380a91fde095c0a58195014100e6a22920b015e193ca2285a71f961714334820700722074223894d033e0282104c02d0a55081e2e28e810cd1081600e81248407002409242019d5e4d5417b407780ee3bfa0ffc0770e1d07f603b871483f30a1c0168f030a6107d617c810c81eb11bc9c687e71f9618ec3a581db01e904c60518131096907ce55a8503155907c631f864101ae07beac9808283d711c451d41e98d9a55420f2c337067e08bc1a680568397072c7ba41e385b642520bfc2dd02fd077e327803883b31b8c31841d7926e24cc31f893a816b02d467b41d58d421b520e9ca3d120e01a44e840778002074c03b8343069a206c004881083a70cec03b41cf9a7a0242026d20b009907362aa8e5d090a1ad41f085031721072634f86d480ef07241988821001201dc40a41cb8eda16120e4c001104d070e00481a88383007404241ad922a06bc581414790da051c53e41ab8b5e13ba0d1c5cb034307dc078414383b6155a08ac8f5035e26ba05fd41f0a3e2d5205ec6d1147d01fe2b892d5268901762ad86cd00fe017428190ac80bb01fc219846f017a1914321857d0cbe02fc23d8115035606b40d18be3033a06841c18bc900ba2f1208ac57d017e01fc219865f08f611bc0cb8bce817f01fc219846f0afa156c32f8bf8817b140c08a407f80fe1a7c2ad908e80ff02f405f84710a0601fc275838300022ae205ec1c3017a02fc0a184bd0afa020c0e0842510fa307c31d86910d32122c4c08b1308d204520e0c55b03921ed40e041c982861b343d093fd29562d9205fc1c30286156c0e48383000211c4281807f022a160c31d87b50f4252ac05f8ab08393140c23884ea838b140c15241c38286197c2be87170a0613ac1c18001153d050e3668142838311c42818582817b140c05e41bf9dee0dda002c0051472021c1e48d80837b15649b741b787064d2a0dac01d016102f623880bc836700044b8833b1385066e53b899281db000407641938002496a03bc33f00ed0136026842a832300044b3418d800229d20bac001228505760009306828f000491b40cd8d52033202dc00100b50516000831482871414286412f8da22a9a093c001287104060008e5881eb541c079c2651cad02661be809881d31d4c4d940d5882e1ffa01cc0391f95030e81c908c810b000439f40538d461fd2021c1a905f2002403b89c2805f00bc5148001008500be0048977000200ba021c331152500be19b8a92803f15a40178e8b001a00bc2b488ff232a014c5828043005e15a474588ff0d76124400f802717160654922819b0a9a11248258c9d07e6185a00fca89003e00741bb4053805e15a47458052803f007c34c870c803f010c01786bb156615a406a801f0892021200fc0d5005e15a474586bb003d010e00e80c301d203ac245804281d3030c0178a532396010c245852e81ab15a401786bb26521532061c02f14a614a42b48e8b003a13e4021847f151200346f080bb20b20492021c02f0ad2465447f402f81aa010c922802f018611e2017c01d236a00ba06ac5690dda4674754402380462482068c31b0a521922061c56908c24b9432b407f8c7e0452038ccdf00022a62008c01113ad01562d08556809b0014218402f8ad24344353802d001a020c83f85fb246d00b601780d5009a00b42b58548805b482c016404d8916208a016c0d5005a10aa023c81d01e100ee4e38001045100be0488001005e015429480d5005a149c01d868f0b8e171405683d3001a526c98d83b503b613e402386bb016203c41b880d100fe01c403d4047805e0154293803b015e1b1a017c03b0d1e171c017804722c21fbc2f28990808f00b402a85270a52035401d868f0b8a02b41e9800d29364c6c1d083b509f200bc023826101861aec2f786670099030e01d80c3005a0154293804700861b1c3768fa70b2d030e004802d00aa14a406a803b0d1e171405683d3001a0e849aa9019005e010c0cf81430c9202c494086e5045a020c678808d801a0c5493f841d238100ee01d80d500aa14a4411808d0d3603c418185c6811b011c02a852701aa14a4411803b005e010c2e28eaf0012171c05683d3011a456c0a189c903ee0ed40ed84f90d360b6402380d5008600b4006859708d203a40618ced02490236023836f01622844a49403b80aa14a4017804701aa00b42d585a5007654b40468a8106ea)) (q (ReplayFast.packedGroup 6 0x9ee0068ad884ef00345a14273801a2972137c00d153d09b60068a3c84d3003457e4267801a2c3a130c00d1605096600688f484ab00344944253801a28c2128c00d1441093e0068a4c849b0034565424b801a2aa2124c00d135d091e00689c6848b00345054243801a2ad2120c00d174d08fe0068b10847b003457b4239801a2d5211bc00d170d08d60068ace84670034579422f801a2a62116c00d152108ae00689d6845300345664227801a2442112c00d12fd088e006893a843b00344c4421b801a27c210cc00d133d085600689d0842700344a24211801a241a106c00d12b9082e0068972841300344e04207801a2482101c00d121907fe006899483ef14541de81e12519061e0068a91030e06a20fad417028907be24581448143028405841ed98f205120f5d011028907761f48f5b1bb1059613886f6801f003c0b241d9882e07362a48144837345140a241b5838606ca08ec2e30239022e1ba809103760dbc69e808b026a06fc0f08001191e0be40ba89f3024a06d42ca8553077a4ec433d8556836b0be44f9809109f2149c0da81b9021906fe00091cc837304d409283bd09024bd4951809b230205120dac2f9017b02f409a408b85f204d42fd808b250202f20d5c6a30fd1064e8ae8144828f11ac67d4135826a00240a3403b801200ea00fc01f0289060600881e10b7a278c4f84101810a241c51894ab14b9006600c8d50815b0c6ca71400d815a18540d48193001a02b44e98603020225ac2d38dd90c9a1fbca6a4101830202b600680090326185405681008327183c0c941959fe207b20c9c86d001204d20b2c56b02ca35e20c4d3cf0121061e31f80d682ab1df40ff41318c7619040f740878a5204c2002c36d009a00141e4808701ba04a20a2c155028905fe1e088f30c9505560bf800902a905fe000800903ca25a20aac1e5134d052e1e0855681ff2bdc579863f15dd03e61899392816707ac04240ad81f2000400485df01fd01861b880ea80b7168c0bf403180c2000c00f801d00b629a436880ad147a1af452e8031040902b602d80b30006018405684730ae24d140ca8f4e815b00740568a7d017b182c0d440ad8d7600b400e8081a65a06a2030c0030d760074030802d0639018600e888880b70d0c05980811f96000c040802d00b602bc0fb801f01661af4a4d86bb0106081400e91ad0d1e3e2c80c83b5295a0dbc0c380c5094e1e3c69b814480b7016c00180810166007c347801d00c23f2c7c580ad017a18cc7bd86e3037257ea05ec2951e0101860018081017a06e437280610d761af41f5802d01060b4c10483e1035502f600180810166007c7e180bd1d023e2a05ec6bd03ea000c0dc80b301023f0c20b8003003e1aec04182050b2e154c0aa87990f423e440c940818166000c05e864f25a61af435d80b3017a1a3c3278631141e1afca808e5f0312020c10295c907a20f846e88beb1c6e17642fd8080817b1aec3824081957a02045a340b38d7600340598083003a17ec0a340b3840e000c016808d803a06a2001c0030c1e00744368003011a003400e81bf0351023600e86bb000617f40454003839a02f40018535011a06d400e91ad0d7e2aa40d886bb0106168c36786bd0d7e2ab424086a503ba0dbc7a58a988007023405986bb010606d400e91ad0d7e1a3c0e68aa9156a2a7c0a58abd00062b34abd89d703b21a042d180f51595076623786bd0d7e2ab424086a5225224341b78a990da63d2a001c6bf153e052c55e86bd155a1a3c2e28003076a2b2ca5c910282971af435f8aad0d76020c2dc859f078231ac3c8878b0f86052c2e08a9906da00420e6c3310119062635e801d021902f635e808d0d76020c0da86bf0d4a02f40e681890bf62de20e6d49b04262c6a0c4c6bb0106062405e81d9039a1afc2fd8abc83b3167c2d18b92839b023416d80bd03124c6c35e949b0d76020c00e91ad0f121e4c2618b1f238e2d9205ec1890d7a14ac98d949b011a02cc35d8083036a00748d686bf0d1e171c2e283eb04060ed489d84a30f161e4c3cb80bd039a2ab47e08b4e839b0f8476c8dd70aaa17443c48ab0817b2d0c55a8b5d017a2dfa0c4c0b30d76020c0da86bd0d1e081c0c4852b07d6000c5a88b6f17060f843478555039a105c0ec8e48800755ec0014189840e1af404686bb010600748d686bf03122e0c5668b51172e082c5b7418983121af4a4d808d0d76020c0da86bf0d4a1a3c32795010a5618c472f8417141e084c1f0821117de375c7258ab5041a2de2109caad167a2d1c16d86d10afd08461f081cd1d862fbc6eb8b65156208362ec83bd05b6369a0c4c08d0d76020c00e91ad0d7e1af40c48b1b15522c7c595820b85b6167c26142098d7a07d2046c08d003a06a4103c6bb0bfe020a046c01d149a1afc51081b50d1e081c1048a7d0b8a0ed404642098d7617ec0414207803a02cc35d80830d1e55ec8cf41b183622b2a0eecaad07ee24320dfc64f000609cc0ef41b58d7a2c4a0c2cae703c228c205ec5a3017904ae00e8009138e07745cd412388ee2efa07fc0ff0002079419d860312dd03fe07f89510c763e2c1da801d007606d4016800103ca25cc4d788f5022a25141bf921d100a203440587810ef21ee41cb82b50ce211a42c48ce309f2523c68e898881ff03fc3508001001a020c00e803b03ca270477c897281ff) (ReplayFast.packedGroup 6 0x50615e8211010a06bc36a87330fce1e0c0a7826d03a605f414280850372050400c8287082e05420a0c08504e602949d5907d02810a161088085050a044c1394285842202140d782bd0daa1ccc0e9817d017609b410a87bb0fd21e7c3f387830f6a0a14127829d23d24b440a0c22d0006050214ec211010a1eec3da853726824c02142c21102a214dc98084f910250546235844080bf084404281af057a085414483530da64a643f086d50eee20143e087330eda0794172822d06fa318492a888b000209cc16082510d66398417187d9243a1f7c88a8265054a0a14166855d0c76017c0a78151053a02640be950704da39dc09a84a10ab200641438417073a4a7a172c6d306a602140d7800300e606a41369255058604641aa927485af00640f780a485ab07bc2a9917109f206742599313053d0b4600f8085000606a42a982c5014a45c2164c4e71b810af61b682530da6003c16886d50eda084494c87b5010a0b2415e819304e60b542a9850326010b5600782c905a20db412986d300061b543b681a904224a6404281af057a064c3da814503de029487642bd86da094c108815305790b46007836d04a61b4c108801f02a61b543b682bc85930db412986d30daa1db40a782bdaae209e215dc53509350ae629a842c82d714d40b541458a960512153c54d02890a7e2a78144850f15440a2419b884a05120b3c167028905a6210814482cb15ac0a241618aee05120abc567028904860b48144815b05840a2401989220512009c0ad00260062075c1e5050d030e0008156812f1a841ec406f835e540a007c0c30352003c31d806f01e1003e04b800f245e08b41b6825306fa551204bc0970459030e007823c812f1acc13c405d883a157c061400f86da094c11686cd001e46b402e802d03521eec1be88052352020c04b80f0801f003c02ec25306ea08440758085045a06a402e82a680eb066c041400f80ea003c0b285a7236e048404841658c22024203ac253028a0af4116400f845a003c04580eb00ea06a436680b5235a1eec402937704f102d6ad9811d012101d6075822d010a0ae40a280b52b66474c03a9163012102d612780eb035208b4042800f01161b346aa8805157e0a9a007c375042208b436685a7001e00b40428217197a0a748d69514801f169c8dc8375042208b40d4836d04a6003c04282b900ba0514139842502ca0a7c2ed80b51ea1003e1ba836d04a6169c8dc8211045a003c15d8144842f021427c93410a06085c13942bd86ea084415dc37d19920a9e0058272801f44d4007429d8aa615642ad814518f209ca040c1a9017a169c040423d8c1604d2040c60b197a04d2039c08100e60a0427a407380e606a4045863d01060a0415282530da608f48d687e90e860a7211ec1a905020a9412986d3047a0a767308278847b1da43b6874b0392395c7d9813480e70a04152808b0352094c11e86d3010a0a748d687e90fea01cc3a187c90f72020c727855326823b8214ec809026a3e84996423d8116094c116891b04f1027e886808280a300b4001823d05f21a8c04f82a7053a3b9c02840b1800602c215cc27906ea08441b68bb104a509e6000825084bf000c16942578d46074c5df41df85f204920b1c14f24c5047629495ac81df00240c640b9842202be19880ec801f0594007801a80eb0f0c23e94a680b707941124039866209ba001c0030002016a001c36d0576000c05c928100ea1a5c05786710072095c2e382ae807310340579281023a01d434c83ad05ea0bcc1b7825f007227dc0774039803a227c01c915a80eb02e49c181df04f2058c1c5807483bf02bc92b82bc82c70e2c375411d81724e0c24e4003800600e415e40b986da4a0415d811d0cce02e40018039055d0476a829281010604740b182b88227140c0894163815e495c060827902c5047615d847680b7016c04581df0579029e0df821480b7029c00e82d100b648bc08e82dd059208ac008851085930cc408ec01d00b648bc16880a70592094202dc2d1014e4a0404185a30c3a007401c8031235a016c1288215054a047202dc039037e4a04041801d235a00c402d42d1803a4fd2053d281015e029c157c2af02690b3e16e82db045d0b2e12882530593570c10a42c783ca0832162c57302890afe016800c857b04d42fd928101050aee9408083005a0ae62fd8134856f09b40f0887282b3056404842b183ca091a157c5fb01050ab61058247044a13cc10c42ab83ca07fa150c55311aa0a82154d08d0219093667d808482bf057c0a2408b8002022c1264209900a3b12045c1e50662082400480d6801b003404541bf801a06fa01dc00d007504060068100830300340c04131801a04c207fc00d01fd07ee00681fa836300340d8412b801a04aa0c2c00d030907c600681f083a700340e942a7801a521a071c00d01c5075e00681d683e700340f940bf801a02fa08ac00d022906b600681ac80a300340284011801a0042038c00d00e1008e0068022808700340214057801a015a08fc00d023d0506006814081070034041407b801a01ea152c00d28650a8e00687168543003438c429d801a2d0214dc00d13e5079e00681e6804f00340134299801a1cb214bc00d191d0a56006946e85270034a14428f801a4dc2145c00d25990a26006881e850f00341a84283801a2d4213ec00d1559)))) (q (q (ReplayFast.packedGroup 6 0xb4404280b3015a064c1538273014a105c8168fbd208902b60a780ad2ae2094a10bd1ad0fd21d0c1b782531cc209947328217045a04c490e4217849e46b43fa87b905a21fa43a1801f010a0dbc1299571029e0a9c20b83b90ffd01be10880330aa601ba0fec2030486038c08791f883f73dc43518001035202bc19881bf01ea043c16182d3176d07c61dc8c0880b7002402d414b8cf61b4409a86b3024a00440a541c9891245d20e1c37f04a106f615d869a83171b442ac91e9037a062c20b86b881eb08ac11480f5048506d6241820481eb03d4137419da626056209cc26f027209a200ac23f002a487413741958902129a0c4cfc3011506160f28181848e00240ba4179829e0a9a0a1c1db221a00420a0c035177d043e115806904dd04060a08c6481d708b41398097049d01061de8134807f443409a4035835211b4136401584ce18fc11f4007800e00541e48478802b04d43058007038626ca003c007007e00d400a90e30121005600383cb08ed001e00a80070d5a11da003c015000e3ebc0bc800901d611a41da8f7d143604040168135245e553c7b594c31bb2022c020836d036a0a7c0ce81cc80833764001828f01162eb413f8041053d040600a84768083168400481b5187a155a00ac001000e05e4004800301d60ed41e4844708e604d49178dd901160a3c2d080151efa02fc50d8183039a155c3f087f50fd21e9c020836d054200440808485030200ca080d2ad0471010605f8101059e1bd424281fb04ed006e09a85a1245e155c6548184802b03ac1e18179002a087c0c4401581d61b0424483c9026a111c6ec808b0b42000c14783c3000e05e4004801523f619b200ac135002a4f3c1da8fad0aad001e0bc80eb000e0f2c1ba810f008208840a1801b1ef9043e825836f29b501061b78007079600d4075817900363df40018dd9051e022c1ba80410012065434886950bd6199c131401b9daa11da003c1790012000c07580070442087c731810f0d82006c1d18dd901160a3c1ba836f032b028491781350b420b2c16792fb037d043e087815b9d920242087c0eb02f2001c10f82210012006c1b79492803702841ea801b289611cc22694510a61001e07580070d221a5424493d6800f02840bc80eb02860e847be8e9f1e3e002c76484730e26065412e80072676188c27485b1120a043c0ad85008287028409a8179000603ac1da91270bde022c14786670b42050c12d41b58b421b442ab87e7056e1e0c9cd417982f204d434f800308d20ed430982470d9a06d410e80f106e2084c85f837304b106d600181350d3e11cc078800104920dac15681b38bba02420d3c055011505e6016817881d703ac1578179879211da08dc1ef096903ae04182af012200b430385ff03660f3c92b8d5081af0a2c11b85550471017e0f781cc80670af410a805f01ae09b40e980eb03520b0c0b886d50fd20a343bc8e6504ca046c92a81a7000202441288179045a00cc01886e70c7611b49c641798352487431d81f082370af410a80d700be05c413682110236069c04880330b2e093c234926e82e31b34368801f0459046e1bc80eb03520af410a82c301ae074c10886d5051a1ccc13281790002053c1aa825104a60dfc1b4822d0d261baa075c0eb00060af411686cd00be00b409a80d703a609b40d383bb242242f2075c05f005a04d415e821501ae09b41088003045a1b340e487e70f061ccc9fe880503a605e40a7800104a245f41dd92b3082e14dc15340d780be035c0d4800325ca00b411681a7026a1b349fe8777100a0004128837f243a0e5c31d82b51e5d035e02f82bd042a035c00f86d120e61ddc075938d08d2165c2c981a724aa0de404886eb0a5200c2075c63b0dce00c40e3809081af0af410a82c30cbe035c1088289045a1b3436a87e90ef2399408d81870c8619140988265051a05c4032925503fa0dfc08b876101d5046e90e827881af017c06b811b003e08b436687e91cca05dc13c4141845a06a431d81870c8205020bbc22d03524874889863b030e0506041819b1f55046e02f80d7035205040d38091023600cc127411b857a085402f80d703521b440a081a70122059c11687e90f3e046c7da855f082e09cc293859908d24e3431d81870c163f0c09a41678b2e00cc234803126ca4e320a0c211057a41cc3bb86d100be085488f925501760de4000809104a20dfc11686eb0d224b0c01840d780be0af4108800325ca4b64239822d034e13e436686d50fd21ccc3cf817902ee018c05d8f3708a20ed420b8377042e3aec2a0824f212609ca02fc211010a06bc02f82530282097c06b87bb0daa1fa493187b50e661e7c05d81e51a72018c0b381b5000608b41428559202a41ec27b84f90dfe093a142c085042e073422882d713d9085e0cd835e82cf08440a0805f04a6097c10b80d78da21b3c06b816702e5097e1088085057a085413681d324ea1ccc36a86cd045a000c0d4817d858605f20a0c2bd042a053c0a086cd0da21b3c11680d7000606a4161817303a605f612f807d176d05ce0cd82a68283053c02f8253042202140d782bd042a1eec3f387770e9605040be81b9049e0a9c0a2819b08fe1a6416b835f20b206a40b992551fa60de4132836882fb0844042817d0352085e04284712342182c10b813482fb1eec4028003045a15640a8d17d04f1) (q (ReplayFast.packedGroup 6 0x464c04780fb083a39746fb826b0435023e0548f5b03de0b540e6407f803a01bc00b86d3033e1a8c01a80a9011a04342818395275501ae024808a806b007403786d3002e15f48d687f50f72023401a826d049e085c0f883b908fe0b440ec87fe806b01bc00e91ad002e15f436b808d00060a8c01a808b0136049436987e90e861f843c787e70f0607c428783b9275642b4a38945f0ffe11148819075011e154c06384170836159423f87ab050e1c240a7959700d500d600e809b003a46b400b808d00de0d4c36980310b4e3f2c09281a107720354a564031847a023200bc003003a06a400b80310382022c01a8135003a48bc037819f003e107400e86d30fd21c0c3cf863b0c7a3b4404190cf0aa60aa201ac01d01360dd400f801d00de022c20e807f01060ae401a80fb8b4a1b4c3f381a10f06172c1da846d273500d6001801d0d4600d423c8bf280ff007c20e801d00de1b4c31e90b70f9e45bc3f382110cee03ea00bc031003a021400e80a7021e022c00f806f04d600748b780170f9e0de403f8e730135043e00f806f06a60074045821504da0a9420e8dd502a60844048801f00de007436981bb1a7a46b40da8e7d0aa6059a03fc63b0c7a01fc3744031838200c4061c1350bc6096a03ec003003a030a018c1c10b4e007c048800100de0d4c3d48f8b038e007401894931d5e08040de406f803a043c00f8085011a05f40e4801d02f60dbc03e87e70e961fd4398806f033e06fc0578069036501f60e4836f02f601f2087c10f003a05b408c821082db043c08c801d015d04661b781c8821f0004087406f800600740d4806f04d901f6001801d0d4601f2087c01d02f605b40e4802502fa000c087821504da09cc242811900fb00d403e8003003a11e412b4119803a000c0d482c302da00cc08c855304ca390473e841701163dec82e8078821f05ec0be80030d460cc4137822b021e08a41618053023239bc3c282650022373c20b841d1ef6022a0e4c01d02b506ce161923323f105f600e817d02b5069e0d7822682fb0dbc0bd8003003a069c10a81a903a605f20d3c08d047a1b3c04586d1003e0dbc0bd8003003a07ea046c0030119067e00e809a82ff0004117417b803a0db40adc25302430004a07410b8d461b543ad800104bd0426215829e81831a7caa2867d25c100fe00c8144804b0dbc01240158002005201ec24f007300241554025807e009401c803d278100e601f8025005a04d4001800101c20be405480390662038c125823500220f0436680c101d31a242ab40c187820c0494b87590f2605fa026c06904a9009601f80030002038417c86a3015203a411a86cd004a3f840fe40258152038417c8001007e03a40718203048606bc001823501e2042412580c120ce125401281b102421874026829e8213000c11a86cd04961a8c09a80110fea1f843c9875503ee4812079cfcb221a022c831808281d30cc4070403f807e0974070403f800200fc07082f902ea02a40708331047a092c17c80e30d46170c3c7875501d2076c9028409251903a6886821e807f038417c86a3015203a408480e30456080c121803f035e0b0c34282d9223e1f9c118814f0e960bec1bc80f306d1042607081bf01c20b6c17c80af007f02a410280e905f200fc36881b5024e4fca01fc2f9010a02a410280c50d4600641628193039a053c20b8109013607b404586cf0fd21f843e48755216e0c0404181db03c200fa084c06902f64b42074c7a90121039e2a982a681c30dac054824f042246b4019855301ce15b416280850da20382073c0a9235a00cc2a9824f01cb08b43668d55100a0542054c0e501510156045828f00a902a62448fdb001602a409a860b000203a41148011000608d4366810901ce069a084c0e9000202a409a860b0452000c11a86cd001600440d38489151a146400580a9055e4fe498f94da81d303a4004800b01520abc09a860b0912042404593f902161464546931f29b606a2085c0e9001202a409a860b0352039e05482af0c9a119c07341098212002c074800906620852084c0e9001202a409a860b0352000c0ad80a9026a168436780e900121a7c000855703c20422074c001015203a404581350c26082c00582130912204c25980bb076a078c0d9820c821308b435981c281cf0724054c0a901cb149404840a9902602447ce83c7019e02a440e80df01e102a605480910a4a29ec2e340ab815610ac5d640a981ca0dbc0728109015206640cf836b0216039c1e7804910863f5a072c00b01ca00240488ec906ed03960e880e501ba21820e8c0a903a1070e11681c3275a00ca12fc30103ca0b6c105412b803a04ac122425d85f206a2061c1a90186096e2fb808281870d4c34f84f501160004165407f8d76020a036c21506a601cc0d486d30186154c11091ad00621b9c31d806d00fd08860d48fa1043f17fc04140c38186020c7d0821506a601cc0618083003e1b4c8d681b5043e105c77d808b0d4e1b54128876d2229087e720801e82f3003c10a822d02e21fa43a1802d043e04d4019836f02f2536c157417984a6022c14a844325ce0d6c20b817880371fa473282150fb21fdc128867f0d5e020c00d84590115087e019837d06de094a10bc24f26824de2059c24f235a1fd43dc87e10f1e1f9c3c187e90e86399432f8433042e022c9bb822d003e) (ReplayFast.packedGroup 6 0x38413980c9002a022c00d801d0032084412791ad057a002c00b805b04a603841398481042a00cc2a993690f321ddc00080e3003e495401cc4fd01f1007e00e81af010a05bc27b801e8033005400e8125002a006c00e91ad01161b3c00c84810906007c01c80af021a05740b181928073006c00e80c68033005400d801d018e005404586cf20b2024400c87a900dd006600a801d021a022c36780c8802b00e400d800b002a006401d807b81de084201dc00b003600e400a801901161a8403d863f0076061a03dc07b007608b203dd369100a48740bf86cf0daa1db49b4880506fa19d4aa286e1082e19fc2a994d9029e054c15340198d42022c36786d50eda4da4402801900fa18fc03d407d85f205d203dc6a10d9e4da440280fb018a1a843fa87932a8a46a433e8083094e0ed49298037818204d200cc08b0446089c0eb837d24da024c33a86e1029e105c0734015803601ec00480b900721a84045800b26d2201400c801500f6002401c808b00fa006c350800b06da4da440280250d9e00dc90e8095006609cc07585530d62040204ac36d004a1b3c06280c9011b000413e4037847208b401b83f680fb0024045863f02e901ee045807b0c7e0ac203dc00b00721a84045836d26d21f6c36780250fea1e4c0f38665080a186420791030431006600c80398072049200cc08b0d42061431f801900f64da4402921d02fd01ee0c286a101160db40129369100a01ec8108001017d01ee045836b00361a849b4880501120db4367801b03aa1ccc0df814d015d006604581850d421b3c0ea81050eda1f3c0459369100a18fc1be81e520424bbc09e86e10cfe1ac420b855329b2053c143801900db0864004810c8037000400d405b803a01f4036813480370dbc00d82f900b60492039c2650c0a020a02dc00b00360be40d4801b059e016c039829706ea1b4c3518331046a08ac1618ca90116170c3dd87e90fce045c1188755100a1e7c3a59419010601ec21981b10286062ca99807080f7016c005801b05f20b3c039829706ea0cc411a86a30da608ac65487e90e8653640a788c704ca1f9c3c1808b04de01ec35280bf011a052c1648f7a811b09bc00c8145053e055c20b824301ea01043eb407b8da61a8c0ea81052a8a1db43c1863b0c823dd404182650b5a541c31c8135082e0f0433040738036002c786801b0d46016c36987e70e961fa43e4807306ea0cc4115826b1cae076c14088fd013e0042039c01b0d461b4c3f3874b01160cc4039826500f60dd411580110b4e025203dce5706ea08aa039d591043d016ea07801b80360dbc02d8252807f066c2d68fab0c6e18ec132813a80370dcc1ba8251001606a48d686d30fd21d0c73082650f7620141a98215054a006c01f8185026206da01fc1a9002e01b4061401b86a6002c042801b02ea01cc00b401b835246b436986d7026e05dc059826c8017000c03d91ad0036002c11680850d9a1eec3f488050e8602241b7825318c209cc0008251026e45f4056803e811308b48d680330aa60542005c001001601ec8d6808d0da61b543ad80990662038c66f400b80f646b404686d30fd21d0c8b787c30266201400580ab000605d4053808901610266046835300060a5c005807b235a076c0ba833101e60042046c00b003601ec0018121004a05d4092815d02060432005c37501aa006c005815c803701ec09280ab00f646b4001808d045a0264129837d01da09b42398003045a094c1be800f02e200b400d85531f9200ca076c1710006003c116802d02f2154c00d40998006003c0b8802509b209ca044c1e10112170404c808a811b01ec0018175011a1b4c055807b235a0df415f81ab0fea1d0c3c9926d029e031c253950f08fe19f49d68144811b00b403d800302ea003436680ab00f646b43fa83310f260004076822f011a0db4012827c81f7000414b40ab80f6049405583bd016302c409a40ab81aa02ac1da80fb00f646b40848003077a143c09a85cd1f16076c045828f27221f843c98755240a031403d80ae8213000c116821100661b340d785530a1e42aa055c0ab01a903ee03d808481ab01ec092400b80f646b4001836d05361f843c780d5205a002c08640d580f646b415e80c7818a02ba055c02d008100fe2a9803e811f069c017407b80120be400181e500ae07fc12386b306fe1a8436683710426023c10e81d50eda551431d8373031a02ac112802500f502ae36686a1222a559c04582650c6a541c20b92a10269023e1b9800903ca0dc41098003048e1b340ff86a105f2015c1bf86b3031a1fdc36a85530eda023c1b58224811f0b8c0f494cf0a0e053c0b9808a811b03140ca407f8336169c31b85cb08a641441b78f2480df007409340358156042200bc017011a067c2378035015215f400e806f0da6000c23a807f04e6140c04781ef018e105c7ad80d50f6a56fc8b881af0aa608440dc92f7076a1ffc5f684c903322f1206ac46f015215f43c087bb0fae2fd45f683b507ea14c40f5813f1751031e01a8017003a02340cf80a900fe09cc04781ef02c20732047c50308de04b48f38555090a4c3c339808b22e2105c3db8efb0f363b5c041407f802e15f40018475011a067c23780350152007403783530da61a8c09987f50f6a1f6c3d3807f0cca17fc305863b010604d435d85a50bd617b47ad8fc30116))) (q (q (ReplayFast.packedGroup 6 0x8413d82530d6212142af86a318ca39043fb863b082e0a5c7e1805101fd008600580a9021a0df4004800b0d6233245c786a30422028400d81a90a0611c485a401b8016024469e8084801b00840ba4009806204d430981810046003400d800b0152002401a803b04d206b435885032939002609a8613001a010409a8613003600f410e8009005100f61b981350d3e002c05480f7021900ee09a86130d3e002c054803501ee01b201ac1350c2600340204023826a184c006803f00760dbc01e8035004601061248009010900d601e803b06de003400d81350d3e002c054826904c206b401a403d807e00ec1b782af026a182c00d8031047e091401e824104460eec0208054807f00c41b680fa807700c407d4023826a0eec00d869f08d6008a014c01b01350036018800d00620dbc010836f0052000401d402980620dbc00d8029026a00fc0f0809b015e0eec02a8041055d00fe1b680a6805300a405e402b80d2029a014c36b00620036006801f86e60082006c00b0002073c01d801b006204d434f800b015202440068175021a02bc014815b0a5204bc0f783aa803700ac01881750016007c09a869f0152021400d810d006b140c83e401b8036007c01a8085035e02ba01ac01f0036002c01881350d3e02a40428211045a09cc28181af20f900ae00d80310041007e00d801f06da002c054803507ca00ac11d80298052056a01ac00b0a32353c1b880d08057002c23980910a52289200fc01b0062008409a80a7001602442948519003600c4054811d000205d408680bf0076007c2da83e50052056c13a8637082e066c242855f0349007e0f086cd00161a7c02d808b001602a4086852903de157c03381a908e64b64ac583de8037006c0e7800a803700c41b7802b007e006c1b9801f0062002c054822d04e6094c04282a518c2156c2818805100e1d943cd9107118d006e018802b007e002c01a801a807f0dc40074035801602a401880d7020e00d41b780fb003e57e40ee80d31c4100d60058373010100ae1b7800d006a0dd417c8031001602a4000810d02b6029c0428297005500d617c8056805704d416e86b1039600d4157401f80560dbc01881350d3e002c0008091007e0dcc69e801e807f002c015836f0062000414b80a9053604d417c800d02ea043404286df27fa201201ac69f04d6502401f808a8057002c0008031004204d41ee802902b60db4053803b006a07bc0f081750d9a02a408680910d3e1f843aa805b010a156c01592fb0602168405d808b0236006c27c8147013500ae09a869f006200840ba86cd00160f74014815b06da029c3dd88050152043404880010076078401a81ef00b6021436f914b0566119436a8733015e012c34482e105be0bf42ab91f9073200ac032807680b71a7c3f087550a524b0c25980bb076a03a4180403b8062002c05480bf026a1a7c0e14035801602a40188021021a05d42af848507ba00a40ad836d014e000405f8135015e0784366804b0d3e1fdc3f381a518ca0e441c0874b073e11743888e6f0522188420f806502a900a600580a900620084086817500020d4c14b8029006a33240574029800200c41a9838f052e002c0548021021a05d405f8091026a00ec294805b0aa606e40cc802880b7002c0008031052e00840ba80a9017e0824018802102ea1b349fe81348077002c054810d0d3e44b40424021801602a400080bf01220794004836b01be06441238225004200ec0f7811b276e13e408a949d0491015e0188174807b00c4122803d026901060348dd9287a105c1328787256500f60f0812b045900ee00580a90432332412c402f846600bc0478471110500e600b8003003a016c1294037801602a40864035890a08b4129821104a2157c1074023801602a436681c5004642f200fc00b0152007c1394025801602a411f8269038a098200fc22d010a09442798252803702a40f7819b0306066c02f401987c243ea00ac1ef00690046041829920ad002e00580430036006435182f9003e00e4008801506da0a6c36a83310eb6031c0384015802200e400f801b00321a8c17c80150c3a000419880af02ea029c08f86cd0b860b0c73787551ce209bc03882650362009409880970219004600c801503b600dc0ed800106623f2c008403780320be400d80af00321a8c01c836d05361fd43c987bb100a1b543b68015003e031403e833100020a5c1178f75235209940418131221a00da01cc01f0036006435180150c3a005c0008331023e06c436887e10f1e543c1da803903b6012402040398036006435180150c3a000400b833103621b443f08755023e01c41b680150c3a000400b8019066206c400d811f003e0be4368848320b200940a4401f83be006601e801b00f6006400e80090d42005400f829b0daa1db40f28057048e0894aca8c7700e6398200fc36b00331a8400a801b00160af40198553003200ec00b805b04a603841398481003e00e43c68d5520e605c40cd80a51df6128c1da807f00f100e600d86a1057a002c00b805b04a603841398481042a00cc2a987770f324954000803901c500ee11686cd1aaa201404440198d42006c019855301ca1a8400d80330aa60af4005801700b6094c0708273003202140528ea6803305c406440158036002c04586cf002a007400b91ad0032093c15e805b04a6) (ReplayFast.packedGroup 5 0x1a8c366800b004a036c3c1843d082e017c2a9824c8033001436b8003001e002c054828b020e36fc17f8d18802f1734004400d8006068400440078006002400580a9001900160028007038208da003c0090016000c0c280b5002d001600183750afa0024001800b01520014003800dab660dc40519579034202da003c017047d001621980170019000e001801d003d000e004801b005a000c002846d00850016002809a8007001404d80070056000a003c0070171000e0538009003600b400182c30085000e00c80050012006c016800b000607bc0038f8f00460084021402385a62ed2010c6cd001242f4737938d076a076c31f806a8037001400b817500060014003800b03de3e3c054801b04e609b404281d308d6048c07b401b8d46001400580a9021a026c07b80848033001401c40078012001c7e58003000e002c004801902be0c1a00cc003000a002c0f7819d053d001e005800303de002400383c702b1001e0018005000e00640af81f5032e50440c74019808e0022003c09d00150016005800303de002405483c9000a4bdc0228090800b0024005800303de40241e4809101e217e406780dd103a05a409440038012002c0548003002e001401680a1020e001c019803700461b4400387e90f3e39943f0800b0152005c004802d01ae45ac01092fc800f002c0548017001200b406b810700321a8c139826d045a074c0148bc12162494a002c003002e006c004800b01520014351827304da08b40d4805d01160dbc7b88f8b03a6001c0a0400580060064368800b01520014161803b006200d41ec82728077000c01cc01702e900d600180190da200141618031001602a43f483311cca45ac0464031801218ec31f808b1f960444a834005802e002400580a9050609041338485000900a600580a9002e002401680d7020e020c0149309011500a6004802d0106002c05483eb1ee20f845f88cd301ee0132011c017001200b4116823704461a8c0894021882e1b44004800b015218ec7e1808b211a187c00081388033005c004800b0152086c10a8873048a121435180058abe1ac46328e411cfa18ec20b81888007006c010836f0012002c1e486d10152000c0168fa103f2001406b8083009203340ed82c702161a8c0d580bb0f761e5c25d87b509f2006413b9301040d008600582210011006e05380210012002c054815b0036000c0168239045a035c05084850d463534111401b804205d40ad80170072006c20b916f0e96008c0d4401b8072056c00580a9021a1b4402987a7090a397429f8153003602ba011c2c30012002c1e4845300c60a440ed80588043002400580a90dae)) (q (ReplayFast.packedGroup 3 0x16000800b0012000c00286d7001e1a8c1b6802d0d9a02a43dd8805000e08cc13d80ff0d620a4c2ff8074800f001436b80030002003c35186cd0f762014004802d06fa068488680108003000c1b88091000600240308003000a1b5c0078007001602a423a82a3001a005408d828b020e3944198800103e50056003800306da002400580d9019e005c1e380fd00323f2c00a4019854611d400286d70006003c351836d0d9a002c054828b020e05ac6b5802702a600bc13d40178016037400480cf1056068c001400d800e0024001800b001a013c00b84b10196458a00bc4f9054611d400b83b50032000c00286d7001e) (ReplayFast.packedGroup 1 0x1837100060dd4003800b0012000c00285a7000200b400980910a52021c13886371b8205947ac40078016002400180b50001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45664 : (runProg 6 (evenMask 217) (s45664,get4 s45664 0) p45664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h64 h79 h94 h96 h100 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s45664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R Z5305 u124 124),Z909,Z909⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6715,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 Z2673 52),Z7700,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4789,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,Z5408,Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6896,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u79 Z520 79),Z4946,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R Z1313 u30 30),Z5732,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2246,Z7103,Z2246,Z2246⟩,Z3353⟩,⟨⟨(R u94 Z681 94),Z5114,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u32 Z1562 32),Z5849,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2463,Z7453,Z2463,Z2463⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4307 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z952,(R Z5325 u124 124),Z952,Z952⟩,⟨Z1902,Z6755,Z1902,Z1902⟩,⟨Z2735,Z7779,Z2735,Z2735⟩⟩,⟨⟨Z387,Z4816,Z387,Z387⟩,⟨(R Z1125 u118 118),Z5464,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2145,Z6928,Z2145,Z2145⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z555,(R Z5027 u124 124),Z555,Z555⟩,⟨Z1385,Z5768,Z1385,Z1385⟩,⟨(R u36 Z2262 36),Z7184,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3428⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5166,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5868 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z7504,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4701 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z981 28),Z5374,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6832,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2830,Z7816,Z2830,Z2830⟩⟩,⟨⟨Z453,Z4871,Z453,Z453⟩,⟨(R u32 Z1196 32),Z5499,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2194,Z6985,Z2194,Z2194⟩,(R u121 Z3058 121)⟩,⟨⟨Z590,Z5067,Z590,Z590⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5799,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2321,Z7267,Z2321,Z2321⟩,Z3506⟩,⟨⟨(R u1 Z817 1),(R Z5188 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z6089,Z1729,Z1729⟩,⟨(R Z2585 u54 54),Z7560,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4752,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5390,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1993 7),Z6869,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u52 Z2884 52)⟩,⟨⟨Z484,(R Z4899 u124 124),Z484,Z484⟩,⟨(R u57 Z1245 57),(R Z5570 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2223,Z7049,Z2223,Z2223⟩,(R Z3235 u64 64)⟩,⟨⟨Z635,Z5088,Z635,Z635⟩,⟨(R u94 Z1475 94),Z5824,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2423 u15 15),Z7337,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3586⟩,⟨⟨Z882,(R Z5266 u124 124),Z882,Z882⟩,⟨(R u36 Z1773 36),Z6573,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2655,Z7652,Z2655,Z2655⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z913,(R Z5310 u124 124),Z913,Z913⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6720,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 Z2677 52),Z7717,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4794,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,Z5412,Z1088,Z1088⟩,⟨(R u121 Z2112 121),Z6902,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u79 Z526 79),Z4951,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u94 Z1331 94),(R Z5741 u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u36 Z2250 36),Z7140,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3373⟩,⟨⟨Z689,(R Z5146 u124 124),Z689,Z689⟩,⟨Z1592,Z5853,Z1592,Z1592⟩,⟨(R (R Z2480 u46 46) u64 64),Z7458,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4403,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u67 67),Z5333,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6779,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R Z2744 u54 54),Z7788,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u65 Z415 65),Z4852,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),(R Z5471 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u46 46),Z6937,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u28 Z562 28),(R Z5040 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1390 u92 92),Z5776,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2281,Z7204,Z2281,Z2281⟩,Z3451⟩,⟨⟨(R u32 Z770 32),Z5172,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1698 65),Z6009,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z7514,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z986 52),Z5378,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1954,Z6849,Z1954,Z1954⟩,⟨Z2848,Z7827,Z2848,Z2848⟩⟩,⟨⟨Z462,(R Z4881 u124 124),Z462,Z462⟩,⟨Z1201,Z5503,Z1201,Z1201⟩,⟨Z2207,Z7005,Z2207,Z2207⟩,(R u52 (R u28 Z3080 28) 52)⟩,⟨⟨(R Z596 u92 92),Z5074,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1410 28),Z5806,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7289,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3528⟩,⟨⟨(R u65 Z843 65),Z5193,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z6273,Z1755,Z1755⟩,⟨(R (R Z2610 u116 116) u122 122),Z7584,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3801⟩⟩,⟨⟨⟨Z267,Z4761,Z267,Z267⟩,⟨Z1030,(R Z5395 u124 124),Z1030,Z1030⟩,⟨Z2030,Z6880,Z2030,Z2030⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z488,Z4905,Z488,Z488⟩,⟨(R u121 Z1270 121),Z5576,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z7060,Z2230,Z2230⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z644,Z5094,Z644,Z644⟩,⟨(R Z1499 u125 125),(R Z5830 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2430,Z7373,Z2430,Z2430⟩,Z3594⟩,⟨⟨Z890,Z5272,Z890,Z890⟩,⟨(R (R Z1815 u67 67) u100 100),Z6597,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2659,Z7659,Z2659,Z2659⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4131,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z5317,Z926,Z926⟩,⟨(R u36 Z1836 36),Z6726,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u52 Z2681 52),Z7769,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4799,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5417 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z6909,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z535,(R Z4977 u124 124),Z535,Z535⟩,⟨(R u28 Z1346 28),(R Z5752 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2254,Z7148,Z2254,Z2254⟩,Z3385⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5152,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5857,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2498,Z7470,Z2498,Z2498⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4655,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R Z5338 u124 124),Z971,Z971⟩,⟨(R (R Z1923 u69 69) u103 103),Z6794,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7797,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4860,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R Z5486 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z6942,Z2177,Z2177⟩,(R u57 Z3030 57)⟩,⟨⟨Z574,(R Z5049 u124 124),Z574,Z574⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5784 u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7227,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3456⟩,⟨⟨(R u32 Z777 32),Z5178,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1704 65),Z6043,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z7534,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4744,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z997,Z5382,Z997,Z997⟩,⟨(R (R Z1974 u110 110) u118 118),Z6856,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2856,Z7843,Z2856,Z2856⟩⟩,⟨⟨Z473,Z4886,Z473,Z473⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R Z5540 u124 124),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2214,Z7018,Z2214,Z2214⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z605,Z5080,Z605,Z605⟩,⟨(R u28 Z1418 28),(R Z5814 u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2347 u125 125),Z7296,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3546⟩,⟨⟨(R u65 Z851 65),(R Z5206 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u100 100),Z6333,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u52 Z2617 52),Z7605,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3808⟩⟩,⟨⟨⟨Z291,(R Z4766 u124 124),Z291,Z291⟩,⟨Z1056,Z5399,Z1056,Z1056⟩,⟨(R u36 Z2047 36),Z6887,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z492,Z4915,Z492,Z492⟩,⟨(R u121 Z1277 121),Z5583,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,Z7069,Z2238,Z2238⟩,Z3317⟩,⟨⟨Z654,Z5099,Z654,Z654⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5836,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u79 Z2437 79),Z7399,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3611⟩,⟨⟨Z897,(R Z5283 u124 124),Z897,Z897⟩,⟨(R u36 Z1820 36),Z6641,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2663 u116 116),Z7668,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4253,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z5321,Z942,Z942⟩,⟨Z1873,Z6739,Z1873,Z1873⟩,⟨(R u52 (R u36 Z2685 36) 52),Z7773,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4808,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1110 94),(R Z5429 u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u121 Z2128 121),Z6919,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z549 28),Z5015,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1358,Z5757,Z1358,Z1358⟩,⟨Z2258,Z7164,Z2258,Z2258⟩,Z3422⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5159,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u1 Z1663 1),Z5861,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u128 128),Z7483,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4685 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,Z5369,Z976,Z976⟩,⟨Z1931,Z6807,Z1931,Z1931⟩,⟨(R Z2771 u125 125),Z7808,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z436,Z4864,Z436,Z436⟩,⟨(R u32 Z1191 32),Z5495,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6965,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z3034 57)⟩,⟨⟨Z581,Z5055,Z581,Z581⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5790,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2316 u46 46),Z7259,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3500⟩,⟨⟨(R u79 Z791 79),Z5183,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u36 Z1723 36),Z6067,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2560,Z7549,Z2560,Z2560⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),Z4748,(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R Z1017 u92 92),Z5386,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1986 7),Z6862,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2875 u87 87) u103 103)⟩,⟨⟨Z479,Z4891,Z479,Z479⟩,⟨Z1235,(R Z5557 u124 124),Z1235,Z1235⟩,⟨Z2219,Z7038,Z2219,Z2219⟩,Z3231⟩,⟨⟨(R Z625 u15 15),Z5084,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1470 u30 30),Z5819,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,Z7303,Z2404,Z2404⟩,Z3569⟩,⟨⟨Z859,(R Z5233 u124 124),Z859,Z859⟩,⟨Z1763,Z6489,Z1763,Z1763⟩,⟨Z2626,Z7622,Z2626,Z2626⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4782 u124 124),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5404,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6892,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u57 Z2937 57)⟩,⟨⟨(R Z515 u15 15),Z4937,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1288,Z5712,Z1288,Z1288⟩,⟨Z2242,Z7075,Z2242,Z2242⟩,Z3335⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5109,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,(R Z5841 u124 124),Z1553,Z1553⟩,⟨(R u79 Z2446 79),Z7436,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3619⟩,⟨⟨Z904,Z5294,Z904,Z904⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6677,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2668 52),Z7682,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,Z5306,Z910,Z910⟩,⟨(R u36 Z1829 36),Z6716,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7701,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4791,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z5409,Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6897,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2943 57)⟩,⟨⟨Z522,Z4947,Z522,Z522⟩,⟨(R u94 Z1319 94),(R Z5736 u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u36 Z2247 36),Z7111,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3355⟩,⟨⟨Z683,Z5138,Z683,Z683⟩,⟨Z1566,(R Z5850 u124 124),Z1566,Z1566⟩,⟨(R (R Z2475 u46 46) u64 64),Z7454,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4351,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,Z5326,Z958,Z958⟩,⟨Z1903,Z6759,Z1903,Z1903⟩,⟨(R Z2740 u54 54),Z7781,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4824 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z5466,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u46 46),Z6932,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u28 Z556 28),(R Z5034 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1387,(R Z5772 u124 124),Z1387,Z1387⟩,⟨Z2269,Z7193,Z2269,Z2269⟩,Z3430⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5167,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1692 65),(R Z5869 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z7505,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩⟩,⟨⟨⟨Z87,(R Z4703 u124 124),Z87,Z87⟩,⟨Z982,Z5375,Z982,Z982⟩,⟨(R (R Z1949 u46 46) u54 54),Z6835,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2833,Z7822,Z2833,Z2833⟩⟩,⟨⟨Z456,(R Z4874 u124 124),Z456,Z456⟩,⟨(R u32 Z1197 32),Z5500,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2195,Z6988,Z2195,Z2195⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z593 u92 92),Z5068,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5800 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2332,Z7268,Z2332,Z2332⟩,Z3519⟩,⟨⟨(R u1 Z823 1),(R Z5190 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z6185,Z1743,Z1743⟩,⟨Z2596,Z7563,Z2596,Z2596⟩,Z3780⟩⟩,⟨⟨⟨Z247,Z4753,Z247,Z247⟩,⟨(R (R Z1022 u92 92) u116 116),Z5391,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1995 7),Z6874,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2888⟩,⟨⟨Z485,Z4900,Z485,Z485⟩,⟨(R u57 Z1248 57),Z5572,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z7054,Z2224,Z2224⟩,Z3254⟩,⟨⟨(R u79 Z637 79),Z5091,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u94 Z1476 94),Z5825,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2424 u15 15),Z7362,(R Z2424 u15 15),(R Z2424 u15 15)⟩,Z3589⟩,⟨⟨Z885,Z5268,Z885,Z885⟩,⟨Z1805,Z6581,Z1805,Z1805⟩,⟨Z2656,Z7654,Z2656,Z2656⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,(R Z5312 u124 124),Z914,Z914⟩,⟨(R u36 Z1833 36),Z6723,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7723,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4795,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5413 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z6903,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z529,Z4960,Z529,Z529⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5745 u124 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u36 Z2251 36),Z7141,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3375⟩,⟨⟨(R u94 Z692 94),Z5148,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u79 Z1595 79),Z5854,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2485,Z7460,Z2485,Z2485⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4571,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z968 u67 67) u87 87),Z5334,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6782,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2757,Z7790,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z418 65),Z4856,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),Z5475,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,Z6938,Z2164,Z2164⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z563 28),Z5042,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1391 u92 92),(R Z5777 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7207,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3452⟩,⟨⟨Z771,Z5173,Z771,Z771⟩,⟨(R u65 Z1700 65),Z6029,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z7515,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4736,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z987 28),Z5379,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1957,Z6851,Z1957,Z1957⟩,⟨Z2850,Z7829,Z2850,Z2850⟩⟩,⟨⟨Z467,Z4882,Z467,Z467⟩,⟨(R u32 Z1202 32),(R Z5504 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2210,Z7006,Z2210,Z2210⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R Z597 u92 92),Z5077,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5809 u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7293,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3531⟩,⟨⟨(R u65 Z845 65),Z5197,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z6305,Z1756,Z1756⟩,⟨(R (R Z2611 u118 118) u122 122),Z7597,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3803⟩⟩,⟨⟨⟨Z268,Z4762,Z268,Z268⟩,⟨Z1032,Z5396,Z1032,Z1032⟩,⟨(R u36 Z2041 36),Z6884,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z489,Z4906,Z489,Z489⟩,⟨(R u121 Z1271 121),(R Z5579 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,Z7061,Z2232,Z2232⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z650 u69 69),Z5095,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5833 u124 124),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u79 Z2431 79),Z7389,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3595⟩,⟨⟨Z891,(R Z5275 u124 124),Z891,Z891⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6603,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R Z2660 u116 116),Z7660,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4171,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,Z5318,Z938,Z938⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6731,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z7770,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4803,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,Z5424,Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z6911,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u79 Z538 79),Z4978,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u28 Z1347 28),Z5754,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2255,Z7154,Z2255,Z2255⟩,Z3386⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5154,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5858 u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7473,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4665 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z972 28),Z5339,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,Z6795,Z1924,Z1924⟩,⟨(R (R Z2767 u118 118) u125 125),Z7798,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4861,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),Z5488,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6948,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 Z3031 57)⟩,⟨⟨Z576,(R Z5052 u124 124),Z576,Z576⟩,⟨(R u28 Z1396 28),Z5785,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7232,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3458⟩,⟨⟨(R Z780 u15 15),Z5180,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1706,Z6047,Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z7535,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3758⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4745,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z999,Z5383,Z999,Z999⟩,⟨(R (R Z1975 u110 110) u118 118),Z6857,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2862,Z7850,Z2862,Z2862⟩⟩,⟨⟨Z476,(R Z4887 u124 124),Z476,Z476⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5541,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2215,Z7019,Z2215,Z2215⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z609,Z5081,Z609,Z609⟩,⟨Z1447,Z5815,Z1447,Z1447⟩,⟨Z2401,Z7298,Z2401,Z2401⟩,Z3563⟩,⟨⟨(R u65 Z853 65),Z5211,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),Z6413,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2619 52),Z7608,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3809⟩⟩,⟨⟨⟨Z292,Z4773,Z292,Z292⟩,⟨Z1058,(R Z5401 u124 124),Z1058,Z1058⟩,⟨Z2070,Z6888,Z2070,Z2070⟩,(R u57 Z2933 57)⟩,⟨⟨Z493,Z4916,Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5584 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z7070,Z2239,Z2239⟩,Z3319⟩,⟨⟨Z657,(R Z5100 u124 124),Z657,Z657⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5837 u124 124),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2439,Z7400,Z2439,Z2439⟩,Z3613⟩,⟨⟨Z899,Z5288,Z899,Z899⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6653,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R Z2664 u116 116),Z7669,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4255,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z943,Z5322,Z943,Z943⟩,⟨Z1874,Z6743,Z1874,Z1874⟩,⟨(R u52 (R u36 Z2686 36) 52),Z7775,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4810,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1113 94),Z5454,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2131,Z6923,Z2131,Z2131⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z551,Z5017,Z551,Z551⟩,⟨Z1378,(R Z5759 u124 124),Z1378,Z1378⟩,⟨(R u36 Z2259 36),Z7167,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3424⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5160,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u1 Z1666 1),(R Z5862 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7485,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4687 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z978 28),Z5370,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1937,Z6814,Z1937,Z1937⟩,⟨Z2825,Z7809,Z2825,Z2825⟩⟩,⟨⟨Z440,(R Z4866 u124 124),Z440,Z440⟩,⟨(R u32 Z1193 32),Z5496,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6975,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u121 Z3055 121)⟩,⟨⟨Z583,(R Z5056 u124 124),Z583,Z583⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5793,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2318 u46 46),Z7261,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3501⟩,⟨⟨Z797,Z5184,Z797,Z797⟩,⟨(R u36 Z1724 36),Z6073,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 Z2563 52),Z7551,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4749 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5387,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1987 7),Z6864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2876 u87 87) u103 103)⟩,⟨⟨Z480,(R Z4892 u124 124),Z480,Z480⟩,⟨(R u57 Z1239 57),Z5562,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,Z7044,Z2220,Z2220⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z626 79),Z5085,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R Z1471 u30 30),Z5820,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2407,Z7309,Z2407,Z2407⟩,Z3570⟩,⟨⟨Z864,Z5234,Z864,Z864⟩,⟨(R Z1764 u100 100),Z6497,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2632,Z7627,Z2632,Z2632⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4784,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5405,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6893,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u57 Z2939 57)⟩,⟨⟨Z517,Z4942,Z517,Z517⟩,⟨(R u28 Z1290 28),(R Z5715 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2243,Z7076,Z2243,Z2243⟩,Z3341⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5111,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1554 32),Z5842,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2448 u103 103),Z7437,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3620⟩,⟨⟨Z905,(R Z5296 u124 124),Z905,Z905⟩,⟨(R u36 Z1825 36),Z6685,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7684,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z911,(R Z5308 u124 124),Z911,Z911⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6717,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 Z2675 52),Z7702,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4792,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,(R Z5410 u124 124),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2944 57)⟩,⟨⟨Z523,Z4948,Z523,Z523⟩,⟨(R u94 Z1320 94),Z5738,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2248,Z7114,Z2248,Z2248⟩,Z3357⟩,⟨⟨(R u94 Z684 94),Z5142,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1579 u15 15),Z5851,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7456,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4361 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z964 u67 67) u87 87),Z5330,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1905,Z6760,Z1905,Z1905⟩,⟨(R Z2741 u54 54),Z7783,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u1 Z392 1),Z4825,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),Z5467,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u46 46),Z6933,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3018⟩,⟨⟨(R u28 Z558 28),Z5036,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1388 u92 92),Z5773,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2272,Z7198,Z2272,Z2272⟩,Z3443⟩,⟨⟨(R u79 Z754 79),Z5169,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1694 65),(R Z5871 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z7508,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4707,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z984 28),Z5376,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6836,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2834,Z7823,Z2834,Z2834⟩⟩,⟨⟨Z459,Z4875,Z459,Z459⟩,⟨Z1198,(R Z5501 u124 124),Z1198,Z1198⟩,⟨Z2196,Z7001,Z2196,Z2196⟩,(R u121 Z3060 121)⟩,⟨⟨Z594,(R Z5071 u124 124),Z594,Z594⟩,⟨(R u28 Z1408 28),Z5802,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2336,Z7278,Z2336,Z2336⟩,Z3525⟩,⟨⟨(R u1 Z830 1),Z5191,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1744,Z6213,Z1744,Z1744⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7572,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3782⟩⟩,⟨⟨⟨Z261,Z4754,Z261,Z261⟩,⟨Z1023,Z5392,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6875,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z486,(R Z4901 u124 124),Z486,Z486⟩,⟨(R u121 Z1265 121),Z5573,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2225,Z7055,Z2225,Z2225⟩,Z3255⟩,⟨⟨(R u79 Z638 79),Z5092,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u94 Z1478 94),(R Z5826 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2427 u15 15),Z7366,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3591⟩,⟨⟨Z887,Z5270,Z887,Z887⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6585,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2657,Z7655,Z2657,Z2657⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,Z5313,Z915,Z915⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6724,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 Z2679 52),Z7726,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4797 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5414,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z6905,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u79 Z531 79),(R Z4964 u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1341,(R Z5748 u124 124),Z1341,Z1341⟩,⟨Z2252,Z7142,Z2252,Z2252⟩,Z3382⟩,⟨⟨(R u94 Z695 94),Z5150,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u79 Z1598 79),(R Z5855 u124 124),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2487,Z7464,Z2487,Z2487⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4603,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5335,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6784,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2761,Z7791,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z421 65),(R Z4857 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),(R Z5479 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,Z6939,Z2166,Z2166⟩,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z565 28),(R Z5045 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1392 u92 92),Z5778,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2291 u124 124),Z7212,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3454⟩,⟨⟨Z773,Z5174,Z773,Z773⟩,⟨(R u65 Z1701 65),Z6031,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z7518,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩⟩,⟨⟨⟨Z162,Z4741,Z162,Z162⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5380 u124 124),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1963,Z6852,Z1963,Z1963⟩,⟨Z2852,Z7837,Z2852,Z2852⟩⟩,⟨⟨Z469,Z4883,Z469,Z469⟩,⟨Z1205,(R Z5506 u124 124),Z1205,Z1205⟩,⟨Z2212,Z7012,Z2212,Z2212⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z598 u92 92),Z5078,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5810,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7294,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3534⟩,⟨⟨(R u65 Z847 65),Z5202,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z6313,Z1757,Z1757⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7598,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3805⟩⟩,⟨⟨⟨Z269,Z4763,Z269,Z269⟩,⟨Z1046,Z5397,Z1046,Z1046⟩,⟨(R u36 Z2042 36),Z6885,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z490,Z4907,Z490,Z490⟩,⟨(R u121 Z1274 121),Z5580,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2236,Z7064,Z2236,Z2236⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z652,Z5096,Z652,Z652⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5834,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2433,Z7392,Z2433,Z2433⟩,Z3596⟩,⟨⟨Z892,Z5276,Z892,Z892⟩,⟨(R (R Z1817 u67 67) u103 103),Z6633,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2661 u116 116),Z7663,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4183 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,Z5319,Z940,Z940⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6732,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7771,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4804,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 Z1107 94),Z5425,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u121 Z2125 121),Z6912,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z543 u67 67),(R Z5010 u124 124),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1348 28),Z5755,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R u36 Z2256 36),Z7159,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3388⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5155 u124 124),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5859,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7475,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4667 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5367,Z973,Z973⟩,⟨Z1925,Z6798,Z1925,Z1925⟩,⟨(R (R Z2769 u118 118) u125 125),Z7799,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4862,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R Z5492 u124 124),Z1182,Z1182⟩,⟨(R (R Z2185 u110 110) u122 122),Z6950,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u57 Z3032 57)⟩,⟨⟨Z577,Z5053,Z577,Z577⟩,⟨(R u28 Z1398 28),(R Z5786 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2295,Z7257,Z2295,Z2295⟩,Z3470⟩,⟨⟨(R u79 Z785 79),(R Z5181 u124 124),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1712,Z6057,Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z7538,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3759⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4746,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1002,Z5384,Z1002,Z1002⟩,⟨(R (R Z1976 u110 110) u118 118),Z6858,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z2872 u103 103)⟩,⟨⟨Z477,Z4888,Z477,Z477⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z5545,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2216,Z7031,Z2216,Z2216⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z618,Z5082,Z618,Z618⟩,⟨Z1461,(R Z5816 u124 124),Z1461,Z1461⟩,⟨Z2402,Z7299,Z2402,Z2402⟩,Z3566⟩,⟨⟨(R u65 Z854 65),Z5216,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u100 100),Z6457,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 Z2620 52),Z7612,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3823⟩⟩,⟨⟨⟨Z293,Z4774,Z293,Z293⟩,⟨Z1067,Z5402,Z1067,Z1067⟩,⟨(R (R Z2077 u100 100) u103 103),Z6889,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u57 Z2935 57)⟩,⟨⟨Z503,(R Z4919 u124 124),Z503,Z503⟩,⟨(R u121 Z1280 121),Z5585,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z7073,Z2240,Z2240⟩,Z3323⟩,⟨⟨Z663,Z5101,Z663,Z663⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5838,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u79 Z2440 79),Z7407,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3614⟩,⟨⟨Z902,(R Z5290 u124 124),Z902,Z902⟩,⟨(R u36 Z1822 36),Z6673,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2665,Z7672,Z2665,Z2665⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z4295,Z35,Z35⟩,⟨Z945,Z5323,Z945,Z945⟩,⟨Z1879,Z6744,Z1879,Z1879⟩,⟨Z2719,Z7777,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),(R Z4811 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,Z5458,Z1114,Z1114⟩,⟨Z2136,Z6924,Z2136,Z2136⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u28 Z552 28),(R Z5019 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1381,Z5760,Z1381,Z1381⟩,⟨(R u36 Z2260 36),Z7169,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3425⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5162,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u1 Z1668 1),(R Z5864 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,Z7497,Z2507,Z2507⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4695,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5371 u124 124),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6818,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2826,Z7811,Z2826,Z2826⟩⟩,⟨⟨Z450,Z4868,Z450,Z450⟩,⟨Z1194,(R Z5497 u124 124),Z1194,Z1194⟩,⟨Z2189,Z6978,Z2189,Z2189⟩,(R u121 Z3056 121)⟩,⟨⟨Z585,Z5058,Z585,Z585⟩,⟨(R u28 Z1404 28),(R Z5794 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2319 u46 46),Z7262,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3503⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5185 u124 124),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u36 Z1726 36),Z6075,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 Z2564 52),Z7557,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4750,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1019 u116 116),(R Z5388 u124 124),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u7 Z1990 7),Z6865,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2877 u87 87) u103 103)⟩,⟨⟨Z481,Z4895,Z481,Z481⟩,⟨(R u57 Z1242 57),(R Z5564 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2221,Z7046,Z2221,Z2221⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z629 79),(R Z5086 u124 124),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R Z1472 u30 30),(R Z5821 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2409,Z7317,Z2409,Z2409⟩,Z3582⟩,⟨⟨Z877,Z5262,Z877,Z877⟩,⟨Z1765,Z6515,Z1765,Z1765⟩,⟨Z2651,Z7636,Z2651,Z2651⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4785,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1074 u69 69),(R Z5406 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6894,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z518 u15 15),Z4944,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u28 Z1291 28),(R Z5723 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2244 36),Z7078,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3351⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5112,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1557 32),(R Z5845 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2454,Z7440,Z2454,Z2454⟩,Z3663⟩,⟨⟨Z906,Z5298,Z906,Z906⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6697,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 Z2671 52),Z7697,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z912,Z5309,Z912,Z912⟩,⟨(R u36 Z1831 36),Z6719,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z7708,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4793,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,Z5411,Z1082,Z1082⟩,⟨Z2105,Z6900,Z2105,Z2105⟩,(R u57 Z2945 57)⟩,⟨⟨(R u79 Z525 79),(R Z4950 u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1322,Z5740,Z1322,Z1322⟩,⟨Z2249,Z7137,Z2249,Z2249⟩,Z3372⟩,⟨⟨(R u94 Z686 94),Z5143,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u79 Z1591 79),(R Z5852 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7457,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4363 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z966 u67 67) u87 87),Z5332,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1914,Z6764,Z1914,Z1914⟩,⟨(R Z2743 u54 54),Z7787,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u1 Z398 1),Z4849,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z5468,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u46 46),Z6934,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u28 Z560 28),Z5037,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1389 u92 92),Z5774,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2275,Z7203,Z2275,Z2275⟩,Z3445⟩,⟨⟨Z758,(R Z5170 u124 124),Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5872 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z7513,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5377,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1951,Z6848,Z1951,Z1951⟩,⟨Z2836,Z7824,Z2836,Z2836⟩⟩,⟨⟨Z460,Z4876,Z460,Z460⟩,⟨(R u32 Z1200 32),Z5502,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2198,Z7004,Z2198,Z2198⟩,(R Z3069 u124 124)⟩,⟨⟨(R Z595 u92 92),Z5073,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1409 28),(R Z5805 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2339,Z7287,Z2339,Z2339⟩,Z3527⟩,⟨⟨(R u65 Z840 65),(R Z5192 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z6265,Z1746,Z1746⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7581,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3783⟩⟩,⟨⟨⟨Z263,Z4759,Z263,Z263⟩,⟨Z1025,Z5393,Z1025,Z1025⟩,⟨(R u7 Z1997 7),Z6878,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2914⟩,⟨⟨Z487,(R Z4903 u124 124),Z487,Z487⟩,⟨(R u121 Z1268 121),(R Z5575 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,Z7059,Z2226,Z2226⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u79 Z641 79),Z5093,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u94 Z1481 94),Z5827,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2428,Z7367,Z2428,Z2428⟩,Z3593⟩,⟨⟨Z888,Z5271,Z888,Z888⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6589,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2658,Z7656,Z2658,Z2658⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z5316,Z916,Z916⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6725,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7727,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4798,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5415 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6906,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u79 Z532 79),Z4972,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u28 Z1342 28),(R Z5750 u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u36 Z2253 36),Z7144,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3384⟩,⟨⟨(R Z700 u110 110),Z5151,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5856,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2489,Z7467,Z2489,Z2489⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4631,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z5336,Z970,Z970⟩,⟨(R Z1922 u69 69),Z6789,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2764,Z7793,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z422 65),Z4859,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),Z5480,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z6940,Z2171,Z2171⟩,(R u57 Z3029 57)⟩,⟨⟨(R u28 Z566 28),Z5046,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1393,(R Z5781 u124 124),Z1393,Z1393⟩,⟨(R (R Z2292 u100 100) u124 124),Z7221,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3455⟩,⟨⟨(R u32 Z774 32),(R Z5176 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1703 65),Z6041,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z7531,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩,⟨⟨⟨Z181,Z4742,Z181,Z181⟩,⟨(R u52 (R u28 Z990 28) 52),Z5381,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6855,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2853,Z7839,Z2853,Z2853⟩⟩,⟨⟨Z470,Z4884,Z470,Z470⟩,⟨Z1221,(R Z5508 u124 124),Z1221,Z1221⟩,⟨Z2213,Z7015,Z2213,Z2213⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z599,Z5079,Z599,Z599⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5812 u124 124),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7295,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3545⟩,⟨⟨(R u65 Z849 65),Z5204,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z6329,Z1758,Z1758⟩,⟨Z2613,Z7599,Z2613,Z2613⟩,Z3806⟩⟩,⟨⟨⟨Z270,Z4765,Z270,Z270⟩,⟨Z1054,Z5398,Z1054,Z1054⟩,⟨Z2044,Z6886,Z2044,Z2044⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z491,Z4914,Z491,Z491⟩,⟨(R u121 Z1276 121),(R Z5582 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,Z7068,Z2237,Z2237⟩,(R Z3263 u125 125)⟩,⟨⟨Z653,Z5097,Z653,Z653⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5835 u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u79 Z2434 79),Z7394,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3608⟩,⟨⟨Z894,Z5280,Z894,Z894⟩,⟨(R u36 Z1819 36),Z6639,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2662 u116 116),Z7667,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4235,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5320,Z941,Z941⟩,⟨Z1871,Z6733,Z1871,Z1871⟩,⟨(R u52 Z2684 52),Z7772,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4807,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,Z5426,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6918,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z546,Z5013,Z546,Z546⟩,⟨(R u28 Z1349 28),Z5756,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2257 36),Z7163,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3415⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5158,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5860 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7479,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z975 28),Z5368,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1928,Z6802,Z1928,Z1928⟩,⟨(R (R Z2770 u118 118) u125 125),Z7802,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4863,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1186,Z5494,Z1186,Z1186⟩,⟨(R Z2186 u122 122),Z6955,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3033 57)⟩,⟨⟨Z579,(R Z5054 u124 124),Z579,Z579⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5788 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2310,Z7258,Z2310,Z2310⟩,Z3489⟩,⟨⟨(R u79 Z788 79),Z5182,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1714 36),Z6059,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2556,Z7548,Z2556,Z2556⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z4747,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z1008,Z5385,Z1008,Z1008⟩,⟨(R u7 Z1984 7),Z6859,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2874 u87 87) u103 103)⟩,⟨⟨Z478,Z4889,Z478,Z478⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z5549 u124 124),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2217,Z7033,Z2217,Z2217⟩,Z3211⟩,⟨⟨(R Z620 u15 15),Z5083,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1469 u30 30),Z5817,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2403,Z7300,Z2403,Z2403⟩,Z3568⟩,⟨⟨(R u65 Z856 65),(R Z5220 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u100 100),Z6481,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2623 52),Z7614,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4775,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5403,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6890,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u57 Z2936 57)⟩,⟨⟨(R Z514 u15 15),(R Z4935 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1282,(R Z5586 u124 124),Z1282,Z1282⟩,⟨Z2241,Z7074,Z2241,Z2241⟩,Z3326⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5108,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5839,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u79 Z2443 79),Z7430,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3615⟩,⟨⟨Z903,Z5293,Z903,Z903⟩,⟨(R u36 Z1823 36),Z6675,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 Z2667 52),Z7673,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4305 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z947,Z5324,Z947,Z947⟩,⟨Z1894,Z6749,Z1894,Z1894⟩,⟨Z2731,Z7778,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z344 7),Z4812,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1119 94),(R Z5462 u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2138,Z6925,Z2138,Z2138⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u28 Z554 28),Z5021,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1384,(R Z5766 u124 124),Z1384,Z1384⟩,⟨Z2261,Z7177,Z2261,Z2261⟩,Z3427⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5163 u124 124),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u1 Z1672 1),(R Z5866 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z7498,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4699,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 Z980 52),Z5373,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z1947 u54 54),Z6821,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2827,Z7812,Z2827,Z2827⟩⟩,⟨⟨Z452,Z4869,Z452,Z452⟩,⟨Z1195,Z5498,Z1195,Z1195⟩,⟨Z2190,Z6983,Z2190,Z2190⟩,(R u121 Z3057 121)⟩,⟨⟨Z587,Z5062,Z587,Z587⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5796,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R Z2320 u46 46),Z7266,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3505⟩,⟨⟨(R u1 Z814 1),Z5186,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1727 36),Z6081,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u52 Z2576 52),Z7558,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4751,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5389,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z6866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2878⟩,⟨⟨Z482,(R Z4896 u124 124),Z482,Z482⟩,⟨(R u57 Z1244 57),Z5565,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2222,Z7048,Z2222,Z2222⟩,(R Z3234 u64 64)⟩,⟨⟨Z632,Z5087,Z632,Z632⟩,⟨(R u94 Z1474 94),Z5823,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2413,Z7321,Z2413,Z2413⟩,Z3585⟩,⟨⟨Z879,Z5263,Z879,Z879⟩,⟨(R u36 Z1771 36),Z6519,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2652,Z7639,Z2652,Z2652⟩,Z3830⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4788,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5407,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2083,Z6895,Z2083,Z2083⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z519 u15 15),Z4945,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u28 Z1302 28),(R Z5730 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2245,Z7092,Z2245,Z2245⟩,Z3352⟩,⟨⟨Z680,(R Z5113 u124 124),Z680,Z680⟩,⟨(R u32 Z1560 32),(R Z5848 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2461,Z7441,Z2461,Z2461⟩,Z3671⟩,⟨⟨Z908,(R Z5301 u124 124),Z908,Z908⟩,⟨(R u36 Z1827 36),Z6713,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7698,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45664 ok45664)
