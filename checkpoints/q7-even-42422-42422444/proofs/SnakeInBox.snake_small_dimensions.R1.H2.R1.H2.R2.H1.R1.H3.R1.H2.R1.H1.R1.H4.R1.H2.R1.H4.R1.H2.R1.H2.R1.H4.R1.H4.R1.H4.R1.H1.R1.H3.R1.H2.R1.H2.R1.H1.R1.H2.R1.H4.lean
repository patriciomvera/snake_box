import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s22139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223506504) (lf 57349) (lf 57349)) (node (lf 10994466657705893576714) (lf 8265042170506912530496) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175256455500754599946) (lf 7969732112650693017622) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16644882660)) (node (node (lf 42333143965709) (lf 8043681221830785957916) (lf 42333143965709) (lf 42333143965709)) (node (lf 105564995961004) (lf 981901274516242516) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 936856480001851424) (lf 5839167571) (lf 5839167571)) (lf 16711884985)) (node (node (lf 1745053) (lf 1117004865827602472) (lf 1745053) (lf 1745053)) (node (lf 105015911276699) (lf 7969669054559328321544) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288981) (lf 7453340386469849055280) (lf 6510288981) (lf 6510288981)) (lf 3309873)) (node (node (lf 14966579355) (lf 7822284278442500816950) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 7674755336560062316552) (lf 125908377182403) (lf 125908377182403)) (lf 1008928926708908190) (lf 3383707))) (node (node (node (lf 1335435) (lf 123154362925152) (lf 1335435) (lf 1335435)) (node (lf 1351106279510409228) (lf 1008911877164236864) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323533) (lf 8191183113528157863958) (lf 130306155323533) (lf 130306155323533)) (lf 1941733)) (node (node (lf 647179) (lf 1116978477548830748) (lf 647179) (lf 647179)) (node (lf 12416606373) (lf 1117010363386036310) (lf 12416606373) (lf 12416606373)) (node (lf 186922681647172) (lf 6789194542823244169252) (lf 186922681647172) (lf 186922681647172)) (lf 3195139)) (node (node (lf 2214780937) (lf 125351842578472) (lf 2214780937) (lf 2214780937)) (node (lf 106115691372719) (lf 999873890375434248) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904298930377) (lf 7453367412465659838520) (lf 136904298930377) (lf 136904298930377)) (lf 3342663)) (node (node (lf 11208532131) (lf 8265096208204882935862) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 6051225687487578062860) (lf 56630687899719) (lf 56630687899719)) (lf 123709958095056) (lf 123151745089547))) (node (node (node (lf 13221568645) (lf 136348770959472) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 9150539933640156676168) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 7969930271034297679894) (lf 7449862223) (lf 7449862223)) (lf 974931)) (node (node (lf 7600842271574581133446) (lf 100063074762792) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 1117015860944175200) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 7969786164642314584102) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 85232590831888008332066826) (lf 8265006130714777223212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953567416) (lf 7969741112153366380552) (lf 12953567416) (lf 12953567416)) (node (lf 999920078253867210) (lf 8781623057767711047736) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359063)) (node (node (lf 15369347237) (lf 1116992771199991862) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 7231952416195958210572) (lf 48933166964805) (lf 48933166964805)) (lf 195719848542276) (lf 900819990092513334))) (node (node (node (lf 1122313) (lf 8264916049926136627228) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 1117002667207360584) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 792724797103849504) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8523800663)) (node (node (lf 14027202705) (lf 1035933474257109032) (lf 14027202705) (lf 14027202705)) (node (lf 8120639543) (lf 6493884492663606050824) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068439) (lf 7674728331454972461094) (lf 135804653068439) (lf 135804653068439)) (lf 3178785)) (node (node (lf 10537361549) (lf 1116987273641852972) (lf 10537361549) (lf 10537361549)) (node (lf 15235342531) (lf 7969822176946659196936) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034775) (lf 7969930297422576746566) (lf 53332690034775) (lf 53332690034775)) (lf 3359079)) (node (node (lf 1035927981531652230) (lf 8265096210403906191418) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270279) (lf 738672804677025814) (lf 14564270279) (lf 14564270279)) (lf 16040911075) (lf 1035933476472012864)))) (node (node (node (node (lf 548875) (lf 116557561593940) (lf 548875) (lf 548875)) (node (lf 102815948431523) (lf 918839884616663104) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043708269824413548682) (lf 7231871356900223533078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040960227)) (node (node (lf 81000834017446539126980612) (lf 7896161312436369653788) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1008922873220038740) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 972886377069330464) (lf 14698586323) (lf 14698586323)) (lf 69826438225983)) (node (node (lf 5838659603) (lf 116555749425192) (lf 5838659603) (lf 5838659603)) (node (lf 104466155454618) (lf 7010456377123196321800) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510288969) (lf 7674728336952530599984) (lf 6510288969) (lf 6510288969)) (lf 3440955)) (node (node (lf 999903581552459926) (lf 8486367065097252634678) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907571875973) (lf 8191327221019652587528) (lf 125907571875973) (lf 125907571875973)) (lf 53332690018385) (lf 900805696441352220))) (node (node (node (lf 1597603) (lf 123154363039840) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 1026926276613275712) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 7674701301061115166742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906676909)) (node (node (lf 1302673) (lf 963864884028997672) (lf 1302673) (lf 1302673)) (node (lf 12349489316) (lf 1008926170815397978) (lf 12349489316) (lf 12349489316)) (node (lf 14832804051) (lf 8191183121224739258404) (lf 14832804051) (lf 14832804051)) (lf 3350935)) (node (node (lf 5972877321) (lf 126452293746728) (lf 5972877321) (lf 5972877321)) (node (lf 7084410014100092207262) (lf 6789140484234552836104) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1117015867454570696) (lf 7453376419664914595896) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3342667)) (node (node (lf 11476983971) (lf 963870383332311094) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 882782497342226444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 6913040483) (lf 9060614184))) (node (node (node (lf 1351813) (lf 136347898544135) (lf 1351813) (lf 1351813)) (node (lf 4228243499) (lf 963880278936961096) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 792718200034033690) (lf 16040730831) (lf 16040730831)) (lf 2023651)) (node (node (lf 5435957261) (lf 918836583665713192) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1035953267077333092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 7305739406784581795878) (lf 119311441748167) (lf 119311441748167)) (lf 3227927)) (node (node (lf 120407060603027) (lf 900814490990870572) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 7969759126551875895304) (lf 1597507) (lf 1597507)) (node (lf 999919527894007962) (lf 7969885257028256448574) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244383)) (node (node (lf 30239321546787) (lf 7527136375461634375738) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933166964745) (lf 7969822179145682452492) (lf 48933166964745) (lf 48933166964745)) (lf 15906676963) (lf 100064887177270))) (node (node (node (lf 79174032212100) (lf 819740902544556060) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416622125) (lf 8486529206778466173004) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573325) (lf 972874282441244704) (lf 123709085573325) (lf 123709085573325)) (lf 7986667575)) (node (node (lf 1237139) (lf 918844280247222312) (lf 1237139) (lf 1237139)) (node (lf 8120639529) (lf 7674476113383164837896) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 7969930279830390702118) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227943)) (node (node (lf 1302559) (lf 7379535399074901999670) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7305766411889671651336) (lf 1613893) (lf 1613893)) (lf 105784551419033653416149022) (lf 3285391)) (node (node (lf 22542605918217) (lf 981886980865081402) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 855766396733489174) (lf 14027399365) (lf 14027399365)) (lf 16040911047) (lf 105562176995392)))) (node (node (node (node (lf 1106053) (lf 117656804786262) (lf 1106053) (lf 1106053)) (node (lf 12550791339) (lf 954868681635692608) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 6789194535126662774806) (lf 42336231399437) (lf 42336231399437)) (lf 15906463915)) (node (node (lf 112711552868493) (lf 8412724189696705167388) (lf 112711552868493) (lf 112711552868493)) (node (lf 1532083) (lf 1035944470984310868) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 1071975465952673824) (lf 14430134467) (lf 14430134467)) (lf 1040481)) (node (node (lf 84023517546408279781031942) (lf 1117010363385823272) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 747672307484590088) (lf 69823350956091) (lf 69823350956091)) (node (lf 119311441764553) (lf 7231979461982978293816) (lf 119311441764553) (lf 119311441764553)) (lf 3178821)) (node (node (lf 6510092321) (lf 7527172402059630149686) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172896167502018) (lf 6272568601973985820684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 53332287299617) (lf 94567328481320))) (node (node (node (lf 2483101701) (lf 126452897808486) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 105561572900928) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 7453367393773962166294) (lf 5436465227) (lf 5436465227)) (lf 62129856897071)) (node (node (lf 1433739) (lf 837769590141796392) (lf 1433739) (lf 1433739)) (node (lf 31339772698647) (lf 1035947769519194202) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804037) (lf 7969849213937586257956) (lf 14832804037) (lf 14832804037)) (lf 3178765)) (node (node (lf 5973155873) (lf 6863008545114027376684) (lf 5973155873) (lf 5973155873)) (node (lf 864796144030826654) (lf 7969732104954111623176) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1558297154224275530) (lf 8781541992974418231352) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260753)) (node (node (lf 15235113123) (lf 8486511180285328752694) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 6494001588452941152268) (lf 127008023109831) (lf 127008023109831)) (lf 15369789603) (lf 9060728872))) (node (node (node (lf 73735) (lf 819740897712603164) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 8412724213885960978504) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 7010501423015074758682) (lf 14966972615) (lf 14966972615)) (lf 1859763)) (node (node (lf 3288604689) (lf 1116994970222805032) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 1117019159479058534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 8191183122324250886182) (lf 122610110881943) (lf 122610110881943)) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 9150539918246993887276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570617411) (lf 7674638242969750470664) (lf 5570617411) (lf 5570617411)) (node (lf 14832853149) (lf 8191327250706466537534) (lf 14832853149) (lf 14832853149)) (lf 3440993)) (node (node (lf 88859811084653856798556166) (lf 8412580091001303466042) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 7674701295563557027852) (lf 48933703852041) (lf 48933703852041)) (lf 15906676901) (lf 100064014286859))) (node (node (node (lf 221195) (lf 9150422815860589019164) (lf 221195) (lf 221195)) (node (lf 62125695672361) (lf 1035940072937799756) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085524113) (lf 936849882931986464) (lf 123709085524113) (lf 123709085524113)) (lf 16577781975)) (node (node (lf 10403111059) (lf 1026930672914726952) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 6124994647185017716744) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348821) (lf 7010591507102250238000) (lf 53332287348821) (lf 53332287348821)) (lf 3522857)) (node (node (lf 6375612447) (lf 8043618185729653817398) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 7453367386077380771848) (lf 55531042086981) (lf 55531042086981)) (lf 123710025195727) (lf 3252619)) (node (node (lf 31339370061861) (lf 1026922978078392378) (lf 31339370061861) (lf 31339370061861)) (node (lf 14564335817) (lf 972859988789952534) (lf 14564335817) (lf 14564335817)) (lf 127008828350631) (lf 963880280480464968)))) (node (node (node (node (lf 1597573) (lf 117656804900950) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 963875881829974080) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 7231952421693516349462) (lf 121510062301381) (lf 121510062301381)) (lf 130857723248810)) (node (node (lf 7526974222789667537028) (lf 8486529180390187106332) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 1008923971792142422) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 7674593222366639472676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991297)) (node (node (lf 963857191810515078) (lf 1035951066443415592) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 96111964126363120197550110) (lf 882780298318970888) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136903762043081) (lf 7969849224932702535736) (lf 136903762043081) (lf 136903762043081)) (lf 3162439)) (node (node (lf 2885984291) (lf 7822338321638029361206) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 7231799293808627335180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 123710025179345) (lf 109960491499560))) (node (node (node (lf 4630814725) (lf 126452293746699) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907596) (lf 918844283602698312) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 7674737329858134196246) (lf 5302214727) (lf 5302214727)) (lf 16040911023)) (node (node (lf 1695879) (lf 954863182198259752) (lf 1695879) (lf 1695879)) (node (lf 93696104730989123407855654) (lf 9150612004428334268512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 7969930278730879074340) (lf 52232775720983) (lf 52232775720983)) (lf 3293453)) (node (node (lf 1261056277933719560) (lf 819749698637578284) (lf 1261056277933719560) (lf 1261056277933719560)) (node (lf 35738356162593) (lf 7010510420318724866056) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610379350171) (lf 7969930289725995352120) (lf 122610379350171) (lf 122610379350171)) (lf 3424597)) (node (node (lf 55528357437477) (lf 1026920778115612726) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489772093574) (lf 7969759128750899150860) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1859779) (lf 1116987274648551468))) (node (node (node (lf 1122439) (lf 1008892084880736284) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 1026930673720262728) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 747687700647411744) (lf 53331750395977) (lf 53331750395977)) (lf 8121147495)) (node (node (lf 11879456909) (lf 954868679756480552) (lf 11879456909) (lf 11879456909)) (node (lf 4362543159) (lf 5534653800828964536328) (lf 4362543159) (lf 4362543159)) (node (lf 122609976631495) (lf 7674701309857208188966) (lf 122609976631495) (lf 122609976631495)) (lf 3391773)) (node (node (lf 18143888236557) (lf 8486529189186280128556) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 7231952413996934955016) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 7969885260326791331908) (lf 14832804045) (lf 14832804045)) (lf 3424613)) (node (node (lf 127005875364007) (lf 8265042167208377647162) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 6051225692985136201750) (lf 13490512069) (lf 13490512069)) (lf 56631493189671) (lf 1116994971498381370))) (node (node (node (lf 1269899) (lf 864776898818342940) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491191824) (lf 8265105231896812109908) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008921229322190992) (lf 936853181466918944) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2039929)) (node (node (lf 14161240211) (lf 981896874993221672) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 7010438362724686807048) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401673) (lf 7969822198936891752496) (lf 5973401673) (lf 5973401673)) (lf 3309867)) (node (node (lf 4228112407) (lf 837769593765707830) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 8781532959386884407304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 122610245099727) (lf 3187075)) (node (node (lf 10920724719606218145828) (lf 1116994970625966138) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1663051) (lf 6493992586751244533782) (lf 1663051) (lf 1663051)) (lf 15504023753) (lf 1035937874518523976))))) (node (node (node (node (node (lf 155653) (lf 963882479503720524) (lf 155653) (lf 155653)) (node (lf 10994520700901422022666) (lf 8412616123096857378880) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 120410416455883) (lf 6272640665065582018582) (lf 120410416455883) (lf 120410416455883)) (lf 15436906696)) (node (node (lf 42334217805837) (lf 8265042150715703230492) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318457409680) (lf 981901275455766612) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 972885277557686304) (lf 6107603027) (lf 6107603027)) (lf 136905708208312)) (node (node (lf 1745029) (lf 981901273039798312) (lf 1745029) (lf 1745029)) (node (lf 105015911211163) (lf 8191029983444245594120) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 7674701315354766327856) (lf 5973385289) (lf 5973385289)) (lf 3359031)) (node (node (lf 12819095703) (lf 7896071254737473241142) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 7969930263337716285448) (lf 117111747322053) (lf 117111747322053)) (lf 1008928926440472734) (lf 85770966892555))) (node (node (node (lf 1597579) (lf 1117015861950873696) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 1008911878103760960) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 8781478923887937257494) (lf 130305886822541) (lf 130305886822541)) (lf 1941709)) (node (node (lf 81605370723245044590002182) (lf 85770363600924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515699) (lf 117656200806486) (lf 1515699) (lf 1515699)) (node (lf 186922882998340) (lf 7305703376888051138596) (lf 186922882998340) (lf 186922882998340)) (lf 3227907)) (node (node (lf 3825475607) (lf 1117018059967332392) (lf 3825475607) (lf 3825475607)) (node (lf 106115691372703) (lf 6125057697579801018376) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008925627905638600) (lf 7674728341350577111096) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3457353)) (node (node (lf 11476967587) (lf 954863184077553718) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 7453178237092054122508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 123709958062288) (lf 123154631229480))) (node (node (node (lf 1155205) (lf 9060728944) (lf 1155205) (lf 1155205)) (node (lf 4228259887) (lf 954873080621727816) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 8191291199919214952470) (lf 14027448523) (lf 14027448523)) (lf 811091)) (node (node (lf 1187857) (lf 1116992771199516712) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 123153758945376) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 8191147093527231856678) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260687)) (node (node (lf 102815008792731) (lf 864785693971841068) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953567408) (lf 8191102041038283653128) (lf 12953567408) (lf 12953567408)) (node (lf 999920078253867162) (lf 8781650079365475319864) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359067)) (node (node (lf 15369281669) (lf 100064014762038) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 7305739392490930634764) (lf 40136939708425) (lf 40136939708425)) (lf 195719848542244) (lf 1008906381149601846))) (node (node (node (lf 4899282953) (lf 6863008536317934354460) (lf 4899282953) (lf 4899282953)) (node (lf 16040452263) (lf 954875278705459276) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 828753594659684384) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8523800631)) (node (node (lf 936845489248239752) (lf 105560632983592) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362543145) (lf 6789032397843495747592) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061571270) (lf 7969876236634862157862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277089)) (node (node (lf 14832345243) (lf 94566456623148) (lf 14832345243) (lf 14832345243)) (node (lf 14161633475) (lf 8191183105831576469512) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701915) (lf 8191291226307494019142) (lf 69825498701915) (lf 69825498701915)) (lf 3408231)) (node (node (lf 8486322024707295297670) (lf 954865384040333370) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 747680004065984534) (lf 119310502125705) (lf 119310502125705)) (lf 15504007367) (lf 105562176880704)))) (node (node (node (node (lf 286739) (lf 1117009265149542484) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 918839885556187200) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 7305658333195195957270) (lf 1679437) (lf 1679437)) (lf 16040960203)) (node (node (lf 81000834017453136398098442) (lf 8265096193911231774748) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 1026937270790029396) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 999907975236206624) (lf 14295916739) (lf 14295916739)) (lf 14093884494345342271550)) (node (node (lf 3691241495) (lf 116556688949288) (lf 3691241495) (lf 3691241495)) (node (lf 102816283967642) (lf 7674539163777948139528) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120967257) (lf 7969876242132420296752) (lf 8120967257) (lf 8120967257)) (lf 3309887)) (node (node (lf 4362346525) (lf 864791191529979958) (lf 4362346525) (lf 4362346525)) (node (lf 125908377247941) (lf 8781623031379431981064) (lf 125908377247941) (lf 125908377247941)) (lf 53332690018337) (lf 1116978478555529244))) (node (node (node (lf 7158066364012550996100) (lf 125353654616164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 1035933474928508992) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 7969849206241004863510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906480301)) (node (node (lf 1433745) (lf 94565516541992) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 1008926171754922074) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 7231979450987862016036) (lf 14295916741) (lf 14295916741)) (lf 3178761)) (node (node (lf 5973155863) (lf 136347495825448) (lf 5973155863) (lf 5973155863)) (node (lf 864796144299327662) (lf 7231862342004387381256) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1117015867454554312) (lf 7674737348549831868472) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178833)) (node (node (lf 12013854883) (lf 963870384271835190) (lf 12013854883) (lf 12013854883)) (node (lf 118210990497987) (lf 972854491231813644) (lf 118210990497987) (lf 118210990497987)) (lf 15504023779) (lf 9329049640))) (node (node (node (lf 1613957) (lf 136348502573176) (lf 1613957) (lf 1613957)) (node (lf 7449468971) (lf 963880279876485192) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 855768595756744730) (lf 13893198023) (lf 13893198023)) (lf 2023635)) (node (node (lf 2214731785) (lf 954865381221548072) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 1117018059967430756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 7453313359374526644262) (lf 119311441748119) (lf 119311441748119)) (lf 3424537)) (node (node (lf 120409073885339) (lf 900814491930394668) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 6789194527430081380360) (lf 4765294659) (lf 4765294659)) (node (lf 15101305051) (lf 8191246185913173721150) (lf 15101305051) (lf 15101305051)) (lf 3277151)) (node (node (lf 30239724216359) (lf 7822284280641524072506) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852101) (lf 8191183108030599725068) (lf 48933703852101) (lf 48933703852101)) (lf 15369789637) (lf 1116992772206690358))) (node (node (node (lf 109960357789828) (lf 7084387479601361141788) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695688745) (lf 1026932872743518284) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573321) (lf 855785088431357984) (lf 123709085573321) (lf 123709085573321)) (lf 16712130791)) (node (node (lf 1269907) (lf 954873077803057192) (lf 1269907) (lf 1269907)) (node (lf 12953526455) (lf 7969624018563054534664) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 7969786166841337839658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309863)) (node (node (lf 2214846491) (lf 7527109351664846848054) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 7969849198544423469064) (lf 46734412161093) (lf 46734412161093)) (lf 105785658228184424664121374) (lf 3482023)) (node (node (lf 31339370061863) (lf 8412724206189379584058) (lf 31339370061863) (lf 31339370061863)) (node (lf 14564270277) (lf 882787994900365334) (lf 14564270277) (lf 14564270277)) (lf 16040911015) (lf 105561572507659)))) (node (node (node (node (lf 1138821) (lf 117657073221718) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 954868682575216704) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 7010555464011580047382) (lf 44535388872717) (lf 44535388872717)) (lf 16040878251)) (node (node (lf 112711552835717) (lf 8486511165991677591580) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466531) (lf 1117009263874408532) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 6494001601647080685604) (lf 14430134419) (lf 14430134419)) (lf 1040449)) (node (node (lf 118209782145171) (lf 117656200593448) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956087) (lf 792708304429383688) (lf 69823350956087) (lf 69823350956087)) (node (lf 136903762043093) (lf 7305766438277950718008) (lf 136903762043093) (lf 136903762043093)) (lf 3195205)) (node (node (lf 87046201075363972919820304) (lf 8265042165009354391606) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7822338331541218279556) (lf 6493929530858903093260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 12986944728738332016672) (lf 100064618266664))) (node (node (node (lf 4630585349) (lf 126451354222603) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 1116998269160849472) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 7674728322658879438870) (lf 5436465223) (lf 5436465223)) (lf 69826572574767)) (node (node (lf 1695883) (lf 864791188308672552) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 1117012562409291866) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573217476) (lf 8191210142822503530532) (lf 990910679573217476) (lf 990910679573217476)) (lf 3195149)) (node (node (lf 5973155849) (lf 7084369473998944649260) (lf 5973155849) (lf 5973155849)) (node (lf 860289795624386718) (lf 8191093033839028895752) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1558297154224275482) (lf 7674755362948341383224) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342673)) (node (node (lf 8338730055520019054755) (lf 1008906379606097974) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 6789149493632830849036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1892579) (lf 8456044555))) (node (node (node (lf 188423) (lf 864776894657396764) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 1008916275210747976) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 6789149501329412243482) (lf 16040714439) (lf 16040714439)) (lf 1728691)) (node (node (lf 5436088337) (lf 102263037575208) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 126452293828710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 8781478932684030279718) (lf 135804250415303) (lf 135804250415303)) (lf 3277083)) (node (node (lf 8043618171440365453450) (lf 954857687458938924) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6644359235) (lf 7969786148149640167432) (lf 6644359235) (lf 6644359235)) (node (lf 15101305045) (lf 8781623061066245931070) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 8486367067296275890234) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101460469257547055112) (lf 7969849200743446724620) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 15369543845) (lf 100064887291958))) (node (node (node (lf 352267) (lf 837755301054070812) (lf 352267) (lf 352267)) (node (lf 62126769446957) (lf 1117004865827897420) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322191048) (lf 972878680487821344) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16577781943)) (node (node (lf 12013723795) (lf 109958679560232) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 6272568599774962565128) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106603593) (lf 7231952435987167510576) (lf 48934106603593) (lf 48934106603593)) (lf 3162411)) (node (node (lf 2080595991) (lf 8264979114614571089974) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 7674728314962298044424) (lf 55531042021381) (lf 55531042021381)) (lf 123710025195679) (lf 3375481)) (node (node (lf 26940786647049) (lf 1035930177333149754) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399305) (lf 999881586956828694) (lf 14027399305) (lf 14027399305)) (lf 135805189808295) (lf 1008916274136809479)))) (node (node (node (node (lf 1204359) (lf 1117012563684425818) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 981890279399964736) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 7305739397988488773654) (lf 130306155323589) (lf 130306155323589)) (lf 130857723052202)) (node (node (lf 7527046280383705464964) (lf 1026906485403975708) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1008923972731666518) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7969741127546529169444) (lf 1744981) (lf 1744981)) (lf 925793)) (node (node (lf 963870385950048390) (lf 123152819290152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691405495) (lf 891787497707929608) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709622493385) (lf 8191210153817619808312) (lf 123709622493385) (lf 123709622493385)) (lf 3211591)) (node (node (lf 2886000675) (lf 8412634131997808754742) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 7453160222693544607756) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 123709890961617) (lf 116557292929064))) (node (node (node (lf 9463472261) (lf 126453166358630) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 7896161336625625464904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 7969885235038023893014) (lf 6375989323) (lf 6375989323)) (lf 131407076245678)) (node (node (lf 1433759) (lf 963870381587218472) (lf 1433759) (lf 1433759)) (node (lf 93696104730989123407855638) (lf 1026943868799320160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 6789167522324991524902) (lf 48934106488855) (lf 48934106488855)) (lf 3326221)) (node (node (lf 1269787) (lf 7084387488397454164012) (lf 1269787) (lf 1269787)) (node (lf 35737953509409) (lf 7231871349203642138632) (lf 35737953509409) (lf 35737953509409)) (node (lf 122610245066955) (lf 8191291218610912624696) (lf 122610245066955) (lf 122610245066955)) (lf 3473749)) (node (node (lf 11611185315) (lf 1026920779055136822) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489704943750) (lf 7010555458514021908492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1859747) (lf 1116987274916986924))) (node (node (node (lf 1237127) (lf 85769423487004) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 1026930674659786824) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 792723697592205344) (lf 62127843418185) (lf 62127843418185)) (lf 8121147479)) (node (node (lf 14026940557) (lf 981890277923356712) (lf 14026940557) (lf 14026940557)) (node (lf 66524816023607) (lf 630578716770140168) (lf 66524816023607) (lf 66524816023607)) (node (lf 122609976631447) (lf 7969849215037097885734) (lf 122609976631447) (lf 122609976631447)) (lf 3440925)) (node (node (lf 156132798865434) (lf 1026915281496997932) (lf 156132798865434) (lf 156132798865434)) (node (lf 15235326147) (lf 7305739390291907379208) (lf 15235326147) (lf 15235326147)) (node (lf 14832738461) (lf 8191246189211708604484) (lf 14832738461) (lf 14832738461)) (lf 3457381)) (node (node (lf 819750800901554310) (lf 900822188511789114) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 6125012669280108625942) (lf 110514274869385) (lf 110514274869385)) (lf 61029808136231) (lf 900825487650652224))) (node (node (node (lf 1400971) (lf 7527172387765978988572) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 963886876006727764) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322158224) (lf 972881979022753824) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1693419988264353848)) (node (node (lf 1286291) (lf 1008918473160097832) (lf 1286291) (lf 1286291)) (node (lf 1414164371814629418) (lf 7231799291609604079624) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901719) (lf 8781478938181588418608) (lf 8120901719) (lf 8120901719)) (lf 3506477)) (node (node (lf 6375596055) (lf 9150422830154240180278) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 7674737322161552801800) (lf 117111478853827) (lf 117111478853827)) (lf 122610245099679) (lf 3219847)) (node (node (lf 10920724715757726105608) (lf 7527172407557188288576) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 50033081294923) (lf 6789140491931134230550) (lf 50033081294923) (lf 50033081294923)) (lf 16711999689) (lf 109960223391816))))) (node (node (node (node (node (lf 548869) (lf 963886877550231636) (lf 548869) (lf 548869)) (node (lf 102816082665643) (lf 900825486107148352) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893214411) (lf 6494001593950499291158) (lf 13893214411) (lf 13893214411)) (lf 16644882632)) (node (node (lf 80999653353768227677749252) (lf 8412616103305648078876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995960976) (lf 1008922872280514644) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107619411) (lf 999906875724562464) (lf 6107619411) (lf 6107619411)) (lf 1941725)) (node (node (lf 116558702723204) (lf 1008922871206674472) (lf 116558702723204) (lf 116558702723204)) (node (lf 102816351084699) (lf 6051225685288554807304) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901717) (lf 7969849220534656024624) (lf 8120901717) (lf 8120901717)) (lf 3408183)) (node (node (lf 14966579351) (lf 8265006136212335362102) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 8191291192222633558024) (lf 125907840344261) (lf 125907840344261)) (lf 1004422578034032798) (lf 109960223064075))) (node (node (node (lf 1335443) (lf 1117015860944044043) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 1026926275673751616) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 7231979443291280621590) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941677)) (node (node (lf 1187979) (lf 1116978477951549468) (lf 1187979) (lf 1187979)) (node (lf 1466533) (lf 1117010363788755030) (lf 1466533) (lf 1466533)) (node (lf 121510599237843) (lf 7969786163542802956324) (lf 121510599237843) (lf 121510599237843)) (lf 3318163)) (node (node (lf 5972959255) (lf 125352782102568) (lf 5972959255) (lf 5972959255)) (node (lf 105015911309487) (lf 6272631650169745866760) (lf 105015911309487) (lf 105015911309487)) (node (lf 1117015867454570708) (lf 7969876246530466807864) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162443)) (node (node (lf 12013838499) (lf 954863185017077814) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 7969687071156861091852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 123709823844560) (lf 125353386082344))) (node (node (node (lf 11074117765) (lf 8456634379) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 8043744296414825070664) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 8191327228716233981974) (lf 14027448519) (lf 14027448519)) (lf 811059)) (node (node (lf 2214731789) (lf 100064014286888) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 1117015861346893920) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511405016791359471638) (lf 7010591501604692099110) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293455)) (node (node (lf 120407194837147) (lf 9150449846254446313516) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272048) (lf 6494019600652427411464) (lf 106115624272048) (lf 106115624272048)) (node (lf 999920078253801626) (lf 7305793463174249873470) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440987)) (node (node (lf 1026915284114751620) (lf 1116992771602710582) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 7453313345080875483148) (lf 48933703852103) (lf 48933703852103)) (lf 1603336999258325028) (lf 1008906378532012043))) (node (node (node (lf 79791760605864921497911300) (lf 7084369465202851627036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 954875279644983372) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 972868784883023904) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7986798679)) (node (node (lf 1204243) (lf 1116998268757737512) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 7231754255613330292744) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191327264458147414166) (lf 7674737338654227218470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326241)) (node (node (lf 14832345229) (lf 1116987274044571692) (lf 14832345229) (lf 14832345229)) (node (lf 15235375299) (lf 8781478916191355863048) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701911) (lf 8191327255104513048646) (lf 69825498701911) (lf 69825498701911)) (lf 3457383)) (node (node (lf 26940786663461) (lf 9150548933142830039098) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 792716001010778134) (lf 13490512009) (lf 13490512009)) (lf 15504007335) (lf 105560632983563)))) (node (node (node (node (lf 548883) (lf 116557293273172) (lf 548883) (lf 548883)) (node (lf 12550774955) (lf 7896161332227578953792) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921925) (lf 7969741119849947774998) (lf 44535388921925) (lf 44535388921925)) (lf 16040960171)) (node (node (lf 95118293082253) (lf 954848891365916700) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691405331) (lf 1026937271729553492) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 972891874627551264) (lf 14295916691) (lf 14295916691)) (lf 1040505)) (node (node (lf 5838725143) (lf 1008923970718318632) (lf 5838725143) (lf 5838725143)) (node (lf 1564735) (lf 7969687068957837836296) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 7969930285327948841008) (lf 8120901705) (lf 8120901705)) (lf 3350935)) (node (node (lf 6509830173) (lf 9150449851752004452406) (lf 6509830173) (lf 6509830173)) (node (lf 125907840311429) (lf 6051207673089068548108) (lf 125907840311429) (lf 125907840311429)) (lf 6510338129) (lf 1116978478823964700))) (node (node (node (lf 1089541) (lf 1117018060974129252) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 1035933475868033088) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 8191210135125922136086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1957999)) (node (node (lf 1695889) (lf 1116987273641295912) (lf 1695889) (lf 1695889)) (node (lf 34638441930791) (lf 1026940569324912730) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832836821) (lf 7305766427282834440228) (lf 14832836821) (lf 14832836821)) (lf 3211529)) (node (node (lf 3825475593) (lf 8456634408) (lf 3825475593) (lf 3825475593)) (node (lf 864796144299327646) (lf 7305649318299359805448) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1794139) (lf 7969885253729721565240) (lf 1794139) (lf 1794139)) (lf 3211601)) (node (node (lf 15235080355) (lf 981884781841825846) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 7010501415318493364236) (lf 127008023060679) (lf 127008023060679)) (lf 1876195) (lf 136348502523944))) (node (node (node (lf 13221798021) (lf 136347898544139) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 8265123239698251857992) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 882790193923620890) (lf 14966972619) (lf 14966972619)) (lf 2023603)) (node (node (lf 3288473609) (lf 981886979388424232) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 125352782200932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 7674674288259443916838) (lf 122610110881991) (lf 122610110881991)) (lf 3522841)) (node (node (lf 120409073868947) (lf 918828889500385324) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 7231916385199915925512) (lf 5033730115) (lf 5033730115)) (node (lf 14832853205) (lf 7969930293024530235454) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 56628540153895) (lf 7896071256936496496698) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 7231979437793722482700) (lf 44535120437257) (lf 44535120437257)) (lf 15369789605) (lf 1116992772475125814))) (node (node (node (lf 109960827576454) (lf 7822257242551085383708) (lf 109960827576454) (lf 109960827576454)) (node (lf 62126769446959) (lf 1026932873683042380) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556937) (lf 882806686598234144) (lf 123709085556937) (lf 123709085556937)) (lf 16712130775)) (node (node (lf 1466515) (lf 963880277192015912) (lf 1466515) (lf 1466515)) (node (lf 16711622839) (lf 675614713043927048) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 7010591503803715354666) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326247)) (node (node (lf 2214846487) (lf 7822257256844736544822) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 8191210127429340741640) (lf 55530505183301) (lf 55530505183301)) (lf 105785658228184424395685918) (lf 3359091)) (node (node (lf 26940786663433) (lf 1008908579568877626) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 891795194289324054) (lf 119310502109321) (lf 119310502109321)) (lf 16577781959) (lf 954873081225707592)))) (node (node (node (node (lf 1204357) (lf 1117010364392734806) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 8265105220901695832128) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 7969786155846221561878) (lf 114912724082885) (lf 114912724082885)) (lf 16040681643)) (node (node (lf 112711552966797) (lf 1008892085954936860) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466515) (lf 116556689178708) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 6789149506826970382372) (lf 14698569923) (lf 14698569923)) (lf 991345)) (node (node (lf 118209782210711) (lf 1008926169741606952) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576148527) (lf 828737101985218568) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709622509769) (lf 7453340390867895566392) (lf 123709622509769) (lf 123709622509769)) (lf 3227973)) (node (node (lf 1335331) (lf 900819988549009462) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 6789077436038792790028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 123710025212121) (lf 105562176487464))) (node (node (node (lf 2483134469) (lf 126453166243942) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 8265060189303468556360) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 7969876227838769135638) (lf 6376005711) (lf 6376005711)) (lf 69826438291503)) (node (node (lf 1302663) (lf 900819985864507432) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 119855224062042) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 7674737337554715590692) (lf 1761367) (lf 1761367)) (lf 3244301)) (node (node (lf 1261056277933719574) (lf 819749697698054188) (lf 1261056277933719574) (lf 1261056277933719574)) (node (lf 35738356228145) (lf 6494001586253917896712) (lf 35738356228145) (lf 35738356228145)) (node (lf 1558295504352788506) (lf 8191264197013148352568) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375445)) (node (node (lf 1351717) (lf 1008906380545622070) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 7010510422517748121612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15504007363) (lf 900814492802809900))) (node (node (node (lf 319495) (lf 918820090991149084) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 9150593976835685220424) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 7010555466210603302938) (lf 16040845519) (lf 16040845519)) (lf 135255098540210)) (node (node (lf 5436219409) (lf 900825483422728232) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 1117019159881777254) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 7231979452087373643814) (lf 119311441649815) (lf 119311441649815)) (lf 3326235)) (node (node (lf 8043618172539877081226) (lf 9150548925446248644652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 8191147077034557440008) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 8781650082664010203198) (lf 15101305037) (lf 15101305037)) (lf 3375461)) (node (node (lf 127005338427555) (lf 864793390553235514) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912455614661) (lf 7969930265536739541004) (lf 114912455614661) (lf 114912455614661)) (lf 1062975421309026468) (lf 1008908580441292858))) (node (node (node (lf 614411) (lf 7896071240443822080028) (lf 614411) (lf 614411)) (node (lf 62126769446953) (lf 112158642667596) (lf 62126769446953) (lf 62126769446953)) (node (lf 8265082710607389065360) (lf 999900278654697504) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16577650871)) (node (node (lf 14161207443) (lf 109959619084328) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 6493929528659879837704) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 7305739412282139934768) (lf 5973401685) (lf 5973401685)) (lf 3195179)) (node (node (lf 4228112411) (lf 8412553067204515938358) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 7969876220142187741192) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 123710025162959) (lf 3408249)) (node (node (lf 31338833158153) (lf 1116994970223247418) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270217) (lf 6125057705276382412822) (lf 14564270217) (lf 14564270217)) (lf 9076870067985174806694) (lf 1008916276754251848)))) (node (node (node (node (lf 1597575) (lf 1026943869403299936) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 981890280339488832) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 7674674279463350894614) (lf 114912724033677) (lf 114912724033677)) (lf 129757540335786)) (node (node (lf 7527046286980976582794) (lf 1035913683719208988) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 1035945569556414550) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522516036) (lf 8191102056431446442020) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 925761)) (node (node (lf 963870386419851398) (lf 123153758814248) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691405487) (lf 936823494652723208) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930389) (lf 8781505964177399201848) (lf 136904298930389) (lf 136904298930389)) (lf 3227975)) (node (node (lf 3422871587) (lf 918834387058524214) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 7674521151578461880332) (lf 1630279) (lf 1630279)) (lf 1013431976714764496) (lf 117656804573224))) (node (node (node (lf 1122437) (lf 136348502524016) (lf 1122437) (lf 1122437)) (node (lf 1062946280693858444) (lf 8265096218100487585864) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 8191246163922941165590) (lf 6375989319) (lf 6375989319)) (lf 62129856716849)) (node (node (lf 1695903) (lf 981884780365135912) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 1035951067114553440) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470535) (lf 6789194543922755797030) (lf 52232641470535) (lf 52232641470535)) (lf 3162383)) (node (node (lf 50031738724379) (lf 9150422824656682041388) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 7305658325498614562824) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245066907) (lf 8781587028970692018232) (lf 122610245066907) (lf 122610245066907)) (lf 3490133)) (node (node (lf 15369281699) (lf 1035927977370370102) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 7969786150348663422988) (lf 1646665) (lf 1646665)) (lf 1876069) (lf 94567060717612))) (node (node (node (lf 1368199) (lf 85770363011100) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 1117002666804641864) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 828752495148040224) (lf 62128917192781) (lf 62128917192781)) (lf 8121147447)) (node (node (lf 11879456905) (lf 1008911876090232872) (lf 11879456905) (lf 11879456905)) (node (lf 3825655849) (lf 6051162634893771505672) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 8191210143922015158310) (lf 118211661586583) (lf 118211661586583)) (lf 3490077)) (node (node (lf 156132597514252) (lf 1035922479812231212) (lf 156132597514252) (lf 156132597514252)) (node (lf 13624729795) (lf 7453313342881852227592) (lf 13624729795) (lf 13624729795)) (node (lf 8265136760400524181660) (lf 7969930296323065118788) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3506533)) (node (node (lf 1035923583015338118) (lf 9150503897146556252218) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013063) (lf 6789095455934860443670) (lf 119311039013063) (lf 119311039013063)) (lf 13208400242012121219110) (lf 918839882200645639))) (node (node (node (lf 1663115) (lf 7822320292945868685340) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 963886876946251860) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 999903577189629984) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16712130777)) (node (node (lf 1745043) (lf 1026932871938015272) (lf 1745043) (lf 1745043)) (node (lf 1414164371814629402) (lf 7305586267904576503816) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332425) (lf 7231979457584931782704) (lf 53332287332425) (lf 53332287332425)) (lf 3522861)) (node (node (lf 10671579287) (lf 7379562420672666271798) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 7969885227341442498568) (lf 125907571876035) (lf 125907571876035)) (lf 1008928926708973774) (lf 3416479)) (node (node (lf 1400875) (lf 7822320312737077985344) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 7010501420816051503126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16711983305) (lf 1117002667811340360))))) (node (node (node (node (node (lf 548871) (lf 1008922873824018516) (lf 548871) (lf 548871)) (node (lf 11745468587) (lf 900825487046672448) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 6789149499130388987926) (lf 14698504387) (lf 14698504387)) (lf 16644866248)) (node (node (lf 81000833945388945089052676) (lf 900805695837372444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105564995944592) (lf 9150593983432754987092) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430150867) (lf 936857579513495584) (lf 14430150867) (lf 14430150867)) (lf 1933532)) (node (node (lf 3691175955) (lf 1026937269984591912) (lf 3691175955) (lf 3691175955)) (node (lf 104466155454634) (lf 6789095448238279049224) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769417) (lf 8191210149419573297200) (lf 66526963769417) (lf 66526963769417)) (lf 3359035)) (node (node (lf 14966841503) (lf 8412580088802280210486) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 8781587002582412951560) (lf 125908377215173) (lf 125908377215173)) (lf 1843297) (lf 126452897726475))) (node (node (node (lf 1597587) (lf 1117015862219309152) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 9150611986836148224064) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 7305766419586253045782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906676941)) (node (node (lf 1187975) (lf 864785690750451752) (lf 1187975) (lf 1187975)) (node (lf 1515685) (lf 8412724223781565628506) (lf 1515685) (lf 1515685)) (node (lf 14564368595) (lf 7010591500505180471332) (lf 14564368595) (lf 14564368595)) (lf 3326211)) (node (node (lf 3825393673) (lf 126451354222632) (lf 3825393673) (lf 3825393673)) (node (lf 105015911309471) (lf 6493992579054663139336) (lf 105015911309471) (lf 105015911309471)) (node (lf 1117012018962530504) (lf 8781532985775163473976) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3195211)) (node (node (lf 15235063971) (lf 8265105215404137693238) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 828739301008474124) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1859683) (lf 125353654517800))) (node (node (node (lf 13221601413) (lf 9329164400) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 8265105225299742343240) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 747682203089240090) (lf 14966989007) (lf 14966989007)) (lf 1666396739890462770)) (node (node (lf 3288473613) (lf 864793387331960872) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 1035953266137808996) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110882003) (lf 7231952430489609371686) (lf 122610110882003) (lf 122610110882003)) (lf 3326223)) (node (node (lf 102814874558611) (lf 864785694911365164) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953518256) (lf 7674611221371986198536) (lf 12953518256) (lf 12953518256)) (node (lf 990912328639266970) (lf 7969876249829001691198) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162463)) (node (node (lf 1368103) (lf 7379562422871689527354) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 7674674273965792755724) (lf 44535120453641) (lf 44535120453641)) (lf 195719848296484) (lf 100064618741814))) (node (node (node (lf 110510650499205) (lf 819740901605031964) (lf 110510650499205) (lf 110510650499205)) (node (lf 1450033) (lf 963882478899740748) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 882798990016725024) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7986798647)) (node (node (lf 1812127763) (lf 105561572507688) (lf 1812127763) (lf 1812127763)) (node (lf 8120705081) (lf 7453115184498247565320) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002144061571222) (lf 7969885243834116915238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211559)) (node (node (lf 120956816408716) (lf 7084387493895012302902) (lf 120956816408716) (lf 120956816408716)) (node (lf 8338874188302428700867) (lf 7231979435594699227144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69825364451415) (lf 3539303)) (node (node (lf 31338833174565) (lf 963872583295090746) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013061) (lf 828744798566613014) (lf 119311039013061) (lf 119311039013061)) (lf 16577847527) (lf 1116998269764829248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923973335646294) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649251) (lf 8412670166292385923136) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921869) (lf 6494019608349008805910) (lf 44535388921869) (lf 44535388921869)) (lf 15906660523)) (node (node (lf 112710479126669) (lf 981870489130188828) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499315) (lf 1035944470044786772) (lf 1499315) (lf 1499315)) (node (lf 14698602707) (lf 999917870841004064) (lf 14698602707) (lf 14698602707)) (lf 1040497)) (node (node (lf 5838921751) (lf 117655261069352) (lf 5838921751) (lf 5838921751)) (node (lf 35738356244535) (lf 738665108095631368) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622509781) (lf 8781623053369664536624) (lf 123709622509781) (lf 123709622509781)) (lf 3547567)) (node (node (lf 6509830161) (lf 864791192469504054) (lf 6509830161) (lf 6509830161)) (node (lf 125908377182341) (lf 6124994649384040972300) (lf 125908377182341) (lf 125908377182341)) (lf 53332689952801) (lf 85770967695388))) (node (node (node (lf 872488965) (lf 1117018061242564708) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 1116998268758130752) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 7305793441184017317910) (lf 1695823) (lf 1695823)) (lf 69826572574823)) (node (node (lf 1302667) (lf 94566456066088) (lf 1302667) (lf 1302667)) (node (lf 34638441930775) (lf 1026940570264436826) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564368581) (lf 7674701308757696561188) (lf 14564368581) (lf 14564368581)) (lf 3227913)) (node (node (lf 5972959241) (lf 136347898544168) (lf 5972959241) (lf 5972959241)) (node (lf 864796144299262110) (lf 7674584199774221926408) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909840411) (lf 8191246182614638837816) (lf 52232909840411) (lf 52232909840411)) (lf 3244369)) (node (node (lf 12013887651) (lf 981884782781349942) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 7969732107153134878732) (lf 127008023044291) (lf 127008023044291)) (lf 15369789635) (lf 136348770959400))) (node (node (node (lf 1105927) (lf 136348771008632) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 981894678385999944) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 6272631660065350516762) (lf 16040714443) (lf 16040714443)) (lf 1859795)) (node (node (lf 5435957257) (lf 1008908577555300392) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 1117018060370149476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653084887) (lf 7969822193439333613606) (lf 135804653084887) (lf 135804653084887)) (lf 3162395)) (node (node (lf 6862900449933387776138) (lf 918828890439909420) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 7305703361494888349704) (lf 5033746499) (lf 5033746499)) (node (lf 14832853197) (lf 8191291221909447508030) (lf 14832853197) (lf 14832853197)) (lf 3342687)) (node (node (lf 88858040197222780681601030) (lf 8265006138411358617658) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 7305766414088694906892) (lf 48933166948361) (lf 48933166948361)) (lf 15906676933) (lf 100064618856502))) (node (node (node (lf 106507) (lf 8043618171436002656284) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 1035940071998275660) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 891813885987192864) (lf 123709085556881) (lf 123709085556881)) (lf 16712130743)) (node (node (lf 1728659) (lf 1008916274136809512) (lf 1728659) (lf 1728659)) (node (lf 136902151184567) (lf 6051207670890045292552) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 7969822195638356869162) (lf 1777753) (lf 1777753)) (lf 3408169)) (node (node (lf 4228128799) (lf 7896044233139708969014) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 7305793433487435923464) (lf 55531042054213) (lf 55531042054213)) (lf 123710025195735) (lf 3391859)) (node (node (lf 31338833174537) (lf 9150611983537613340730) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490495625) (lf 936831191234117654) (lf 13490495625) (lf 13490495625)) (lf 15503777959) (lf 963880277192015879)))) (node (node (node (node (lf 1335429) (lf 1117010364661170262) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 963875880890449984) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 7010591492808599076886) (lf 121509793849541) (lf 121509793849541)) (lf 130857723248842)) (node (node (lf 6346382602072256233604) (lf 1008892086894460956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 1117009264277127252) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 7305658340891777351716) (lf 14698569875) (lf 14698569875)) (lf 991329)) (node (node (lf 819742003734659206) (lf 119855223881768) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216705591) (lf 855758700152094728) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904298930391) (lf 7674701319752812838968) (lf 136904298930391) (lf 136904298930391)) (lf 3342661)) (node (node (lf 2617548835) (lf 900819989488533558) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 7010438364923710062604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 123710025212113) (lf 109960223064104))) (node (node (node (lf 4630618117) (lf 1117019160485757030) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907620) (lf 918844282663174216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 8191237156723686408214) (lf 7449747535) (lf 7449747535)) (lf 16040911055)) (node (node (lf 1433735) (lf 918834384642424872) (lf 1433735) (lf 1433735)) (node (lf 65424633159703) (lf 1117012562812010586) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 7969885242734605287460) (lf 52232775721031) (lf 52232775721031)) (lf 3260685)) (node (node (lf 1261056277933637640) (lf 9150404810258172526636) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 35738356228129) (lf 6789149491433807593480) (lf 35738356228129) (lf 35738356228129)) (node (lf 122610379350219) (lf 8781560007372927746104) (lf 122610379350219) (lf 122610379350219)) (lf 3391829)) (node (node (lf 55528088969251) (lf 8486529194683838267446) (lf 55528088969251) (lf 55528088969251)) (node (lf 8486466154191170060422) (lf 7969741114352389636108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15504007331) (lf 963864887317676076))) (node (node (node (lf 581639) (lf 981870486713860124) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 1008916276150272072) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 7010591495007622332442) (lf 62128917192783) (lf 62128917192783)) (lf 8523817079)) (node (node (lf 9731940489) (lf 918839882200645672) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558569) (lf 136347898544240) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415255) (lf 7305766428382346068006) (lf 135804250415255) (lf 135804250415255)) (lf 3375389)) (node (node (lf 1286173) (lf 981879285223211052) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 7010591485112017682440) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 7674737355146901635140) (lf 15101304989) (lf 15101304989)) (lf 3391845)) (node (node (lf 127005875298467) (lf 9150449853951027707962) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125765) (lf 693636808134836246) (lf 119310502125765) (lf 119310502125765)) (lf 1892455) (lf 102263910432826))) (node (node (node (lf 1155211) (lf 864776897878818844) (lf 1155211) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 1117004866230616140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 941365585509941392) (lf 1071957873766367264) (lf 941365585509941392) (lf 941365585509941392)) (lf 1117028512710705334)) (node (node (lf 12013756563) (lf 954875276826345512) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115739) (lf 6789077433839769534472) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510288983) (lf 7674674293757002055728) (lf 6510288983) (lf 6510288983)) (lf 3244331)) (node (node (lf 6375596059) (lf 8486340043499488362550) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 8191237149027105013768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123710025162911) (lf 3449251)) (node (node (lf 31339370061833) (lf 102263038017594) (lf 31339370061833) (lf 31339370061833)) (node (lf 7969930299079227113608) (lf 6272631657866327261206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16711999717) (lf 1026930675263766600)))) (node (node (node (node (lf 1204363) (lf 1035951068658057312) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 8486511185782886891584) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 7969822184643240591382) (lf 121510062301325) (lf 121510062301325)) (lf 130857051963562)) (node (node (lf 7527046286980775231620) (lf 1035913684658733084) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 1035945570495938646) (lf 12550824083) (lf 12550824083)) (node (lf 186922882998354) (lf 7969759141945038684196) (lf 186922882998354) (lf 186922882998354)) (lf 794689)) (node (node (lf 7896026205551422750854) (lf 1035953265466703912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691405471) (lf 972852292208558088) (lf 106115691405471) (lf 106115691405471)) (node (lf 136903762026697) (lf 7305793459875714990136) (lf 136903762026697) (lf 136903762026697)) (lf 3293511)) (node (node (lf 6644097059) (lf 918834387998048310) (lf 6644097059) (lf 6644097059)) (node (lf 56630151028807) (lf 7969669056758351577100) (lf 56630151028807) (lf 56630151028807)) (lf 123709958095064) (lf 123154362794024))) (node (node (node (lf 11074084997) (lf 136347495825419) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 954873079682203720) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 7674755344256643710998) (lf 7449731143) (lf 7449731143)) (lf 974947)) (node (node (lf 1695919) (lf 1008906378532012072) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 1035951068054077536) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907527) (lf 7305703377987562766374) (lf 65427317907527) (lf 65427317907527)) (lf 3211535)) (node (node (lf 85231410240267290920763402) (lf 837764097147093036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624272048) (lf 7674593206973476683784) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610245001371) (lf 8191327247407931654200) (lf 122610245001371) (lf 122610245001371)) (lf 3539285)) (node (node (lf 11611185285) (lf 1035927978309894198) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 7010591487311040937996) (lf 44535120453701) (lf 44535120453701)) (lf 55531981545509) (lf 864791193073483830))) (node (node (node (lf 1630343) (lf 7084324429206577840156) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 109959619412040) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 972867685371379744) (lf 62128917192777) (lf 62128917192777)) (lf 8523800679)) (node (node (lf 14026940553) (lf 1026926274868150312) (lf 14026940553) (lf 14026940553)) (node (lf 66524279136297) (lf 6272523563778688778248) (lf 66524279136297) (lf 66524279136297)) (node (lf 122609976533143) (lf 7305793449980110340134) (lf 122609976533143) (lf 122609976533143)) (lf 3522845)) (node (node (lf 156132798865420) (lf 1035922480751755308) (lf 156132798865420) (lf 156132798865420)) (node (lf 14161600707) (lf 7674674271766769500168) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 8191327254005001420868) (lf 1826911) (lf 1826911)) (lf 3539301)) (node (node (lf 1035927981061849222) (lf 918836587021303866) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399367) (lf 7010456384819777716246) (lf 14027399367) (lf 14027399367)) (lf 13208400238163494748198) (lf 1026926277485690944))) (node (node (node (lf 1155085) (lf 7896107269240841109532) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 8265123246295321624660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 891820483057057824) (lf 1728595) (lf 1728595)) (lf 16712130745)) (node (node (lf 1286277) (lf 112157702848552) (lf 1286277) (lf 1286277)) (node (lf 1414162721943142426) (lf 7674521149379438624776) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769429) (lf 7305766433879904206896) (lf 66526963769429) (lf 66526963769429)) (lf 3244337)) (node (node (lf 12819095707) (lf 7527136373262611120182) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 8191246156226359771144) (lf 125907840311491) (lf 125907840311491)) (lf 1008928926708973726) (lf 3359103)) (node (node (lf 90067113590792198824411146) (lf 7896107289032050409536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 7231862349700968775702) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 136354878750920) (lf 1117002668079775816))))))
set_option maxRecDepth 524288 in
private def p22139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26a6ccc355072d21ae0428e0704011e0631282388efb0d6c1ac865482ef05dc35e423384661a1a168c2d102311dee01f8d868ef31a0430242d18cea0b2a164c2c90c9a0b42375c6eb07491dde037886a8ee301546e8476d818a37ba3b5c05f1b311da621c8e3083ff01cc0ff4765819e389a3b0c4351c291d662198e208ea7091c6f4406580a201920e7c055039d02260378088840701cc101420180e608020a0c07102810e9602b83a4810b01bc04243ff80ea0ffa1d1c05707450ea602b83a8874f015c1d341d380aa074a0e8c05503a10ff603a83fc810f01bc043408b80de022a200c07508011b2e3bb86ca8e4b1ddc3ac46d98efa1b62351c7710d451af63bc86bc8e1f1de439246fd8e1e1bf2378c70f0de11b7e38786de8d9b1c3c366473d8ea61cf236ec7530db91d6e3b587648e471dac391474f8ed61d6a323c7810c8d1d2e3c087608e1b1c343a747338e1a1cca38bc70d0e2d1c4e3b4874a8dc71da437146a18ef61a82353c77b0e25191e3b68646801f1a9c00746a38d46003a350c6a1001d380e02e8e029b7719b46dd447d80f611f2204c07d0811027e03b809e813701dc04d41db80ba076a0f1c05d03c5077e02e81de83bb01740ee41e180ba078210ac07b04290ed602f83b4822f016c08b411d80b6047208fc05b023d01b602c806c813301dc04c409780ee025a04ec0770139046e02d811a8233016c08c4d6780f2359a0a8c07902a1053e03c814e82a701e40a943b780be0eda1dcc05f07710ece02f83b29b1f0d746c74df984ca37e2723c5b900551d3631186868777017c1dd470b8e9a1c2a394c70d0e511b3e3bc86ce9c8b01bc063821f006a0212721c0270731379e02c8de69c670684131805d1c6539060d081c49bb725e418889c28d8711442fa40a38d86028a01dc03b00b2376a71fc695156938f60708e3b888e0302435cde10111218e431831310d538e602d8de69c6f09641424e358c7a118a719c5eb03b9055603c81549c63014403a871f1c3d38be3b787629c5b0ef423d4e2b8e361c9e3bd87269c5301ec12980c09c4f0f342304e25815a02fc1414e23815a0a1270fc43100a20d3c70f4e2180a2387e1e383a49c3b378404246c78d8e028a70dc4af0a55386605480bb050535f62c78d7c8d7b1af4051488f831a223a6e8cdd103a11dbe3be876f0c8d385e18888b09c2b163c2334e13815202ec1424e1184ae37f26efc00f0146377c35046f98e9a1be2706c0e91c19383e05f847a9c1b016c0c284d102311c563b887149bdb0fac1c947218e1a1c826f0cded01451afe35f80a2827f0be40518de1027d35f605184671afa1af2705c68d1599371e074805b1b8d07fe17c81fe9b9301746e44dff80b237fa704c7330e1a1aea703c6f90e9a1ae2702c0d9045a09fa6f9c07701b208b46f946a98d521cca701c25503b501a602c803d00d203741a14e01815202d46f34dc984aa3722362c6c501451cde3be87369bff03746f34dfd82fe0cca6fdc28b062e0bf26fcc449018137de22a85808deb08040518ddf0de91bce3bc86f29b3b00fc6ce4dd980b2037c1f9806c8dd31dc437446af8ee21aba6cdc05b1bb11b2602c803d1b35044602980a30d920442383c7810e0d37d605e83328d671dec3594dd78b86191c6eb87549be7011404b4de980e601540cd8de904021b9c6f8c77b0de937be0b581590146021c6f6c6bd0ef21ac238fc7210d53028c35486c68d831b04051471d8ee21c72375c6eb0e9a1c7a6f5c44d0b0937a60cd81d09bcf00f4034470180fa110c06046c98d921dc436046a58d4a1c02369c7690da5379613082ce9bc701246cf46d18ef61b4238cc7790e3137863688ddf8ef61afa6eec0a904fd376e06b80689bb303a408b4dd78f021db26eac6a50dd5055607581549ba7095c06c82829ba31bac05186a50d890fb61f6806a9b9f01e407881549b9b02a405583329b9701741308dc98342076a6e3c183022d01ae02c806a915f22ac34788ae9b8b017413081a103b9370e6df89650d1e25826e0c07902a936fe346869512c50cb6228859c86570cb405d832a9b7b02f41974383870615642594dbb8a261a0a6dcc1ab035a1952047c08f0859056e09e815a9b6f19bc17786829b6b36440154db3808a0712381c7810e0536c6241849e8577043c15d46db8db61ce63bb87389b5f0d1c34085a49b5b1cd43a1c7810e8536ae2ab81669b531cd43a0c7810e81369e2ad808f02cd369633484f71b47043c261447d84ba0852239c473015a11f26d0c015004e0e4a0d2c1a503460c2a6cfc05901ba01a26cec0591b370fd403544eb86ba13aa6ccc3b51b2f178c2f686549b2b0a441544d93816602e40154d91834a069c32a4d8f80be112c1d94d8d88aa03026c5c0ef09313626324864f09cd361e02c80688e8f1de43a34d8581d204126c1c62b0d0d36062308d7f8e3235f63bc872a9af7096431d44eb80fa112c20444e589d6192c2724d798b2e1a1a20ac07d06ae10522bfc44500be0f541aa83b48afb15fc05e857c882b105422184089aef12442498653055235d60e181bd005535ce5cb812517a535c62ad86868eaf1df43ab4d6f8c5635b62aa86869ad7194c325817d02fe0b326b4c46b08e203023bfc7810efd359e07c81509aab122c246802a85cb35546a585db19b90b6e16d82e511810b5e0e682d703f1) (ReplayFast.packedGroup 6 0x1f0c0c887be8fb71fd40c887da9e97088c13f4f498aa21a1a7a3c79d021e1e4a650c1ed03d232823fcc7c1039a1fe27a2c7c30d361f1a7a1c629038220e641c82a89e83006c0088f3f8c4e3cf6343855b02093cee02e805b051e0b3a79cc05b00b23ce460e8b5f024231c279cc05b00b23ce457f812316393ce6096812717dd3cde05c80a708f53cd61fa806c9e67193c32981b29e6305f4797c4d502313cb61a583c107453cae12781d087db01041f64f239b260ed237bc45307691a8e1ab8408840300d41258199043a1a8c37b82009d8f14f46e04e799b72076a733c3650ca915e60b08ec68807153c20185789ccb14542ce8ef31ad105560aa81669c87121c717c6750ca920ee01e806a906b147c1c1482b8aae168240bc1670086026a409c67509c51f662b185308fab0df41c4802a8fa7005472147c9808e027a3d1c07d00f639922d3c7d9102e15143ec86830b4e1f545d087c900fa01ec3d18e590f4d1e8e2de86030a421a6c3d145a78a8a2e843ea87d90f92169c34787d29013349c5b283c31a61169e2a28ba10faa1f643e485a70d1e20ea3b3cb37198e0f0c66445a797420734333807d00ee01ec312861d047208ec30d85a704ce06d431685dd0ece1bc416e81f88f9301f403d87c90f5620d414581cd0cce1f5c41585a90c4a205c30d86830c5a180c28c851f1c5e204c24088088fb301f403d8e590c011f5e03b807b0c52070411d47d58fae1a543ec8e670d361f52733c01f00261eec733851d0209399e2a28683102f02cc058807d00f6192433588169b530dbc16e806316b131460dc85c6989f01f403d861b016602c403e807b1ccd31265ce86029743151405880af014a0ccc141833e973b146478f4b9997422e742068b989743103c2088c329613145c78f481b88da169240bc63b0c3d1516178854510171a5434688468f9b146c25947bb80ee01e46d547af85060d0a3c6c07d00f215343d742bb8cd20aea3c0c48109ea127a2a2ce770fb21e043dd878d027a206c2a2854d104d15163ec8e770f021eec3c6813d10361f3403e80791e4615142a388170abe11fc244880b160b19a408784f5098636a424f4827803e004c08247bb8f76155c41347bb80ee01e40b347af8912151a3c0c2a70f761e043d780a500ee004c03d80791b0e2c245d08c5117b2313c582821b067a04846244b0980fa01ec0dc8e59105d1eee58487cc8f031f343dd878116130c5c4274781814a01dc009807b00f21e0419e8bdf1b0e312c0908b089cef02bc73c45e18bc21952413ce77104d3ca60dc8ed09e4f02c405282829e4b00840e2442988f610a2791c07d00f2123c2a34f218d0a059a78fc66d0d051c7e38f83a29e3b096c0d481dc9e3709547894f19920e23dc1b688ea9e2f1c1c17d4f15835e06c432a4f1383420772788c5831e1f02a423c4e7d86aa39f2786c58b0b222e12785c2c5022d3c260bf8303029d3c1e22983b89e0b094c1118f0383460852780c0271dca35540824eff8d1a1a545694efd8d2a1a3452f4efb9df23bec3478693145d3bee56b869d14653be634a868d0d3228c21d5c3ab00553bce02d8ef29def013472e4ef58c3e188c204400f8e52003a779c05f09c93bc60cc8bf49ddf14bc1fe4eed8da61adc0434eeb8c461862774c4211d7d1ab635086ac9dcf01340154ee58b6a3b8e33986549dc308fc0cc821904013b7e0be80f1023d3b7622883b88737112c1cd4edb8cde0bb43414ed984620a1e06c809a85030a1c05582809daf0c6c14b83069dab095c1994e3d868e38f42d24ed3999e0abc6064ed18b52170a767c48109e2127a3a5c74b0ea9375e2d48dd69d9b154c3434ecb8aa612ca764c48f0a853b1e075814e9d8b12241c14ec384ba0cc2760c48909650e6e1ae83b487230e4400c839a9d7f036c04d48398ca21752419c8390d1e20ca75ec29106153aee39b87570b82190c24e4eb98cea0b3275bc38b0ba93ad6106830a9d671ce43844eb18b5a185a757c4830e8a1ce424f4ead8d4e1cb2755c5b10b5e00aa754c20d0c313a9e10683069d4b120c29a4ea384ba0c0c6fe43d786aa0f5c1d94e2f9c5e1772750c6b30e351c2e2d986168633090c19c86c50e160c6274fc0c7082200dc3bb45798af2123c2a04e9d82fa03c40a74e9b8c5610aa74cc53d1acd393605685b31c9921ae0be8116848f0d5426f8e568337091c0cd886a9d2f032401b8413011139663108e589d2b0a0c05f84769d2702a41414e478b76391a748c52d0b093a3e2ac868686c30d841af86549d1b106c343413f80e6092409f4e8b84ae0cf47404e898efa0e4a743c44507693a1612b827e9d070a3c1544e8181c20a1273fc451077539f61ec83b49cf710d435e4e79803e045a73bc69b108139d60c281169ce7096413f4e7184b20a0a737c0e108ed39b618f80c09c7b095c0c38e3c9cd7061c6c64e69820a03b41544e678c7639962d9861c9cc7144424383829cc316442304e5f86960e8a6fcc18300b637e272ec77d072d396e22a8e4c858f0b1c16286549b1b09946c64e598b5a187272bc451076539562098086883f11141d9416581b6059420f80989ca70d541c94e5180520e52727cd9103893936132863a9c971b840c94e4986aa0eea718c45306aa0ed2713c34b0749388631282369c2b0d541ec83969bdf1cac2304de984ca0cc26e8c0db083a)) (q (ReplayFast.packedGroup 6 0x67e05c80a708ed06760cf819d0c8d0ace28388148223176c12786c10e3a0ea4006835306a2044415b82b30cf6191c3b945078d1a2062050c5870a0e1e54050805900be161c1de8f3716f502862c987950a0e02841de80b9014e016423d82a7165d164e3ca8507077a02e4053805908f62d7a050c5070f2a028428485930ea21b2c09c410b8ab2042a350c64f0c9213a2050c3bd0172029c283847b0141042e00d80111e7902863ca8059014214245c140a180b21e545c283bd020e386c5b9852b069600e425686a101422d4408586868f07181c30285ab0ba9042e05b80a70c0e18a414140a180b6016457f816d00ba2cfc0cb81e501a2028408546a180b201bc0388ae9161606340b087828217090402786c51baa042c0e740a180ba016459f824100b62bfc05c80b5009e02841cf843903a22e0437386a101ce2c2c29f85808a0f1e541de810700b6141c70d87f5078620c45aacf37024230ca3b6c0710ed920c60838e1b103b02e4053847b19011fd605c80a700be1fd423d8c868feb02e4053805f00b611ec0908c388a0f1a5c28383c90fea1e541de81070172029c02e847b19d20a9c65c81e90f59201e62081211919141e08388070a0e1a4442548078f2a0ef405c80a700be11ec6b047f98ce23d723fbc16d188d1fd63ca83bd0a121fd479b8d388feb0ef4083805f0a5612bc79b87a88f8730640908c6c8f5334ac3d2c3c31a451e6e0908c7e8f2b117c08387948f2f0d3c1fe47958d2e20f23c9cb5b0f130f1c1e68d1e8a9f153c34341079e76041a1b9c69b1085041e3ca86811886017c02d810706e61e241e383cd0f26049c2578c2e8f27017c2578d1e8f131e54083851f0a261a043e087f1021e330c08087f500b61e240c68be686e71e54083851f0a260dcc3fa87c10f261fc21b9c795020e144c3408c4306e6117c40887c70f27043c3ca851f0d02310c02d805915ee0b747a743738f86203c648879e820f1e543408c4300b6016400e801116aa1fe441887a9072e041c3e187f5100e0dcc40e41078f2a1ea429184b5003a004462187f9072e1a04083879700b601643c9879b0f4a0dce1b78b5905622bea083c7f90c06175c08387c108be1f1a083c01d00220e5c02f805b00b2013c16e81c915ee2d645ad810708660d2c1df83a70f0a1fb43fb871b06e61a82648c05b00b2043c16e8af690632d543ca8c910a461ea62fd8f590d3620c43d44c9198862d543fc87950d0200740088519072e32447a6410b8216041c6ef4c9180be0f1c1e68c911a3d1fe63fc8f510f3d3246604812700be016c61783c71985302600e801118152d563ca86811886017402d801d0036004464884b50a323d1c5aa8f41024e302408283931e8a35c27a0c05d003a00446638c0b872e3d041c94b5580ba016c1e687c118162d546034c0b80660f34067805f00ba016c09382dd18160194219834b0d561c641d14f4780ba016402d8b3715e2048c5884f45803a00442e7839699871f0416e879699231e54340805d00b601646488b3715e23d1c16e8f4499231e5402e868100b63244603812d17c5324602e812716ab048463147e18c521a1a3caccc30f291efe39e84a28f2b2d5462180b7016a029c02d8f3b0f7e1e4c7b1879517e20a143d482b518d218f463d8de919211efe3df8b55016e029c02d82851ec607b460a812118d11f6e7ad8c448f7f3d545aa80b7014e017402c8b8916823d4c1788b1f0fb617ec1428b5305da1efc3f087949eab2d546218f5500be01645c483c71ac93d5e02f805b078e30ee61d812119113d462fe8f4f8f2e117c3d44b5596aa1e7c27b8f4f0cda1e725aacb5519870bc47a84b5599862d540f6812f02523d5a79dc66f05da3cea7abc0a7016e016c1428be496ab330c5aa8c4300be016c02c8f6d05da3dac57e8aed078a16443ed85fb1ead3db602c8f5316c53dae0538cc3016e01647a88125054e2c3c0f282851625330e02e805b00b2330c57881251621330e02e805b025204bc5f14b55816e029c02e805905aa3d4c5aa8b4303ee0a146614b55816e029c02c81ef03d60a145aa47f98bee1fe47ab845f10631f1c0e68830997f12ec5fa4c97992e07cc65f4f698cda3d727b3c05f00ba01641e283d1167913ce27984f109fa1fc2279c7f509e6203a3fcc5f70bfa1fe23f0c83104ea1f827b2c1e503d22d4a62fcc011662048462f4f4f8f3e3d3c27b8f5d0f393d8e02e805b00b22d047b0cc0d024231927afcf5f101e14243f84f5f89ee13e43fa4f5d80be016c24384e89eaf1f0c0e6881e9e9f1e7c280879a98873d3c6218f55817202d42c1805b017202d402f866d09d2123c2c04f4f98863d5c02d8c451e9e3d547adc121191d3d5e6218f4f1eae3d5402d812f17e53d663e1881f039a1e7a7abcc431e9e04a47aac05f00b601645c48b0309762dfa7a7c05b1886017c2728f4e8f631ec434787a89ea702e405a8f529ea302e405a805b1ea23d547ab81291ea630827abcf55017202d47a98d3e9eab3d4405c80b500b6049c0998c451ea73c7c2c14f51817202d402d80591e3e160c5c48b6302562c0a69dcaed02562c52621cc431a753ce60908c749a771a0405c80a708f63ce2621c0b9016a14642c18c428f7f1efc0e687958f3e06443ca4c4380b6016434083f11a76310c0938b849e9f2064348880e9e9b200434887f48f7f) (q (ReplayFast.packedGroup 6 0x1e6e12a81e083f706e40fd8ed10ddf1d5c37747958342077a3c7cef50c311e1e1488308813b036c04e477388aa061c2c047518cea19cc1db46f781ba0a12354c37106de23a207cc0f91d8d1a9e02c80d71b1917fe01e8d848b37174c2cac1a30389164e24485428a0f032421b877689e716dc015449d86aa107a23ac34d081a0ff2211c30b06650e7e2f486f6803b325c0f6801c857b03a415e811686a3060c1984201841a08da0e7c6490c9e36e412a81dc833f0f2c2098037019210cc1a5819f1e5a1c6c38e86a70e5e0dd42808460833f0f2c2098037019213d427b83751d5a11820c7c0dd1e6904462ed8f2a8173120c24e40b78a7e054205ac4990ca900e63598084803b07a4651400f817200e405383bd08f6067c05a805f00b2003c5ad8b59077e2d7a007c0b5033e00e400e800f00be0164340839f016e2dec2c78350816f02d40cf801d0d020ef4007855f00be016c01c85290a56129c2768671016e0e7c25a81cf09de017402c843d040204441df858f16762de42ed881e8223017402c804f167e2e1c2ed881f106e1e1c0c78110816f02e405b863a873f017c02c835396322c741df8b1a8073003c1de839f0abe00e42d0420180b6016457d81d1877e2bfa0cfc01d03a2067c10082b78b361a1a100c0b906a6067e10083cd033e1e6a0e8c2b704020f3405a83bd0172029c02f81d10f510ade00e8201079a067c1de86810f3602e405387728113087c0444201816a067c02f8200833f02d402d83c30f86007415b819f0aaa0ef434083a98ea21a1a15bc3c7078602d41de805b16aa20720cfc3bd033e0f1c1e180b500b6164a159c4af0725073e02d805902e205ec576410b8d521192084c197039d02d61de8c09095e0072050c0a116b60f3c68f40a187920f045ac401d8142006c00882b301421a141de801d0172029c0858474803b0284007855f1de6017c05a839f021200741d484231ac232242c782b688470ef402f805b09e60f3c1e88d57187212c425c88048213157c1cf8ef3077a016408484f307920f1425b83c1100a12c45b941098abe3bcc02e805b02120f1c6748c41054e130465c81e90f390e7e00d80110567155c2a98104816b017c1cf80b507920f1c69c40b59a5a0f4469540a1801e157c2cf83bd1e6e157c77980a1016a3d7c084c55f1de6016c02c8b1f17062c042c784c1101d02d602d83c70792201a050c3bd1e6e157c779805f003a3d7c7ab8d60803b157c779805f00b6016458d8b7d1e1a2bf425c880e801f0ef4050800f021202d41e383c307920acc00e85a5077a0f1c1e183c9056602e405b80a70b9211da159c5071abe165c6ae401d821202d4007801d077a00e20e8c62308ed00761e483c3078e0ef402e805b009e00740088ce91aba34e46208d0d0d0e0a9c06681ed0b9e3d1465c8395056600c4205862b08462f5410f85ff03a102d6050800f0212017c02d80b50b2a0f440948c388b2b017c1de8d61079a16546ac40b58212003c02d805f187604241e7805f016a08061008c7e8b93360c141420180be016c0908c2e816b029c1de80b908ee02840078109016a165c74640b5877a02e4053805f1aca0f3c1e88d5b1ac6080405a4109801e02841de805f00b204242e48b7d16f60f2c2ca8b6e8b9301641de85c917060efc2ca8b748bff04343db45c980b20ef41e283c116e616562d28507803a0044258855507250e7e02f805916b62d841e28b5e8213042405383bd017211da084c0a1001e141c08441d18482065c10f877701120e7c35a86e903a1141e2cb874c85671fe47b485fe82130ef402f805917122dfc1e283c1170a2ddc0848201803a004420c84b10725042602c805f16fe2e241e08b77078a2e141de80b9014e02d6343841b08ed003e05083bd001e166c01cc0b9014e1d3423b400f8a0e0ef402c801d00220acc0078b85077e1e545bb400f8142141c15983bd0b2a003c1df8059003a004401c879516b100e634386810c42181a007c0a10b2a1a1c283805916be1a041de87510566141c02c80a116be17242578b730696143c02d8aff00ba2cfc053804f002202d42968101054e02645978ae90072065c037800f170214fc585860b0c22039c5c38201168d003e037834b009e10e4208880307fa0424007478b9702104457440b58a0e01640508b5f0b92143c05c80b50b0917263408595077a149c34382a3099e131c2e442b380b2141c02f8b7f003a006c159878b094e131c24c478b8566141c02c805f01422dfc1de805900be2d6c3408595017202d42c284cf0d0e0a8c2e4c6550b92181a159c50700b2017c5ad868101422dfc2b782b300b2141c02f805b15fa2d6c0508b7f16361a042b783bd0a4e043c3c787cb0f3e1f9c0c581010f151e7e02c805f05d62d6a3c7c0590a0e017c02d8afd16b602845bf8b1b0d0215bc08783bd0a4e1a343e7810105d61e3c0c587e88a0f028428383c3079a017c02d879b0b3230f40908c8a8f37017c02d8c390242321a283c50701411e562578c0a8ee711dc3a8c6270c0d141e1de801d0036004428384af072e3cfc1c946cb8c4e35c2283c05f00b6141c1e3879b185d141e28385939866048464045078b3230dc0908c8481430284083835186a2208a1a9c0a71c590ade15382b706a50ea602f805d19ce3d9c6724353996e0f4465a43518d2a208215bc1e90f3d) (ReplayFast.packedGroup 6 0x5bc18c4425884e1a1421241118bb61bac088427b84fa09ec0604fa98096368408246db8a36167a1c9c04b0725127e241849f0db6056a215c07700fa10aa7d3c113059d3e0e79c8f82866b0cd4682833b18f53e36328864905993706244848d1b8128ce7c68a329f3733140f48b569b4b19d46d24ec9851e3b92736c56f1d910f4e03183d299f315bc2cf4ae98ce22ba2677c07900f60c2a5e4ccef19f2086c5e44ceb9b82059a64fc07d1f352ef66588d05043e2f4a5dcc18706112ebe5d78ceb177a08746524baf975e086410f8bb8975f2ebc10d8c9e92630c4c1888930829305247364e2f891e38ba7d2c25304b218627d1c25304293e86020806a9f3f05f408c4ddd81763772742cf851d09032601b80c88d2f1a5c174891c9f3b05fc6e04f9b86ae00aa78bcf170e693e661b184089f2f0b3c165818302313e567c58dd59f0637527c9cb6119f207b46674f1181523c427c8c26103b93e3e22883b49f1b27e418789c49f170a3c71742d185a20b220a2c1450a853dce07d8d749b5b19cc79c8654931b36b44c64969862225a270bc3551ef9231e4638e17116520c67b98b29106232527c4c2cf1f0f03d432a4f85815602a41974f838cea2ba27c0c0fb00553dfe17982a89efb0a4c14a802a9e730a6479c4dd1808e37427bdc4d71ef3132c32a4f739ef23dca79cc29b0055231e1898317118d2a1e282850b1479275e5b18f39184126364eb83171319295668b859118d5290652a8a41150d3de60f981e5166d124e33a8493053619527bbc653059525be188831312dd3dd668c8cf9067231ca19ac335066e31a2284c5010a113dce65e883116953dc60258393051e1df24e5c9cb05b20b8c46149cb931a0b74472498193960c5c4c04dad86260c444bd47fd9b5a1ff2076c0ed01de19527b7c6250d0d3db614d82ca9d37156c74d4f6b93860c3c4fb4f698d02348a046c0c1011a0552736c4970a850c7618e8e6c9ecf18947b1c5570d0d3d7e046827d047128362818a4e93ff27fc2818f5e93ff29f427c8a4293fb27f428189fe93fb283427c89fc93ff13d44ff4f5f89ea292a4a5cb050a6525264a5868f12913d7676d8efa9eb72a4c27a8aa09eb33d64349868f12853d664b1869d128d2926508850309ea29243478a4a98671a544e14c2f98662bec1e38c2e9ceb13a473a84e29eaf195c32d8aa29eab195c32e89c29b5b1a546d64f53883616927a8c0ab01520cc27a7c5570b3d3d1e1aa83b68ffb003c3fe44858ace12127a0c10f183d382612b83309b471dd433d4485890a368a530ca5f0d262812232ce0908c92976530868f14b93cde79b8ab69e7f155c2d24f3d837224ba79bc68f15653cd617883409e631c9c3964f2b8a42206a788c0ad0b09286e50d8f0d8d261a7455a4a1b943a1a3c50d4ef586da3142234c46f08d203026d9c1a31b653bce338865509e716d42794ee3994200aa763c02903893b0e24885b50ddd3aee2488ee49d6338242304eaf8e1e1ac2756c2f31b293a664da8a9b8d1e26ca54cca9b0d1e2a62746c37106de28da378c36f14710b5e3af86f105ad399e05187130ad117760e685dc9cab0d841dd40b986e202e4716cb470b8d2aa63478aa8942b285451dc69d1531142628484f71475386e28184f5148d37a60568582948314245204dd5892235d26d6c00f0ff5369624886549b1b12142b08da49acb0c2c76183089ac7005c01483929abf16ac7714a558a02140c52a442980ee01f405280b30851356e32b865d0cb226fa6a7cd5b1a9e164463e4d5b8b16162463c4d3998f635342c78d5099cf0a7414f802a998716c42d58f229973121c28984b28a6312142984b77890e2dda65bc043012d32d62b089aa96ef144c5bb4ca18ce616dc32a4c978ca20c1a377c6710ca907e637781f8811f156c0474abb8d2e2aea648c3711d75322e08b84ec8f7f1efc3ae4c878cde0bbc1654c8586e217023f6c00f0fd9320633982ce826b043c39f86cd026931fe33883ad09c5311e022809e98870d8c733427f81c209fa55ccacf0d222ae2620c29706360c2261ec045013130ee06d8098986f19ac2fa4c0b8ce217d2298c5670a61302605e83309023210c410856510212f56477869f11a92e1e5c2868f0d1a2a4a5c2ca950d2a2a5a5c0cb810d1e1a445424b81952a1a6c5444b7f96fe2e04347868d15812e065bf8ac30d2a2b125bfc6910d361a5c56b46998d2e1a643468a2296f312440154b778cda138a5aac4a1168f1cf43ae4b1b859a2c2e0be80f102a12c166d684a089fb13f43ecceaf09061f62574c4930ca928465748a130d1e2842574c6930d3a2a52435cae90d3a1a7c4354ae995d21a443478a2095d328c434d8a2291d317d42fd83b2909711b4290859c907b20f43478695109520f6421868d107921ae5618693144105562ab8154827f05d409f4837888e3c423b4c0cf0ed11a9e03b86a6840318941004089806a0222418c1ef194103260648e549047120458241ff849207fa3b0c0d30ec11f362a987cc88eb10c423a481f830202da40ec0f11e6120660c38de8902b03c4435480f85220c1a403c6211d6103e60c080f8839f17940e748058a263da2401c1811d31059602181648ff3097c06047f588a213341eb47eb86060d0a3f3c68f0d3a1faa3e5c1a103b51ede14b82ca8f531474341479f8c961a0a3cec5110965)))) (q (q (ReplayFast.packedGroup 6 0x61c6fb8167065e052c3b9881908aa16141818147052e01e42d9861d1c2e11a4216804b193e075c0d982a70cea0a5c16784db0bc1385e7cc8ec9081137de2a885570ee5204e0c38e6b00f2059c3dd85511bed098e2f5826287573dd44098113075530c602f8e168a83053c0a981810a812dc65b9840f16e123f65cc8c308d531aa478c88fc981f01fc8098bf7043e303a826c2e305ba25f2825c3610765412600b8025020936ae0758daa9e333c64354836b11e1411e07f80fb09e539760258e5c8d531aa478c5045861e0c5c5034eef88763bba787c0bd1e1d410e021816696f303bc5bc4ee3851e3b247714eed9d56070481d415181d6054261dc043187502660218098930725bc4c14cf7969633dc1e68cf298c33bb48218b1303d23182821c1f303ca2c42776cc5b161e07b462c40c5806e03140ac8eed02814106012801503893da6312820d047535767b48d5c9f0b01247de4f799f7a36547c24bf38c5608f2581c9d716062fcc0938b20960704b40918b02990f02ec0ee4b7d94660f345be41cf8cde36dc64382cd067e073c7bc80f0a07f18ac23b502d80ba40b281ec4cd08a240e24e7cfd5139d40ee31485d4a073061c2c150378c4a083430e503581b6025a819c6510c920b2a7dcc0eb1f712f765ee8159172939ee0698e7aa06318ec227861c880b1014817c6230e1540b60d08b82a057088c140456d8b1e15b2814c35507653c1e2f48f068a7314e40a8502388ee408c6c14f4b84a63d2a2f3c3c70bcd36e66dc81dca04f00fc0354e2788660efc71350258b5a1752520c3551481172623b902301c21722811c4770aaa11ea810c68f0ad517ce2f885f30ca934ee0b88d3aa03f0f7c20f501d877e397a80dc5ef03b9406626083a68f1f14ec3c750178306047a773c431069a0ffa6bec0f31f0d34ee21a8d7c98e705bc12186bc97e301cc12486c097071df47734a87830a04623a9c3ef1f41179e06780648433079410c87528bc3179c2f04a4187b20e7a519ca3316ea0f1c6ae4a33877e0f0c5c149f39482143454349f18552274602481049313226c54689f1093e2aba4c3c98913e60c3c4df4977937628a418789f092eb25d44c3831713a125d6189831112e924fe4c48313062225da49dc4d309921952498c931126624ec18b8946926324c449c830f127d273e4e78b1f18e6049c5f849cf9a7604a40998be6931b26345194985930a0c5c4e750158152361a809d013043a08645c95013971a086c5fc50119e723ae27bac67509cd05162a8814497d70cd47ba47c38f8604b40938beaa01f10cc2c883c508cd141e2098506a01b0c2c0bf830691bb0c44189897290a723740c8818d10a5237646e818b10b1402e07b814ea0130774169488981be01b243fd0091112140c43f500989f213d443e4969862625a2509c9a513c60c3c50949e793ce26ac1878a18a00f401c503869f14ad401e34986911401401606e806c8a6f105c29b8fcea007005c01483968857121c377438b8c4e15641c5842a8f3b0e1c3ce4fdd8c4a1e8a570c62b1ae12b7e6358121182d2b7656f8fdd15ba08645704fdd843608745934ebd890e143c2744b458e423f72592c07b00f23af256fcadf164a087c5a25001891e152272cc07b00fa39627ffc20d040208ec06c80989ffb36540248dca83a7378c1a34197832e07a40e94ffb841a3b5a7fcc67305a53fde31285b30c31372e10682130389177633385dc858717d47f982c30ca906ae1308dcb03b606ac1544ff5899a363a7f9c2611cf13fc6076802a9ca3005c7284fef8086027a7f6c2930551342e1e68d0a9f073e0c0154bb983022ee27f5c48f1f312c760e6828b0571033606680d101aa2c727f4c58f03253f9e2a686869fcb152c2ab81509fc71a1411c4227844e0a027f0c5530a1e3dde02584b28f3b121c3ce49d38c963dda4c4ca2d13a60c5c4c44fdf84c2076a7eec16f01a61b1a7edc44507713f6615383469fab3f547ec812502462d827eccfd515ee04c45804fd79fae04bc0908c149faf3f6457a4c019fae04bc6004fd9824a2d4a7ebcb31024a2bba7eac12f025a048460f4fd38d1a1a544514fd187d2169278acf1504293f3e22686a29f9b14b40a84fcb9e2a11f25efc333015611da24ec16f17bd0f561ea849c9c5302a405e847681eb03d408f4d4f804e0054311862107290bf614582fc9a7338a44074887830a047238bc7170d75220644388830ac6220212dcd4f1a7106a60d4825b03b53e7e0748e01022d03c60788f9e86bb112c1ae83ba9f9301247204fc79f8e288c0c688789f8f06440c5889684b309647118d7a9cc30f14730477987d61de27d8c6211f613f16074811a84c7098c0f04fc3830604727e0c81509d93efe22684089f7b0bac7414fbb8c4635c271ac0d51c693ee60b081509f6f36e40ef479180f601dc11a87909f6b10cc25d8f2c9c77037c02c81871c753ece21c834f07453ec62d686188b2715342c94c01824230027d7c2b51a310dce41083730d2220827d6cc170982344a7d5cd1d0bb6344a088c43f032e0442795cb370bb62d6a780c74b0bbd1ab635680649053129c32a482190421a3c4144c979d52083464b4ea98c4a3aa2425c55510953a6e04a8e9a9d8315547954eb78c4e3ada353c1870d4d022606380889cdb152c73641498aa20522375c54d1d81109e0148f008633) (q (ReplayFast.packedGroup 6 0x443c083411e8a1cd45f3830d18321c0c3a0819d01960d2c01982bb09860a3421e81710d5a072c6ef4107900a1fec41081070d3620423fdc7fb0a3e154c40086830c963f44765480185e21f1a3fdc00f0ff61a3c4004e4d98c23f5c097812518022f960f28af096272c4c5f2812918d130160f48c049c7b2b745d781290e4938ae0738e2a9c7710cc1d14e358a5a1022715c52d02812fce6088c2c908702545f947e38f862d621b9c52106e51f1e3f186930fc61a74421401b8d1e1f1a008c01b00223d8c0824b2783d62c9a70dc66b0d05385e3e18afb95f61fa60918b188fc71f8c3f44e1583e62d02703cc1118551f8e34787e29bef084c18543058caa0c1478a4de5817e0cca55dc68d15752e8e0378075174514ee29d844d1f3137760578b25065d37560b68e9e9b4b10fc1d34d4b8cea13a43508653187d196e137827512c1195e32d865698970c5c4ea4c3f9b4a3e0a608cc11098212e46a44c119a9612ec6a84be3959e1a3c5654bdb97b60cdc19c8c1097b7305c19d8c1297371a345ccc69514e9125e24b8495005523f61b18ec8915b2e6447e8b9b082630fa139c92b115a09cc472403980721c6a5ebc4370c7a119a3fbc0e91c02046224ece81017e35820bcd037089e3aa20b9c17902d605cc5f141798fee2f6a0bac17502e605b40bc8c4a82eb12740b5817517d1127624e8bd69b9f2c747508e9682ef01c40bb430182fe0c048054db981c239c4224902290d302a405e847a90c7218c43488729497158c2b08a4a98b331646c44db580b200f47f84db3914a1a3c4504ac5952e14045624daf83060d046ee407380e608fc3604d6181c211ea6acc4391c563eca3dfc3710f7e32126abc4b70972309a661d04b0be9328610585bb0365327e0c68501093d319e4b489da98b7113c2044c599f1e1a82607c6390e15300e0588f39181d21e602685d31c29218e431886990d2300c43c4c0f8cea37948084c03862e21925fbc4871d9528767868a1c9753178c73e486986220c3c43449778ca21a2a126cd1719e218f468e4249849a092465d497592ea25da5c9c0f3202d2e462a08546971f03dc0a946578cba195c4d54b7d887a40625bdc0d3201d1e5e21b8e34887310e43cb4b6f881a3b9a3fec0e10ff92c76219901c8a9f18ac2a74b05845236ca579c4871fc12b7e0be8dce884f008c2134ab5851e3752474c29b1f11198633588e88633034418c44858cc21212545c5af19850a6614c8ca0948b2914527856514991fe630b861d08a61fe2541c0491b6910ee21d840d0b1e11d4798876494fb15542d24a3381d63e7229cc18101d6058c29c482d905a28cc1e483c507822dca416c82d14fa0f3c1e58b7a94fb355c1e88b6e905b20b46ac47938f2634aa53cc26103c10af628982bd1b7529ae1878a3e94cb199c58e4a638a3e3b1252cc68118e1295640184e8947f0a2c15d4a0d81d204624abc5571c7a0d024a6c1710de917762d485dc929713ec7a0482d96fa358240ccab5027a228a409cadf16ad203663b8c2302422d923fec44908f51ef633884e88f730b4408b41458af605123d6c50514f91dfe30e86170e8b097c31d45098a12386c51e84f914f11bd603986f48e4b303c8098b908e2f295468c46f389d203a473a46f1842606ca345c2cd059e09846dc45e198c6301c0908b3689c70bb4741448d8b9e180a234c2f106d910b60878c1686db0aa4326868286d712a4343435b8c42122c2468d750956409217ac5a919090af624384b300960e54013835b06aa138c2748185022e0af4721421d851e3e5210cc6212049051e01b83750e2e021a053c0a7102609940c38df702ce051c09d830d08aa18b42af821906663a8c0a583010b0a1dcc72d86870ce2188c7268655085611fc2638feb0b4a03842388347206e188410e82f50d1e296c5468a6d06d62aba17ac68f054e0bd429987450e4a1ce41b68a4314ca242c77a895286db12841b886f085eb255c5418a0d175d087610e82f514d629645458aad06d70dac4a542f585ea3a3451f836d14c50bd634682f505e22a4a17ac2f5129a28dc1538503175d0bd6250873b0e6a1d3c3bf8c850c7e1a2a10ecab514be29d45668a950a660db45824219814e204c6fb8167028e0c6c07c8e5b0ce63934147865484071a34496419b8d1e24ba0ccc67916fd065e1f88472814f051c41e80a71bee11542af8687020e396c2fd86230c4a39c423b8dae828f09940c38df702ce115440c832f052e052c18185850ee619d40a3805b00ba017c75e82cf1cb60a9c17688190cea016c1328187065e0a5c02e82cf05aa029c71b85e10ffa08d426385f9032e1a3440687bd0a0a2eba0cbc05d00b6016441687b90f5a06e46008c60828f396c409881908aa061c1328df702ce0cbc0a585850cea0a5c72686551bee09940c3816700f22064197814b028e0c0c22a85850ee6204c21682971d76188c061867505ea055c26384db090e169471d80e108e23dc43108469005600b402485eb0bae0aac10c81970332066c09081251691066e63086a918cd06660cc82030336086c7eb8c5a84072c8c0908c58833308740cc80851c0e080a0cbcc0f010a1ad435886e90de6065c0cd8ef10405065e5fb8af3032e300a10ccba915d62e3c5c68b9304322e425d4cc610d522ea2575c121024a2baa234c1d71e660a9c167442d84ca) (ReplayFast.packedGroup 6 0x30e61e683c318712b6e56c812315b53a56223859e8a8b0bac59285448f4b038474a432d865a412a3c9c68f14ed1e263c987890f4a2d7a698c4c11a61294e7f88a529b9337247f68e029a5b2c9414888290b6b16d42db8dde9223043c4884d259a5a3492800c9d11fff0a4474947898f120efc5ac4ff18d22297a6fac0bf1be937960c38de52071361615480491b0917c62f882ce9a5b2d841e18d2c9d6f174c75b4feb9e8607047be4e93868e0d0476a82571d253fa62f28f909fc316a43df4fc19dca13cc6734097812e11bc2d245c18eae1cdc2e0864309413e560e087d71e860aa41be838917e937ae185900d02a1060629f81811bd51e0e31387829f13154c3ce4a07870e35a2502ca050d1e281a7c0cbf5055125060c689409de716ac2154ee3831621da75bcf1505513a362958e74948f14ac5234e4b98e6392a73dc1ed19e12fde33884870a1e2fda44aceb707163bca43bc877032222526b4c0fd020635a261ec54b187939862d58ee297af192474640d581aa2f5a2b6c4350ad90d8e22683629923034c7304abb81a63e0255ccabb15712e8e0388ba297270b145c942ef863a32420e7c2ef039d0af633682bc93e30a3c4f84ab58c9e2ad2639c0d118e51e3e0b88e7a8adb05c42b6436386c61e3a7c1c6251ffd39862198e609f0305c47f4435b9cb20d6a6b4c7d71ad1306660c89f69efb012c7344cc38c96330a0a4c14914153dd63be8f7380960e6216dc69505b50e4e32a877d09560e4a7a6c37b0f9926661b7899895e7121c57980fd1aa93d16592829101fa2f1a6eec0b11bb93d0623d84249e33009c1d78f18947f0c5c51f437b86f6377a79dcc8b09653ce61d6867113bd322e2458dde97cf14545f34c7f82963592638c2e118e10a1e116828687cf20ac1f38f4e98e30ba4460494b85c2252a16fcfc306810b6e16d88e305be262a5f3c48f0ade31fa53dc4fb0a0a29ea5d3cfc12001261e60b812916ad1e1663a8c71174e31b4637878517cd24fe49f898694d714145464a678ce20eb428889df890e1bca0a4ca6714d6277a0a2c145091e05246454f19892239d2523c653052a39d24fbc2a901fe2fd24e8c2a9208227422e2c6430b8908e62b78a46846f08e411b4819903227da78ac3810526377a5fbcbf7075e1bca786c69314493bf60748a869deb03b4082438f87020e3a542c679170d142e282850b1509080e34a82029de716bc2d88dde9de3135475c4479815602fc23c438f8b560e3c1934c3d8ae6168211ccc3d04713bb643d85af04393b9e2b08abe9dc716bc62c4ec98a961a1a470c69f11c13b1617482e711bd3af601480190389051624781449d670a3c1758fbd1f920b2a755cfbd1f0a0712751c4890a9a2e465c880eb0a8d29b650682ce92b7226c4ad808314d93a8605480ad0b0137a60548de89d3f122432a43279022339a192c325064e0302213c019084d3a5e07887869bbf040c6ef4801852e20041844e8d8c9e17c42764bf795e60e545fb47ad89f61eb2738c445209539ae41085a49c8f03ac0a94b1b852e0c6c58d8c40801f27c48248113001d377e07e802a9b9f152c2d2859f0ae620826d6c6951c15368e07482ce9afb23a47cb4d77864603026a9c08317291bbe5bc86ee9a6712446aa4c6781d60412523c553148d29762878bf6948f143c2cf49c7948a158c2b38a46932f3bf452e49578f76255c7a7497d8c6e18e4060496992d225f44b49045138d04466a98d4719b632c40888d4892d3319c1878969132d34866158b6b024231ea56ec3610ed51c96392812915b92f1e2438d54978b04840f48c5c91df23cc34d88ee95cf22b41b98127178e1e2e3c5840f081a2f023c5cd2108262f121b9c3730f1610342098ae6978f2f1c69984111a4535d675f85a4846b0a1411a4d6d9fae31a26a5c18309d9330e327865319851fc60bf87f11056108479042d783723ca413782d6801f003c6a54497801e125a61fc00f187d2a0e0078a829807003c60147f9801e1fe21adc00f06b5255e00789569ad3003c7764b79801e2de2279c00f09e535560078ef29a83003c82343ab801e0eaa69cc00f1dc51c0600787009707003c5c14ce7801e36b264ec00f1d5532460078d3884f7003c13d4ab5801e2ad260cc00f1ee50876007821c863b003c18e4bf5801e3df25b8c00f1e710236007808c968f003c67347d5801e1f52213c00f084d2b960078e6a90f7003c6ba483d801e35da060c00f018120860078d688057003c0154811801e3552402c13b0a65200607882cc8ff70dc443d42bf857e3f0a3f8ce2910551fb66488da28f9f2d1c3c042fd827a36c475982fc8f9304f4041815c8f8f027c3e4804504311f0632a87b1801e391a3c2c4c11b9d1ab600780ff1f010dd66be811886e72dc457243158786338215dc12717e90ae61a5837482230d2c08842b58c4e35b2146c6231ad908866968ccf0bb635020cec1f503de32720afcb1516c6163c5af41078c4a186202fc28b03960c5415c405d8a0a1efa02dcb01056a2daa02cc5211b6d006e3ae80830dba057a007c00f107a3cec00d87ce801f003c16e87b0809f020c11040119db23c82007c83d001e20040088b09173a3d32008c01110020dcc02d8059139d004608387ed001e1fc4240878510021f1c02f805d00b6016402784f51e761f040878669183e301c60d8af70a46))) (q (ReplayFast.packedGroup 6 0x141c47a82bb08ba2c1c0af8ae3162a0564441445d8bc207a45e28bfa857711cc15d8b2f05ba265422e89908a0f11cc3e18adb1332018c2f0880d16b22b8c5af80550396141a4ccc06316b22b8c4cc8b5e95b7018c59782dd15b62bec4ccc41313311f0e23986a908b21f0c5b9457b871a070c59d8e15050e19b46dd857b0522012477a81050b9a03ac75a90408af70a1c3368dbb1e3e3a4c11781bf0d0e15742478b4d09da15ec5d3ced51e692d3624788151cee13446c28549167f101c5fa4b3b83860e341438b3b03860a1c6dd8f7d0c063d0c51b41d18f1230e40e84b3b855219443298dbb209219b41b98e151b7639a402180130552194c6ca866d1d262bac13d8f6f0c4a157411d857b0c2a2e9a461c52b1cd200647c783b51186139a1c6c60516760a1c30385ab071a012415281bd03823c9c377438d8c0e2d341c64b2f965e079c59f4b4d8c0a0a1c0818f45169a2e7e1528b519de6181a5a6c1c30c0e0aa41498287169a0ebc6ef87d717412d3607e82870ce2121c73a84af04312cee0e18346965707043034aeb9bea3cd2007c28f0a56003a42ac04b1861116e42a8ce286ff0dfc22d83cf07a2342222dcb5107962d321bfcd0b16a5070e1bf81c30d96116a47dc5a50b3e03842a2c44708ed0dfe1bf845b0386151417882870202358c6d080ff0546327447d437f88b60a86153821883871514178828706fe0a840e1437f88b61514178828705462bac8248b2b056a14ac1bf4b2b88b60a1c17882a3071a2bae779860495cf317c0f48f6094db178c49d4a4f8b5a18843fc4a4b8b661bba488c1bd0b561bba0e1c45b038606f42e688fb8dde1812464c6a30efd10ae2d9842a871b3ea410c437f8f060dfc1c68bf5005603a47308ae90c09230e05e8d9a8fe3009c1cb445b85e2181a22cc45b08b2117c47f445b9236116c47d47db89661a142ea453d9f7a3654199428790760a1a1d4c1870fe10a1e18a8fbb062a1f6c4618557050e0ea424cc5d10d0d0ea607f8fbd11910a1e18a87db05e2230c1a387bb075203ec07f84991f7a0a3c1434499862a03fc07d87db0752230c17883470f7623241528287850e1ec428e867d068e155c0b386870caa08bc5278ebd0b4214f424c48c985e20d041a38d951ec63b647088f2091870c541d481010a451f6e18a83a90202149a1d4c3a905e23b6c59547a5883635c2305cb9f15d62eaa294cf6316fd0ea618a83a91e7e2dfa256c9c70fb62e221d4c607062a0ea42ab89571e9e0bac22382b50fc238a423b80db02ce3d3c2ab858502961e921d4c31508e6156c1d4438185d63f24536435b9222230a18ac35b07020bc418a81bd0c0d0c5618a835b095a12c417886070b9e1a1a256c35b05e20864303438186b60c54256854505e20e0430344ad86b60bc43038219054e0d6e41d835b062a12b43038e591d6e0862256c31505520a4c328864d0ca636547de8469133612bc25682191ede1a1c30187e91bbe14a46c785e90c3e3f2c79a45298ca2194c1b3860b186d0d6e18a835b1f8a232430386211d9a14a44e74a438352098c7d848c986b63f144e7831506b6290c52586030c422322525c66b1c3634b47494a43862a18940e086070c061a1c2568e1a88bb11744c9435b862a290c14786070c0a0d6c6af4a43851e36dc33784ad094e19546c88f6f0b5a3aaa51bcd951d25266e6e48ff3067d23e674b8b368fd32c945d043539b8a3c6c19f41d186a607443f442bb83ea07bc15d41d18246074457e45a7964a169a1c0c3811bbd23de34a8c70919312b434348b798ce0c2a3fec7fd199e04a460347fd8266049c606470188e621a43fe8701205d215642a8b3f079e338242ac3d107962cea18ac83b062a181c4cd82191f5219861468b7e86e730dc1618e03067d0c564cd82f11efa08643018e69008600642348523051a0aa432886530cfa13bc6498d9520923ef479a8e15194a0c3412b86610bd236e431b8333187a102418a8ae7146d0c563c483151486292c1b981e7119222dc47c885505fa23da7f8c2030337066c4954e9799920f1c6664b4383ce2d0a66fd0310c31266e153899a857f0afc74b499b99be266c2e681c319263bd433e89ce9337181c30185b30cd6012477a49999332266a12fc25f04293d9630c861b00fa1ec270ac2f1068d32967018fdf0685326e64d8f65166207b46524c9b9982385464d4faf80963bd2686c04b072d342e6858d0c9f272464348892899c7338c5a04a5b9fb6296c80f4ce98092364432a8a830b5e0712671cce3079a33a2769c5d31d8d33d67c981f783ee07ac0f78b5283ef2d040fb8cc099e733cc67a8faf183d33d615882ad185533ce7698cda948b33d467983c316950c5618a8a449d8f3b1c1cb4bdf804e0064082494b8d2a1a344e1894b15451e962d2859f0f4a38a42238bdf068533962f6904a99bf149c4e78c939f8a0a3c6c24c2f888a3582536c28f0ce60b2c191828f0ce629b2595cfc5139d296e2f6836094af07dc0fa81ef1925293e3d2834694972cb459783bf165529166728b3e9487337c3548a428cc33fcc33049c7938e29145258a568cc337d43304a43824e30ba51cca4314b628e405c8a4e99cb2cec1df8b3c99bf07bc18ac315079a0f1c66f4315862a339247ac8f30d1e23d251bca370d1e28e2588c12305622c4261cc127187230ba3f4c7e9185d) (q (ReplayFast.packedGroup 6 0x262a212cc2b16d6049c68c4133825604cc57c43d3878631ba1d4cd171852048c63c439f8ca2194c78a87da871b204c1c6812d02462be21c6cbe9024e2c5a1b9c8151b8e0c221a9cb6b0786352217ec4071d450bee54a84ff15850a2610a8cde850f114c13dc44b0c3d094e2dc8f651b2618ea11ec8111de907461b88a928173050c05c41c38d2226ca05cc31f0f0d003e41d800e8127189411e402d86c213a2007c2870386003c01680b906820c8c1a38fbd1ec608bc049416989960b3a05cc02d1f7a02e40e081691fba180a0b4c02d051e0a1c00781c31f7a02e40e0815f1d76180a05cc00f005a03ec14381c302023ef405c8eed1e4e385405280b308f63c9c33a828f13e614ac2e685d30c0a3e2c0b4882d0bde1374167416980ee01ec3cc87b50ffe0ba45e440b9805a3e147de8f25005a3e1414782870cea003c0e180fb1f7a33a4720864f059e3dec6db8606805b003c143802d03860d0458485571ec60ea404987e10c0d024e3dd83470682095c4ab828301c203644158dab098e133c29e82a519d100b600781c3050e02e40498101038203ec7a187d7107a365415489f706aa19340168e8c812705a45928607015e024a0b4c00f050e181c05c81c30cda057c0148027003212443018d5509e60ebc14883730cda385479a809304fa2b946a5415f93ee06ec35640b981721fa400781c3183216bc00c8027050e20f40af82911a661954336860482bf070c74940b98172385430340b982be05a40da800f03860a1c12980ff038a3b1c1a981a70c0e19b478f8d9109de3dec49d848f03a23eec51c8691149a28f452880b91469094e152815e82d30404007402d9e6a371c27681870125003e0e1834704a6003c0e1828706820c8c0168675051e3e147de89f11dea361400f82cf1e3616ac5eb81690aea09ea016c50f0aa629740168f530d0d094e00781c3050e2c241298b2b04a6012415287e9001e070c14381fd12222c24302425382be070c12987e11fd612c46b44253801e070c14381fd9612181a0afc1c3146d00b6287855311f5003e0e18287005a19b46dd800f1f0a0a3c8248ef51b0a3e347f482ce81272e9c70a400f83860a1c0168dbb02be3fac007804b1da63df2007c1c3005a057c1438dbb1fd6024c2d3883d001e189c33688390b9a3ffc32a415f8c06024e0e18287005a36ec007838d0c56024c1549049037e0e2a049c00f005a0a1c0e1838d0a9e18ac33685f71e3e13bc6dd8653051219441488b8f13360e7c0df804b012608ec11e81fd04a609f4380842507f2185461b839d09aa133479a830d02be0bf41e982fb13da063443942fb85f610a44478f171b6110a60c6888c87a7242c469891d122e327c42e42fd87a60bf4214845d0fb20634437445d831a21b2214c9d90aba25ca17ec69105f710a417d8883149a0bf44c942fb85f61c2439c84a31b620dbc5534429947a29fc4d0888b027a018c16e8b0687a723bc214845d08be0f4c467445f89fa063442b445d8be22c0a1e9c859122a0bf4482415f89de0f4c4c4845d0cc6057c24f89e313b6117c4f6449f8b1a15ea22fc45f06de206462643d38c8e13bc24f866302be141c2df83d30ac61c8c22f85351559057e0af8a588e471a6c540466398ea067459043d39536198c5c083d3154e14d61b7806316310f4e6d884830e6a1d0c29a83d300c62c3a24fc49f1196233c27e88cc893f1a4424f89048c8f1a3c52945bf8aba158c22f89e887a736c4241813d0e761cd432388910e4616fc1e9449f90b2127c48a45f1920a158c481457b912e2a2424f8aaa8abb27ac6d489e08a0f141c4b6897309fa25c2283ca9b08be219c4d6849f1345117648588d3122e127c42e4429917a214445f88b9193e22c21cfc2870cda19446dd8ef4871b17dc6dd900087171e8c525402d805a3ef45958287005a3e147de800f038619d4147838b02d236141c68ef48717121c07e8d9119d20e2c0e242bb80ee01f405280b31e8105a614789d0805b1814007802d073e01ec03b8b2517423f8c0b4402d801e00b415d8c2f0a0e0e7c1cd84291be6012422e84248a0f004c03b807d164a2e8421287d71b3111761aa8d99076a0704712442983860a1c15486530c9a230a1cfc2bb005a003c0e1828708520124152839f0376292a1cfc2a50ce20e7c4e8442983860aa442a87830c0d0e7e152883d19d21954074838d8a5639821a9ce251ac10aee1a982bb0c090d4e5928ba10fae181a15dc287005a070c1a982a90092412415d4353850e19c452342bb8ce22de429586f282d32c940b48ba0805b003c3028287173e00b20b4c62b085100b644a8606801f070c143802d1f7a3e141478675001e36ec77a8d85059e17941a9400f850e00b433a828f1f0a070c007836102d20aec7c7852b1dea36146c442bb850e070c0168f85001e05a433a828f1dea36142f84169851e390c07e8a8b0c0d003e3028287005a3e140e1800f051e2d42007c105003e003a016c1c3050e0e343368f1f1b7615ec26484cd005a05a4301839b0b9a174432a86870aba15241808f3482d30a1c78f8a6d075e0a4470a8f351d263b540df80af17e900b614381c31e3e133426a8dbb1b2a39a400c839f15d60ed42fb85ef005a38520afcb2f03ea07bc64c402d850e070c6ca8aeb1b7639a40098e9304f605a410b8043005a3df42398f3502fe) (ReplayFast.packedGroup 6 0xa44081853509e6084c378885903aa373a3d6c3ad0a2a1ef23d1c3710b8d1e765a283a28ef31a5456646eb813e19e430042ef863a0bba345c1130d151b6e543859e8cef3a542d24663817e36f232ec1d705a5195e28d8e6a8bab193c4bb45779dae310478e85768b630fac81d457796160b222b9cf6d150e0b222a8c6210d0d142e1f58fd085f71a5417d44a38c423d8a1d0c4ed12d20e8449f445d994e33140f28cf0813f1a3404f845d1ad20f9c04f845d1ad240ec2d58ef91f7a14dc33c8d5b0c523d0c16a867b0eea1cdc6d88e3f1d922dfa22ec09f1df2003c503845d0d1a0f9a22ec369013e3be40078f9505aa3ef42fc8d5b0cf61dd439b8a070d1a128c29b43e78a0a14da1c4c00f1df1027e04f821885df0bbc1a1420f9e9e0fc4415419b801e3bea04fc679041e066c04f8b25071203ec1488573001e1f5452186f0813f215c04f43898b5e16c4356438581761baa05ac5151e7d027e10c845d013e3be4007838903360df45fa80fb193a04041c2850b016a1544277867919f2204a05ac4ef001e19e405a850b0aae0f9c79f85771ba233aa1c2c3851df102d633b80b4870b066c04f800f06fa306416a8d5b0cf61dd439b838901f632741c2836902021884521877907de175464d8e251e9223222eac4a310a10b9e17382e911cd066e0cd845d8cf2083e7de8efa8337027c0cd85730cf2083c22e82188a6f1a5454a445d85220dcc824800f07120e143ea85ad0c42319c22e8ae907d60f6418484e50d0e14dc72d88068ae7365433c82f2841f066c148809f0cf23ab407e8103001e32741c385f90baa1a143ce867710523a7c3d18deb041e15cc18f8e6b033115ce3d787868337027c33c805d056a2dfa04fc7e91df1017634682e1013e066c34a868d0ae629d432b868d0cba269402e85050c7e1fb232ec65d062b1a345c385050629195e3468ab91376256c44d8a8d0cba29ac33d87750db21cdc0ae8db1027639b45574573813e066c77d800f14ce18020cdcefb0d2a1a344e186950d1a29d404f819b04062154007904903be3fbc34a868d170e2dfc569896311461454282881e8367299c5fb419b801e14441cf8882813f06cc04f819b0ae515067cd8ca6862b1a5454a87ed17350b8617482e1118906ce04f8ef903370a8c749409f83660c542a08015013e03a422e87d30335150618a82a90cae117610c886d1f5217e433b431581fa06ce33181b30db63fbc08d810500960c540cdc5410d1e066c565896108ba07440dc8bfe862b17e418a85728db706cc3318efb001e0aa42fc865785aa1a3432b87ad170e1a545cd87ed1c1515ce19582f3050222122a0c8a514ee25942f887fb111d06ce33188711df62dfc007854d091206cc2a086da8367164c007854d0206127c28d857303660754735488584e626344e58cf090e3046c7f78153110a222c44688710d1e066c5598acb1142258422e813d03722f62438c97b10e227bc4f2893d13ba234408781b9111f020c5c6488d93f2229455b85f10ff604f45ec488b8236054c44282031b7e1a3434a8acd10322a8c4e181b9021e2f62442c66310aa3dfa3fdcacf1e7a2592331c6010cee1fec43681030cc51fee30086770ff6220e7bf800f070e086243ec4fb1545196e07d828f03761ab45c188fd1d3509ce32d82728ff718842d687fa8f2301dc64d8790892f125c69c487391aa1a74479438b8c4a0e2a437c5e30d411e465d7879090db16b47d78218846b01ec03b80a5016208d2430ce5910f6086223cc4791d01027604e85a490bb007459e81e5169d1ebe0a886eb81521eba32dc65b145e196c3754859852237aa42bc8551df1142e34a850a8f1b1884300474b8e961772333c667039a3c04794474b8e963ca2375c27112890dee3c6837b0dd521562fc800e90a31a54484473983be1e547f642fd855206ec6ef41b381fa040c39c8fe705fa1ec40d9455d8aba361a41cc0831761207e04181cd176d204e34a860a901b040c5e347ff8d3a2b323fdc0b50ba91f6e41083f683a30744539436786ce00aa3e1c2910f86179a0d9c61103651f6624186468c370a8c1c945b98c32186c2dc84088faf0a443e1ceb502c23da22f3cf8300863da22a2c59f1e2215142d240318062179a05ac77d01690d9e24b83668f4703f4081802b0efa3cea17ec2fd1bbd1c060c887008f0711543bf4739891215340808b908e4719743f647098c463a3a380c18b10c113fe27f88dd1309198e3d88e9e86230c4418989788c8f0dc45aa8c848c4f20546b28183061114e65dc85391ac904a6094812f024a2be2094cb1702522fa20a4c149133d184e183900d0661182e53d8f5a8c130e6c718861683c702fc0f145f1954a043c4e245bf8c16317c10f8d6c8b1b320c64683cd163d15ee43e87fb110904ae098812a8abb11c42d245358206127a095c12b17d1094e2dd825286a7157429a83528a83207c2a0455d9a8a2d9c1e48d468a6b0f3c1e08b688a5716cc6078f030c39143e287831706262722287c96b062225fa129c7b104a601ec7b243d3962a0f4c6364507817e302227fc9ed14460c3c4da44fd815602b431d42538f62184c30480b104a513b64f38983062e25bc4e64367880e0d9a263c68f1e191096509898106220c4c4b64133884a04cc4c3449f90223d3222fc69d0d26297a22ec9c1021e2a82214c98f0d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x4946008be51fad11f6097812518023f5c10f8ad8889321746514441831a062c50040a18142349221fcbc315c60f0c5e0443d80a2015c5ad42e9888210fc69742e7889218ea14dc621033906ce32581b2837f115436141159fa636ca009ccc9087a3342008c0111cb2004400981bf022a1f7a0dfc2e30f4d0456009801100420b543d387ed05d220ba008c47d037e0b5400885ab043a3a0a008c1bf051e11f475d82d505ce012408a8013002211f40df828f08121c2c17380490d160b5482082811c8213cc6408f7b0bf620ec32b829b0a0633d214dc8df0d3a2482008c01108fa06fc14782d51f0a3ef475d811583761bbc01585e50535004623e81bf051e102400783ad05aa3e147de8ebb0cea393c7e48eb3208216544e8864f091e045430b8c0b06423e74008447d85aa11f40df82e7092f01240de8497043911f623e81bf00260b54624868a8caf280c17188f088fb06fc16a800f173a18020dfc47d037e195c2fb8efa8caf004c23e86568e17241c1718a0e8caf131c49282e3145111f60df800f0bf206fc00785fb002611f4174870a88fb004c0df800f0bf62f8a0dfc57708fa0b5474181bf0ba20b54741828f01f621c43378528837f0b54741828f01f621c433781be8aef0ba4101447d8f5a1e4c16a865705ce17443d481bd16fe3b241a08577064211f40ce47ad8f263bea3d4c1c11d051e4e32b82d50cde0a3c42881bd1d051c2e492868d1245195e32b801305aa196c345cec512460b8c513465b851e19bc42c80fd10e23a0a32bc657001e0164300465785aa3ef432b81bb00261fb455c4657801e0a3c00982d513a22ae42d7c51f1b6d125e32785af0cea2dc4345802a83bb044c14d8c0303b90a6e33a829a8717154c32b427b870e1f3211ec66f0f5107663c98a72837f004c5f1419d8b5a337a046c7fb033a2d0a009c08d002620a4427868f1081023613d828f0b7a0b54406808d037e3a0c07f81d903760e2a0eccd4101fe03ec741828f1d7a390464085570ce62a0c7bd84db0b3d06fe046880d04f60a3c41485bd05aa08f474181bf03762de40ec8d850f5a181a0ecce83037606fc0ec423d811a203413d828f0b7a0b544e8828f15e5076624f8606811b2034339827b051e16f416a85b31afa19540ec81d7047a3a0c2ab80fb01fe21b4356865b092e189447e870b0f6e40dc31b8229011a35ac0b3423d90520a3c406867305aa16cc6be81d71df60a3c32a8f8504792036414852b8b7a1802204c0fd10190b0e33982c284f720a45bf401184f618dc6d384090a5600441a34577863615dc3398b1a910b24b434988e291071a3c4874859851e216442881bb1d0520a616a866f10521a0c29085bd0c06221416a866f0d0616f428e8b09051e220a442cf670cde1a0c28e85ea910721b44e8482985aa20a474181bb10d61fb6147866f001e2e742fd885083ab1fb40ea487d91b20dbc46a4859851e21b442c48719f2e371478982cd01760462436c28f1d0603fc07d8e411f2d2166824885190a23e446d18f9690a30b341658c87141920a6435866f0b7a0b541478fbd001e41047e48b9d1f2d206640c8b0f024e2f82164c56312250456191811505911fee0ce8b3283eb07d43fd481f85aa385a13dc5b312fa030413d85f49033048c0968aee8ff7295c5938b2283eb07c40f381f516690b1e26582c68fdb1a6c347891c8db727e434789f48d2f2a3c3478a9085370a6c7d341cf852e0c6c0e78c408367193c3298d7c808b011481a415594ee0dc454b40138b7a06cc0aa801300420714173c2d51d05055617381b30b7a3e147de85951dae0a3c34b82d50fda1b6c4e8834706820c8c6e981548db716f40d982e70d2e3ef47c281c5034e3f2482082d5001e0a3c2a9851b1c861b6c1648321064639aa3f6cfbd1f0a07140d38fc905aa0a3c33c8e2f1afa19cc30042c3990203a47cb41d5847224b20d9c6790b7a0b540cc8e83037e06ec173800f03aa14544ab81b30c01075616a8e8303320b9c00781bb037e19e42de86010ce61fec0ea81b383660b0a0eac557068e0d043f681d50d0d0b0e33982d5058517ae33982c3851e27c46c280ef19020b342f585ef0bca0b0a385c62511fa1c2a409cddd0bca40ca34bc68d0d2d1fee18d88008f6f3fdc30e86371f311e0e3298c3e8c2f0c6c3db43158f06185a0a9c8f702a61f4c08083148fdb3b241178fd88fab0a9c4e747d3851a06623dec81509cd1ebe7af831c89670fa41f884b28ef335bc4e8415382a60662391c46d0aaa146c2d24153851a054a27dc70f1bdd054e2de815284731a4448d415383322e6c77c868d05c2003c02e83150092054c0dd81b39016127a0a9c315001e017428d80490d1a1a5433c8c47208216544518dbf010608e442c881902a62e9430084fb03662a8a11cc2391f8a0a9c4a54537853a14da173c68d05cd12861b884a08de316cc673405d8cf23bec7de88f700b91bae346869510f9199e2d486668a6f16ec37843639cb2293a118c64f06c5034e0698d3a818b05ac06241d58d0a08c4519816680bb066402e83e703aa3ef418ac6790d2a3d5418a43e78c4a3b3202ecfbd00b9075604f8dac80bb066410186eb0cf2017404f868d0ef21c8c0ea87750eae314429b8371173107561f381d48e4724e44a789530a0a1c8a0eac67b0d2a3d5202ec00f02021fa407e851b00ba) (ReplayFast.packedGroup 6 0x1a0417880b10222155c2d2859f08d62ee463f858482230bc4151805b054e1a0433f80b10bfa17ec09c846d0bce0bc40588471022211b461d8fc5054e1a0409b8207142213d42df8f588273195c0c4874d1ee904de17882a3046a0a9c3408471029204461408e8b050a08144074093889212ec5fc8c0515e9016e04980ff1f8a0a9c15186810cfe02c42fe85fb05e20ef416a805b00c2379c01d83f307ca0fbc05584fd03c206a46f4813706560654088825b123224346ab82e4826f0cac0e3893f12ea13b421284ff0b5213c476787bf0e761cfc3a786cd1e5204e409b89310322043c570897e838f096c50a8c11184e30ac5cb8c29033e30920d4c5570ab9016e19585fd0bf6016c0d48129127e25d42768425032a13fc2d4866509ea3b3c0a48c5f1ada1cec0e381e103e61d6c05d80bf1602177c2c184c1171106a62fd85fd00b6155c2cf8215029206a413181df1f6e06b4118861e842b0cac0ca812982523482103c8831225076e6ab8bf283130fdc2ce84511ca9016e19583bd0f360964140880d15c239547ba81db127e25d42768425032a16a427a87bf15ce143c4cf805b168105267268c9a8127209c8248fc5054e0a8c340867f016217f42fd82f105aa05246ff8de700760fcc05580ad09fa024c10a886b0b4a29f46e786850b710526195904903be05247ba874d0aaa081c0c44149904e0524435420790c613b4212819509fe063427a8ae7163d062609487ad10a631ea0a4cbdf029239fc80f85a282930cac82481df07ee11b40c48207127e25d427684250b5213d43c087bf0e6a143c3818148840f0fdc2368c3b1ede081a0edc1290f5a04420c4c46d18760cac82481df0d0a152c2cb8e47031220840ed8281040e24c423e8194840f0a0409487ad177a22ba0edc207047506fe3478fc6832b231c07cc8e70d3a24b2066c8870b3d02c600782f30d02003c17982a10162040441d8fc5054e0a8c33582d50bee3974066819501f2098c2f785e5105a06fc7dd8472837f19ac32a883b0202397441681a9001e3d8c0df8ae1084206a411a868a81f30654080866b0bee397441d80f90a12326c7dd847308b21aa46ae40f98aae1d34335883b020239742ab81db1ce203e20edc32d105906562fb81011076003c0ca81a904c617940ed8509046a089c5ea42358352184c130880e844f25a41958d05196207cc5b541db8cd6195441d8f63037e2b844a48a7d084238f20dfc5570c3e14ec2cf4195820220ec00781950a12326c5ea41958aae1d34080866b1cba065438540f98aae3d8c07f866b001e3d9c75f85b30caa17d430686390b3e184c07c8f20832b003c41d8c9b02022922066c0b10202003c17982a10cd60a8c2fb8e5d10760a044068ae120960334737882c819b02c4150800f054e1f7c6a082f305022b84080866b054617dc72e80ff01f620ec7e2870b019a06a41318ff6819b19ac007880d20961f7c1408c371c6e02a47a887d719423d9c1b389690b021e9a058c83b1f8a0a9c00782f3019a1a0401080b103b6029403b807b046a0a143c8872500ee1e6423e87b4819b003c1798681019905d61408e8101c21bba066c00f05e60a847e282a7054619ac0df80fd020613cc32a8e9f19160c4c1a98441019a1c2423940cd8cd603f408184f31d3e391c007883b0caa322c255836b044e065424585d7105a16341bf8d8f0bde0ecc22d80bf015a02f4217832902ea1c2412080cd01322e8c30b8770844f1274113882d0bde3cca1a9c00f05e60a8415181bf0cd603f408184f30e1219542548e9f0a890c4e41d800f0626271c2be83530883084c6f5435392d20cac0948d50862712a43848544837f003c17982a10bee20ec7e282a7054619ac8248bdf1cba1fc40df85090626163420f87b710a6127464d81a91fbe203a189c509001e0a8417985f70cd60a8c72e82a7209220ec7e2831306a60a044a48d6d140a09bc4394353801e360c2a7853909590c4e2848c5f0e160c4c57381f31c0635b2189cb75163e11042bd41bf801e0bcc15082a3054e3f143f8846f0fe217dc335828d1cba2f7c41d800f037e107c7148d6501d63f942cf8447100623ec23b86551ea217941a9831319361edc35487fa862727f44ff83130c2e13e445d41bf9076003c41686570bde178c1d981bf0b3d11be153800f05e60a842fb883b1f8a0a8c3358829105e35bc2378281129232dc50286c30b7d20be72e883b001e1c2c7148d6501d63f942cf880311f619542f28c9b18c227f40c5887e9053003c15186570b491fc62fb866b1cba2f7c41d800f0fe21424803858d083e1edc195835310c6063427f458d905a16342f783b310a6326c406c0bf1c451fc62fb866b0fda0a3472e8bdf1076003c19587f10a8a167c2b883b306a613b44ba842509f20dbc3db87fb986a04845ba47f197be152c6c585b30ca91fb6007845f14091f7e05880a505091ede6418c8907862c7a392c61709f21c9445447a7938e1e9a3d6c12915ce2daa3d3ccb316da07a466e47938c26095c407470b91d622d447686a9021e13d461a447d98c211f42df42a18542180a377c0bf207d12c600a87f0891b21f446f42a1891a0404150800f05e6012c151867f0d963a22246c2a10096003c179848d0cfe172c77a448d8962123434346c38d2627fa345c32b06a638f449846578a72168a30bcc6100c6)) (q (ReplayFast.packedGroup 6 0x334c0328ccd14822dbc663410b81c2019466680c308c2103c2068bb3198e036465e82450215014e66880071766035c06c8cbd00a62cdc0288c6300ca333421a80c30e5605dc09785e118a62074667405381c2019466680d519a617a427e400780ca3334668843501c2030c056806f000e301c029817b0d7a1b1c395870d08c2102c209840f198e332c275852d0ad212d425c83d7199d001e0038c6282172904669400780de01946668cd1086a042c25a81b10e1e1e3c00382471996103c1ff424780a22cdc1f28d8e836303840328ccd018602b439584610826103c6638ccb07ae363c66783db0659042e668817100de0194666843501c2030c08586bd1cce1cac29684610816103c0d8410b81c201940288b3707ca1fbc3f984d50b4503860328ccd015a0ef40708ccf07a20f2c1e28b37198e332406e80d706aa290465e8bb318c60ecc669863d0b2212d4122824719a20acc0b8876b021613741b3c053180d091e0328ccd01c2333c1e28cc90796331c1de8c63048e0c5e0928c06858f02dc66542b380ca33340708ccf0796331c1e88b3700820f146648355014a2dc45a38c630b2203742d18367068a13fc662410b80ca333421a806f0186042c733840b081e14b40d8c4eb199503860d883bd00ca333405680e1148217a466383170736037406b8ccb0f1632f45d980890d621c3c5b740e183620ef40568cd3056633441638cc707ae1354603805302f603842f04367815202ac0528b4716e20cca070c065199a10dc06180dd01ae32f45d9824500de378407042c7856633440328ccd086e030c1e68b3701ba035c65e8bb318c618f420980890b1e1192159c065199a10dc0d883bd018602b405487f51fea13346638ccb07660f3403a840d004e2cdc06e80d71e5e318c65e8bb3180e0224122805302da37820d8c3bd00ca333447c8cc9077e3e84663410986ae18541ca8cbb0ba63b8464a40e180820224205840f19960d5c15940898112367464a40df9482332205bc15702b2314c07580b6818f2834603406581be2cdc02880db176600bc0378c6301c232f405480a5025e17841898ccf141a03a425a84d509a2132c26b8cc9002633440b8810900ca1aac357871918e6031c72f83a3198a32ec6638349058e06c4135c04b0055042606f8b3718c604bc66785e10152283426a84d701d20c4c1de8767009612bc7b887a50209019602880df01c2030c052806503ea0fc45418109069209ac38f43539c1a17820e7c5e1141a12d426a81cf19910d360978c62865b04bc59b432987be1daa18dc12f199d0c5e59b8ccd11f20f3473e8cc68627366c2f041f984e206e416e81cd03f23ca217dc5fb001d0bce43d809e85cb19bc1768c4910b108de7d2823685b704f46fd42c1801e145405a8f4f088e003c05c847105dd0a86568868f15a90a5e176866f001e09dc2fd85af10b109de00782f11739098e6a18d311845098627e806c8483346c68984b71a3108ee148861284630a443c942278ba60e4200ec01d1935076e0ed8e06843f14fc7df41f1869a10447778eaf010d029e35380a683cb14b42be41cf9cbe0e9c69385db198d06a60d4868703ca073c3c641e59ff619cc2d9829719de0c6c1758eb30caa20f440041a98352152c0f241a983521a147b181e5839e2dfa0d4c31b18823fec1c281508263003c22f8011209a2352084c00f14c103460e0809e81270bb40584069862e299202dc6530c96197201fc2fb158900ee6ec875300b600ec41d83f507ca00fc1538092807f20ec1f283f51bb21d4c0d48069055600ec01f824103ca042437386ed0dd21acc39086ff01a22f4c5e78bd1179a35cc2198f2d096a1fda068c0d1043e39140c58276807f0f941fa83bd1bb21d4c0d4806900b600fc01d8227026208c411d841303e108ee66c8d4d0582049461442319a8e335409282c1184907c601a80890d7607c43998c911a8d04c60988d72844f335c6a482c1024a309a0f8c6b50e2a1c741a58e2706ee175c29541bf8efa2a0a0d4c7531bfe1b2401d8bbb19fa341441d8de701be340c0cf83e519fd04c61608bb480d3016c01f806905e5016e01f805b00d637fc1a2406b80220b6c4e5405b8d9200ec68c8125182e20ec71c80df00d500fe01d805b007e379c06f86c9107601ae3a983e5035100fe6f38123002200fc02d803b0152037406f8131068a0fb403583a917fa2e5c5ed8c13184a20ec10f81f10826148442988a71086235a01fc03f1b0e037c054902700b600ec6ce83e502621d4c0d441318022048c0988d9b185506a668c8bbf1a2e34440cf8d1280b71a04176805a812732bc6568bad1956067c658405b8cfe024c41d803d035204046f38f9f07ca016c27484e5091e3a82049c681012620ec6ec85a50aa619fc1f281bf007a3bd417686a100b506fe6ec85a50aa617fa049c069037d01ae049851900da01ac0548015022d06fe0df821590ee06347718a20840f135408d41f583ea20c2102cb630a5e2c1a0e3c3b50bda1dac26c904a83130eb433886f28293044479884748273104c6c08e26826f02f405480bb07e21722063c0c700e50446218840d0ec9024e08d811d002a405200ec093003a04440f2885d09762bc2088cb2d09762bba00ec01d03e607b465f405b8d0202c417882a300b6044401e8e011aca319c0d4886a82230bc4435805b0546) (q (ReplayFast.packedGroup 6 0xc0028c63016e032435886cf006e2e4c1808f11180e38ac629403781ba32f40188003000a318c328864d015233141a2833910ea0dd42b98c07021e2192018c009198e000c0028c63016e03840328ccd0186055c0188c530082037406b8cbd17663c8401b84130192023c35b86bb0dc61ccc3cb8cd3014e33141a2833904861f740c989fb0eda16442198ccf07c63322018c04102ae00246638003000a318c05b86510c9a03840328ccd018602a406e80d7197a2ecc01b8413019200c435b86b90d761b8c35287330f2e334c0538cc50672090c0c9827908ae0dd41b38776801301d400440b782de05b46628b93180d01d663180050006194432680a9024a0dd46034041800a000c328864d01520dd42f040318006194432686530156085c10d8040800b00c463180051992133426f8317199d00160028cc701ae2ecc01b8065199a104c25a8b1d0e361c9c35980c4806300146638065199a2cdc03a8cc90bc21344667819f00622eca03ac4cd09be1ff2002c065199a001421b843301be334a020c305197500160028009999e0fb41a940058012001427780030c9a194c052804100ea13a41aa8b4716e2373203ac0030c9a194c16280f309be39d2004cc63198a002459b804100ea028e1f68cce80eb002459b80dd197a090c0188bb300de12d400180e100ca333405480a5024a301c26f8d9b19922dc402b83490f3900c606b8b3718c6002603a831a800b0d3459b400398c6001459b8003063500160018ccf001203840328ccd018602a406b8bb318c616440188cc7082600140ab815918a602dc0a88ccb0a5a10c427d8474800b035c5d98065199a00c46638413000a33240018ccf18c6037465e800901c2032435d87330f2e334c09283e51e0e137c6034031800a332400480ad06aa0f6c0e3400581ae2ecc0378c6301ba32f40018ccf0012019466680c3014a00c46638041000a102c2078ccb06ae14ec7e7821f0a5a314c0ac816b0146050407280e70f82301c2708a86814710cc02b85910daa1b4c367873301461b845bd826d032500160328ccd0866318c0018ccf001203840548c910e5e1cb438e87270d66031400283a3096a12ec06340c581ae2ecc63180c30152021c084815702b214b4044c15118a500c663180d7176603840328ccd0186104c01b8c910e5e1cb438e87150d663ed415c8087180e126c0ab85fe800700240188cc901aa2ecc0858111198e0194666841301ba32f4070800319a61e5c39686b30111000e02b8065199a10cc20980c5198a038406180030ee63c442c384b508c235fc58e40c598c6037465e806f18e61ac4044400380ca3334209834b0866015c070852d018a314c29f8ccb1ab212d400140c5806e0194666841318c6037465e80e1018605643b680c5028e090c072849b198a029c01e810482230fb4085400398c60194666843301c2030c0548de91e22161c29684610e5a1b4439386b3021210e40018ccb0a7e02dc77e8c5302e60502085c3530011042606180a9010e10e416340d58012035c1a9407589a204846034031801202b426683e119ca3b72004c0310011014e1f084d309922b72018c065199a33442c78c62801333440298cc900122ecc631803100de015c0328ccd086a0384061817101aa1e3c36086bf0e5601d46f88461166e102c207841301ba332c6638cbd00820fbc08440d580620194666843501c2034c59b80dd197a090c11f8cc519760354397872d0e3a1c9c30a8ccb069e103c7d98eef07fa1304629852d180e0c0c56f40d581c2019466680c308c2103c30a8cca81a705c40328ccd086a038406180ad00ea1cbc3a4846108ce102c20784131996331c351852d204101d603080e100ca333405480a50e3a04bc2f08313199e03a450684b50cea132c71d834915063a0a018c065199a10d407080c30062332c1a7840f08c21cb439383fe8063334c0188cbd01ba318c02b80e100ca3334054807501aa1d84397872b01a61d1c31a856d0bc212d450640d598c605c40328ccd086a038406180ad0c6218cc09c8cc701a61cbc3a484610ad6102c29686a281a70384054871d1b4a2df425a80c680eb2cdc631817100de0194666843501c2030c054878f0d821cac38e812f08c2333c20581cf009612bc1ab8dec806301bc02b8065199a0384122863d01a6318a004c0531992015c66880e100ca333406c8cbd18c6002466580750062334c122863d01a500c666580d7166e01946668cd101aa00c466340d582221cb4023c72716dd00c66658c6302e2036465e80d7166e01946668031197608fc0d887688063011c66580d901ae2cdc0328ccd01aa00c4114859a80632cdc0fa8031192903560328ccd0d561c640d88e1e8013318c0b880d9197a015c0328ccd086a0384061810b08c203542058cd30c2a32ec11f807300121c74123400998c6036465e80d7166e015c061800906961afc0978cc71be2333c02383eb0211091e0708065199a036465e80d519a6035c59b87590363175c27e410b98c6035c02b8065199a10d407080c30e5e1cac38e810b0f1e05dc00485e118a60e8c0bdc4b501e1042e06c81b080a73344029810b199605ec59b80dd036332f4122823f19a6185465d417b98c6018405481b08217019466684350152042c396872702f632f406e8c63166e06c609785e1199e1354506417b848a) (ReplayFast.packedGroup 6 0x1a0c4608fc50bfa06d40e9864b01323f5449089090b5200d441a88ab11fe006e00d85c281330aac13b800f05e20bec4878fc5124e1ce427a810f0cd224b404c84810e761cd43a78741098613142af8565123614844258c0d0bfa23fc2ec8c851241026613b8781121d023e101892a811719bc14782ed1db6138c43680ff011339040b48e4e810f17ac172408585ba299203ac79b14f20cfa039c1ed000101c67c28fbd051e0bac2048811034206ca037c739001b0734006406b8d022d2a032c51b0a3e2dfa02bc31f0685014673d8b5680830c74183403d91c2246201cc083009e057436e86fa800f001c01c82dd125d001e00880068073004417089c4806f00444c782e3118900d60818535005206ec7c040078d1e001a018c0370072065401a803116d604b463d4031807237fc01a803105aa3e7c19a8cf3116500e601c803100ae00c401a803900a20b8c01b82d5007a03ec03589cf1e3e046a01ec1f7007a04b45a0403d83ce0ab40f7896716623c145a482f9161a3a743ea4039807a367c0188f9f007207ac020405798ca07bc58f405199b607bc5b54037806a0b544078d9520560b5401a8031006e341466082ad00a22fac4594051806e00c416a8cf51f3e01066348123182900de16a803500620cd401b8cf503d63e7c01ccc650246303201bc2d5006a1e1c01888e7116633cc0be811d0d1a3c7c472403585aa3d441958d950092361c6e387d480673d2c118403185aa01ac1b6806b05aa386c3ca402f9e562d92009c7390001003616e80008017136c07a400997f62ca40908c5c800f270416e892a800b111419440038bf639fa000cc630002000c6f38b368007018409785e1199e03a41a98cd10006001426a8207023203c416180bd18a639241ae83b9198e332c1ee852f08763332002c00300c204bc667835319a217846648013001200140038d85093612bc66387670066060c6628c5300e205c407480cb00a21e1c15481b5001637cc6d78f051766085c12481591c39002e1a5803300e205c40658051197a090c63986c10e221c741bc83a3074a12d425e84bf0236375c15582f70631001e0c180bb015e004c668817101d2032c028815705520404005800d0996135c0df8006801b046c292866f0595002e0ab8cc518a601c42c385570682059c7028cbd0672392a003c0610ece331c0098cc901d212d426584d7000e2ecc02187c0800b0024030812f199e0d4c009800319a205c42f080e90196014418981190cea12d42658f7b00162ecc03b8043193a01dc66482a91b222c14727822d170632ec65e8cc70ece0014039400b81d204647bd84cb0cea314c66880cb005e0564005807f18a60aa407f8101001a059c011807d0ab6332c0f885cd0732331a006cd9115062e0c1b28cc703e2332a005c0610016361466884af14ba14443b388808017164c6c2400980c204bc66783530026000c66881710bc203a40658051000201e40be881501e21ee425a800b176601bc0048157031a2c2c0a78f090a5a0c9465d8e670ad2092c3898cd30e6237e42278ccd11f2332c2078460801701e42bc81611f720c942018098801303c4265881501d2018401784b50cea01e466482a91b2201247768b831c9e331c3b382170072397a001c28f0005001638e8e5e8007000c5d9864d00c204bc667835319a205c42f080e901960c4c6e388151f8a081c05780bb198a314c25a8cc900260564002814500120ef403188f90ece1054665852f0522003c45e88cd061e236a004cc5319a2001c663804b17ea0d241ab83a319961c6c29787270801001e662802f00de01440008e5f0e361c7435986c1010a090c10b8283197900166648061054a32540028cc70ece0d2c1d1871b0d6639140648cbd026e3332002c6510c9a12bc7d740038ca21934030812f199e0d4c66881710bc203a40658051008600140c1817d18a60a3c7e2820700063bd4257851116ee1d9c4cb40038026332425a8071198a010c03b800102ae000c0d7802b0692001c1d1871d0d82090c1288cbd19a608941a08e72800f0ef447c8767083a38a2001ccc900e232ec124813f17e21b14006800b0e3a1be40ff83a3042e23e46e887668003000c0008bb301ae02a4002c28f062500060028cd118c60194666858f086a0384061806f00121184396872b0e621acc37180071576021c0008035005e1e3c64a8b371bc632f4134808a800f318c00380a902ae0564044400980ca33342098cc7000e019466680ad0816103c3518cca800f14b4003800918a600c45d9815918c500c600280030ca614b40048549014a010c59f40098006001c0ab80f701520a440a7400798c600245d98065199a001466884350006038406180a90b1e001c6628031180e00dc66385e1024a028a01bc4131d620322003c00519a20194666858f00122ecc00180a9000e2aec19c8cbd01ba2cdc2f0812f01e6046466784d501a63322003c00519a205c40328ccd0b1e01bc21a80e101861b8437287470e6615ac2308689081e334c66586150492001c35e8057199100260328ccd000a334421a8003018602a406b80d9166e32f463180510b1e05c40048031198a0ce41218abb0dc21d1c0bb856902f6314a018c0f31e15002606b85e0800b01040188c63000602a406b8bb3000a05646298291201500160048cc700ca333406b8bb30062)))) (q (q (ReplayFast.packedGroup 6 0x12c0748e5d095619544098fc0803f180c14786050ba60bb4154401782160a3c00780170ce632041668ddd0552075c339828f205a015c147838f003d005e1478017059a19bc3024017801e377430280a9051e19bc167877d1f2237144fb80171db612bc77a402180b600840368355001e044c04b8ddd04d5025e0368355001e0a3c3a880970042016c0b7811902e505be1aa80970ea20a3c007816e82270d5404b8751051e003c089816fa05202fc331901b05a5044e04b83550ea20a3c0078113023302fc33183b12011044e5d4849280b701b41aa8751051e044c7c3805b09ba3e2a089c06d0226178c7a3411380da00840898ba906aa012c6c9402180da025c1aa828f001e009401085b7035a0ed405e866305a20bb4302405ba05202f408c4021804a008400b809706aa1d44147800f0f8205bc1da83b3085605ac49d84dd072e016c7d085f7156a027c74282731fae2c4a0b7c021015a02f422583630ff2188c7284097812e16ec0bb8213050d025e592835502de00546a781790c12124c1939029012e394a0bcc5ad01fa12c20bbc355051e0ed41d9829903ae13740858c8082df2c94135406d80da0a3c0b7836080a7014c1d94173876a0a3c6cb84dd0bde3fe20b0c2ed0c0d01b6085806d02c217bc74341619d0e107c1478c8109ba0012036c75102e601b405683b5076605848138f7882c30a3c75c8161059505ce147800f02e605dc30183b7076a02cc05f80bd015e365476d832f1de105de3a8828f1b2e178c2f788e913a632040c184dd023105ce0088751051e003c30286070b56357c2f780dd11d2274c1408ddd19ee0bcc139416f8cde17b4302403585ba00d2098cc4b146103862839038814f05cc19f403386563d440194035806a001e2bb8006806b004401a80a71386038400d85210385029e0b7800f014d00d60088177002205bc098801b0a4200d20bbc69d0d1e263a0b9cd9501be203a0b7c3bd001e05bc008868f01c101360268d6f044d05be1de800f006d05b62b18567134d05a671f8ab702d202dc50e4169922e26bc16e8169143905ae0dd81d704163cca035c06b16a505a648b82ab1c7e2adc17d8013039a2ac2009c2f105f6004a0b0c4dd0be50566115859482a311140298a5a81731eec00780b908e211ac177414f841e003a0a3c38701fa051c2458860828f0e1c3e68b7e81230a44753820d1c421f5c7b48d95067a095c14280910bcd04fe09f868d0d2a21120a0c67301da23f4015413f828204fc3f3884482831a4c09f87e50fce04fe09f8141011f023c00d414582f2189410687ae82832134347883e827f04fc17882fb016e01d44198145001a05020a2c7d10d221f120a0c7b30d221e8209fc84d0d22209200fc01f004e0bf482041398d1e28aa09bc291046904961908d768237186462d861c8223121c7c581030c4a03f4052410b85da066a084c6711e31000e0018e5681ef02ac70740e7902a2954272406f891e359a02bc5d31ded013e70c8056806b1a6c74c401b85e2013c70d8f1f1b6e003c2d3873908d217f40da80f70216006c01a81091da21d7439e811100de039c4d5411192261e04485401b88d2042c0dd80f7036a003c2fe804f1e3e36dc00d8925118a244c48e8ed10eaa1d743a0873d02220dec6c68916803703dc70d8db70e72013c00d800d1369006e34d801a8217042c70a411192262474767890a82173c7c2348db71c3204740e989ce821326ec006892481ef1a3c00dc04f1c3636dc00d800f0e7201642fe800d1371006e085804f0d06192c70d8f1f1b6e16a4084800f0b4e1ce423480591f8a06d40e9800d1faa26cc4ab801b134603dc24086471339006e4338035070624d400d899c821336dc70d804f0d2204244e1410b809e386c78f8db71352042639c800d00b1041e20d847281cf1e044d24029876e0ee401481e281cb1a444df408d811a000465481e916c5013e70d80e70d2e11a40da800f0bfa1a0c6db8e1b0b4e03944ab81070c963b2c0848035106a0da47f78111009e26dc44c891f12b2042c534404f8b8e1d7c37e868f125229c444f895f04e2013a088c059137a29bc44e895d0217043c16e8d5282133c7c6db8fc481cb386c0728abf0d1e2af2072c1071c363c7c6db80e5137e24a47e2810881cb386c6db80e5020e36dc78f8fc50d1e0164084c10f05ba13dc60f41079c363c7c07a40e79c363c7c07380f5953e1a3c54e40e78936386c240800f08d217f40da80e701ea2af456380f701fe29ba07ace1b001e17f423481b501ce1a3c07a40ff86e238b425040f7801e17f4341864d12ae1de207acac9157e1f3c2e38371051a29c2073c6910d362b4a072c68f1379038616e82e31315037e7fe8f0481bb070415440d981aa214a06bc28f084e0bf206ac21504e21c044a0885e81a70e4435480cb903e1f8a064c5ad020e067427e8236812714740648ecb0aa61a0c049861b0b960af2064c64b090e024c34140c78d1e0162062c2ed0cb502de00785fd052d02be24b85ab043901664968059047101066778040815319242ea40a780224132005c1850015025e31b84048087010c04b402d892200b2052c5b304a5028e152839e8133049c588404d809a3b4a02cc885125a0164346892a80b30164047c521001d016602c82f112ad016642d87ab011e09dc17882fb001e249c290805908d2) (q (ReplayFast.packedGroup 6 0xdf471a40c183421a1a053c60508d6180431485ad014e024c2d885a2814f113418a40938382180203dc6290e8a0322021c0071b8604540d0805d0a3602bc13d804303fa00445ca81b9054e2e32033c1fd022900e603380391882052c08a40678fd200e408a829103421a1c0a5830b0c22084c35681af038d00e60d481a10e9a1a1c310800f0fd2013c033880f042614d430881570522010405380c1057e20847f7801100722f7c7b9807b0372370a03dc09302ee22b201cc1a903421d3414880410fd2003c41080670612203c09d82130a6a0304101855f00f60d0c1338039030503060d081b11cc9019e0d481a10e9a1a1c310800f052201043f4882102ae029c7f7833d0b420e2c0d980c101c6019c6338105061603bc30881c6814f0a4400781a113a2029c28d831f1cd501ee0748153104601ea101c1a10b4107fe3818a3f0d1e05a20fecdc30106060a0fdc68f0215016e7a8850708f5012e2218e348033016c6a1401580320054025886083ef0ef423141f1877a0e8a0f7c3bf0fd907b61e187ec83d70f1c3f641e987921fb20f3c3cd0fd9078e1e787ec83bb140c3f641d987821fb20ebc3d10fd9074627c87ec839f14b42c0408b8a86022a0e3c5470115070e2a4808a837f101c04541b38ae2022a0d8c56f011505360a6808a8297052c04541af892a022a0d6c54d011506862a5808a833f123c04540a981520eaa004c819001101fe2d5807e82a30f740a8419d964a0b02034c03500d1017e01a805e828f00d40fd40d386b2034a020c0ab008102762fe81468087010c04e4051806a01420cdc03508b9066601a8540832f07a457b41939a0231542978d06831b31bc3408c88802300445f1406d802201b20c2c0110541060e00881d882ab00440aa417d80221b6a0bdc01103a105e600885f082ef00441ad4175802221020b9c011109d05be008884882d300445504165802229ca0b0c0111141057e008892e82a700444a841418022258209fc01112c904d60088ac0824b004456b411b802229da08cc01113f1044e0088aa4821700444e240fb802227d2074c011126d037600889c081a3004445240938022240203dc01112a90176244808a802301ec00880930c4216b406887d300ba06f477c81a905d60a24190834081271a340494041817e010206bc26f1315027e49a82751265024e619807b0022290c04f82031dfe0a9c00640118022215c6d64027804a005401381dc80f700446d64071854e035a008c07101ba03a4008864f0916122402e86250376046c03d8049102100460a980e900221dd43ab83890126037402e81b50b8e0da43e68698812703a403885bd0cf2040417580930c0103de77286f081d3054c54280110eea1d5c06e80e90f4606d402e40f19ece2dfa074cb9b01bb01c46b7819881b72f9c04540959e92022a038cdbf1df2054c008877503321cdc3ab85bd0d1a1a544238fbd1f0a01640da8ebd1e522b4c14686f114ea01c404a8a9481b314543ed40d78a2a255a06ac78109ea04d2069c4ab1a19018e03187ec818b285c3478a18815f02bc28f801b018a212c43540c5815e147c53185591cc6206c2be40b5803621aa020c211008102c66168c7d02422db2057c72316fd02a63278782807700ec63540a1832a0e32045ca1b001e05a40458a1b003614843488aa88137005c058409786de1fb2045c08b1e6d02561b885c50941024e3128c4f01ad022e346816881133c141a24087828e005a03fcb25052236542da8d410092056445b4077853a37da036c92f03722b3a02dc5db1a5d01162aa87e080233be433c8b7f0d2a0044022805b0cea202c03682eb1f7a3e14007828f016a02bc727848713a101b63468695101619d402d867900ee14142868a95132e3e24036407780221a3434a880b0cea016c33d865915a6003c2fc806d88d611c40928eb280b70bac1a083230642202c02d8821002d016e175834110160d1c13e81250d2a004402285750b46145400b40459eae1bac33d4021827e1b1a00fc3210689005e3f6810b002e0084008801f07a63a0c02480170022008400f80a10f12016c21f807702ca01b403f80450202148c057808880ff3a0c008801f002e00843c480a100b610fc03f804902ca01b414780dd012a03dc043407f8092059406d8233013501b615b82331dd1016e0368097002e007c0088021001e1e240508e8300da0adc0ba8a4500b601fc2ab816700f2166407d8101009210f414781fd01e2149c337808b018a3e5c10b81bb1ade35040a08e3301a6202412282e900c62d6457b8dd516b901b602d81011d06012400b80110042007c0508789051e148c33a806d011211cc15d8e9b1886057a044c675051e0222036c0af057611ca02dc05b002e0044010801f0f12003c03680870f5209fc06c8a44810f003c03680170022008400f80a10f123a04522800f10a6065c06a86030576035c2f5406d812e01b46b786070cde024c04340978022007c00b80210f12028474185d1056d01b6147806c80b7005c0088021003e02843c480ab017e016c07b82b7207e11dc14782b500db274411e860680b702fc05580170022008400f878908f602fc05580170022008400f80a10f120adc81f84770d96022c303401fa04e3a0a00bc28f003e19cc00b85ab0b9e357c1c984ab1ae23eba00bc01f0ce6005c147800f02c2) (ReplayFast.packedGroup 6 0x8c00a8104800b001c1488037013619fc0168017001e00e44378025026e01040218bb9000a167c4354005801e005c14880050cae21aa021c06f1ac90106592803f8a6e1ab201cc2a7006d00160038685052200dc04d867f005a003c00b8039007e155402d88690f0e039c0378004807f11cc7148d791aca01bc27340399ec635c4239403380660a4400b837280670b5401980379076273a019c00705aa0a44154800f002e19f401386271076032c0078017006a00e4459829105aa0aa441d8037025a048c19d833715ea00cc1c64039800e0a4416a82a90cfa009c01a800f002e04dc313883b05b2032c04c8039006e04b457f803f0a3a0adc2e8848c807f04b40078017026e20ec04c82910c4e003c00b8aff15e20ab402d8af88073001c33e81ef03ce00e457e8af106c2014c156850715f100e6003867d05620abc59e8b3906c2141c0294037806a0a440078017026e00e45768099018e00da01cc1e703da049c5f6815117dd009e2578056804b001c1b682a30cfe195200fc553016a001a008c07900f9001e77d8011001e02740118007003e0104300401f80220f9c5bf400796fe009400f80110202003c05783e7022a009c003801100461a3c6e1818302fa03743e481ff0dad009e008800f07ce040400f80230a36154c0668ff10d1e010c0b4810f01b900960088101001e2c9429a8025004e00e4109804e804f004459285350522009a00fc0110046003c28d8553019a05e41f3801e804f082404980b8803f004408080d1001e02bc08d8007013a3fbc09f806d01062e341538b948023007c5bf801100ce009c300828d0236057c0858185039a00fc09f82711486128c3e3807b01a2389441c40119df600fc0338b8516fe003c2fc8071002201b407f828d0235007e0338b85007e3bec0078fbd1f0a06d400f862d008a00442ca81c5034e3bac08d80ff16fe01c430040458c5a3bec1758fbd001e00fc2fc81bd035218842d68fb105120974044401f9df63ef4007803f003e389402285f9037a06a46bd8fa31f61011601f801f1c4a3bec7de81b500ce2e14007801116fe0a3403d807101fe046a00fcefb1f7a06d41478f8505d6019c0af8035170a009c01f813f04e205cc67d801f002241043008fc108fe03fc330811a803f3bec175803f1f7a003c2fc81bd0352097c00f829a807f3fc43308efb001e01147de8f85036a07040dd8011170e019c0b9811b01fe190c24184810f7e044c27780a9036200fa022cb870cc2060c02f81c1002206d45bf8efb001e009c02280ff0d1e01c202fc02703f6009c34780d90cc22dfc5c2811b1df62154008815502de003c10b8f670b8201a4068870500e203fc2508647036e1cd439f86450e861c1c36f87c30c4a0464060805f02b604f4752853302ba0bfc1fd817101021bd2038c4830902036c08940698c7e190432340678d1e009e043828d004d01061c08fbc804f2e1c02080270f0205a2013cefb16fe0244053807701f603bc0c2814100b20594092802701ba01a438284a30db205843e480f2804f3bec013800e808303bc0c28efb16fe02440538059001e049439a8703008201dc07d806901ba009e7de82eb1f0a01c4013810480831cfc36f87350e821d0c0778efb16fe02440538059006a04940b281690c1603cc0208531090a0fe406e84a30b5a18843e3831505d6019c5e540f383421542077cefb001e17e404840a790aa0112048c0110122050402c81b902ca2e1c77d8b7f0c02003c07980fe808305042af8567029e05a40b080410f9203ea048cefb16fe18040b28011170e003c0928f6702c203cc25087350e86029c07b81690e0e1cec3a7817b02ea03bc06e85c7036a024416d80fa81ef159c298853307f216cc09e903701f503ce240848301b605a2077cf85051e03dc0b58a4a81d303a407740f181ea159c77340e981d22d640f58d1e81d307bc0f38b5a81b301145bf40b996fe029e0d08f6e8147189c079811680ef029c020404f8522028a020c0b91df6003c1d68b7f009e00e41488ec30ce22c940118041051a16cc5748fcd00ee17e46da8f7501b102e677d8b7f001e145403d857508d6168a056c1ed1a2502966cd838c810f02b409a402380463bec0078023014a3e243008511010e3ce2052c02316fd028e8068fcd0615008e28980870cda277c0118487020603f41ec8cb91b760a8c32a86850149008e05180230c05028e28980870cda277c243818902120ec46dd82a30ed5008e2fb85fd0cda144c0438487020603f44ef8a8b0caa0a4c05180231e45021e0438513003602e2043c08701d103be6918b5f03da34aa074c6750222121c0818e4f1f7a02e600b85111eb901b6036813e815b1a4409240a78a521884053407d80fa071a053cb7f1ec6188c05380f1052202b40a18efb01720674300882b0b663a440c084551c4a1fac30f40e380920562064c0c90b3d02b62ab868701e202b4071855702ce3afc41540e38aae410a056c30b0c1e01dc67780a701e22ee42ab81672086205c6ba80ad1d222de42678654814f155c0a580a700ee038c67786ac81c7052c03b8557014e194c14f81c700fa410c01540c98cee3a42053c1af037e071a049d00d061603ac7e6407b8c020ad430085ad0c421dfc3438553034238d430084a317bd011630086290182029c30280451ece024c03d8219100e))) (q (ReplayFast.packedGroup 6 0x3e016803f002e20ec5ab800f004a000400a8d11005e0144740880d1a2e40a401d402f801a01640178036802b00b401f801710762d5c002800f004a00340f181ed03ce34646898d1702a23a044348295002a047c0504037802e20ec5ab800f1a2e075c0f58d191a263c1c1eb880d049900b60038021007e005c41d8b57004600b468880371a2e07ac68985f7075e343201bc017007e00b4688800d005f11cc08384190d0d005601f883b004a005c02880150f960002016c021007e005c41d8b57000a003c01281e303da079c68c8d131a2e135474085ef19e201cc0504021807e005c41d8b57001e0064012800d03c200040108d1103ce345c74080510079008600b803f10762d5c0178d130042008c01281e1000a003c2bf8d1703ae346426a8879005900be01281e1000200fc00b883b16ae003c00c800d03d6345c74080511232003c47040219e8e3f6c01b8d108033006401f80250bae0784000801700423eac1cd88070c0500862eb802108a618ea010c01710762d5c2eb8d1303d60b9c68b4019800e2e7400385d7004a005c00c8021003600bc31d850708aa114c120402f800e008400d8019002e0034017803901c23464635812f07ca2d5a01cc0070bae0064010802f06ba006c012801700723b7c1a88c571a2a346c297879f038500e600c8021005e175c00b80391a32305c25c8d1a8073001c01281e100020d7400d800d0a0e0cc41dd817f06be070c0188d3f1a6a31d41f2812f040900c60208030805f001c00d80250bae07840008017001a3eac1a880e10071008600c80250bae0784000800d09de01147e2804707c20fd41f583f1005e01340f29039085e11340108d271a7a34dc0678149081a11d4387872b0d3607da010c055049e176c60d8d2b1a3e34a406784750e520434010404d800e00942eb81e10002098c2ed8c1b02420632023c001002e0f847d54045803200942eb8017008a18ec05e845508a604747d68d1a808b001c28f80250bae013200cc007004a175c00c80450a3e011c026c63b017a141c6fa853d0522012402684230bfa3ff2026c007016603ac63387b11c2a051471240478bae005c31d82e7085e113c2298d171a2a344c1a783eb03e23444023871a808b001c0128017001a006c31d8a9905ce141c22a804c80333f1401285d703c2000400b800d0032013c0298d1d184640f402240538002176c1f08c1b008b0fd401781210089013e00380250bae07840008017001a006c0708a991f560f7c38b401980320f841f289ce809b346c68c85891a2d006601285d703c200040068019153201341f880450b1e34ac2ed8d3c809b0004110858b008b31bc2ed8c76807300041108019097212dc60d4025800e00e412b8e15000e00e401f80bb004a02ac1958d9505223594051814d0ef601240a581050a3e273a01fc00f000a0caa01dc1eb1a2500e605d8038806f079c68b40258176009401b8038804b00fc006803b004900de003800d006e00fc0d5800100860cac00281cd0bf600ec0784043800e09dc17d8041804a0734078403f817602fc00681cf000e02ec00b8d1b04ae02ac70a832b1b2a028c3bd8b02806f00dc01dc00704ee02ec055803906563654002877b0a32028c4e74039802e00ec0524037817602fc00681cf0062005c68d80bb04ae02ac08e8007002e346c70a89d706561dec6ca4017861a0d0400b403182da32d44da402b81ea26c42b289be805302dc00340278bee001a00bc86b001b001c0148027061a00342fe80170f0e203c59280eb0346012424f802b02b23d8c5ef4017800e003400b80290bf61e540138031032a24fc01a8001039a10a434e8dda801b001c0138031002e00a45848005107613b40ca803503a2018c5b0851d084a00344ba8097009a2d62006c007004e005c0188005032a018c01a883b005207042fb828112621e5449f8b4b001a09c406b40278062009a019c033006e2da40f18d48806f07640f68b6a8067351c5b381e91a8900c60478006804f001c00b80291612009c7e1832b1ea200143bd8521139d009e0138017800e3b6c2908016804f001c5848fc5004e148441d838c804f009c099812b007500a600380290a420db2014c0071b2a003c00b883b005219ac2fb86830a3a00c4212819512ea00d4031809716522d640dc83911ade24c2018c0071612005c7e280290cd61a0c28e85f71b2a003c195883b014200d40cc80150bde09547018e81200603a2014c0071076005c0078d95161200c40ca83a1006a018c5ad8029077220340fa4031800e003c41d80171b2a0cac5848fc50e7200b60cc80a0804f00c468c4025804a0b2448640258ac2159c48e4015806a2d5c65381f319e100160038291000a1a0415480490cfa009c0198b25001e005c41d8015005a009432a8d970b6a01fc0748c67056e21a46b2402d800e00542fb80050d020a44154867d001e005c09b8b250202350432a80370d0e038c11d880f017e0994661893b186d005600380050d020a441548b25002a040401680370932180a01bc04902c6155c0d28b790a4500b600380050d020a44154867d0caa17343014015800a005430140258c9e129c77a4015800e0a4434082a9009219f42e885cd0d0e19542528ef4800b0a4400780170c4e001c0078017026e0a445928037013619fc0168039000a180c62c803f01da) (q (ReplayFast.packedGroup 6 0xc0148693002200842ee874b0ec61d5c17a868f0092016c6b7803e8007000c03f8005800a000c00440058016010c005803d000a004c01581df1386006c2d481cd11460004008818b006a2a8c0068501158601c4003800e801b013c632400b800a00f434e8001002216a4009802b03be002c280800d007601c400787d900cd002e00d8013008a07e402681cd009e00447f080671ade01d46324005807a006c009800500161a74008804503f201345708fe100cd002e008800b0d3a0032005c017009e006c2d480130aae3d8c00586470d3a019c022862b03f20132005c01308fe120c0d8800a800f1f6453a4005808600f434f801b0026270c56182d70aae3dbc039400380620006009883b000a007c0148019004a07740008027000609d400e805100ee070401140018002180a001c01f0052004c002801900c600940ee804f1076009c03d8a43168207340228021000e099c03581c11935000641d8013000a006401281dd0052018c0008027005e000c0194019813220ec02780290032004200fc0110132001441d80130052007c01b4033809e2dd2001c003012100be001807c8057000c8244025800601e2003c1dd00c6001c03b90051715001e6878261000d008e3f0806d0b5a0864403841701390036001800d09ea017a00fc05306223daa00ec063000d0046001800c801701a43de808a800700ac027801f0006142c00b4003809e007c001809b005e2c9429b8f3a8013025c03f80408007004c0018587004600240f28010801300ac032801f015e000c2c380570046002c00e825b09660024787805d091637042b185610096064c551891304ea017a00ec00b0006008c04085610021002e01580570006008c0328fc5003a020427b800b191d0076032825b07e602c2005cc450322043c04a4003805600940118081002a020c2a980550072167c00184b307e6022402e800b019202ec04381e1003900960118025004600cc02f805900aa28ea02cc0650046015c1f98fc5025100ce02b802300b200cc0158fc5015e019401183df106e076a019c02300660fa401240338072154c02b859f0006008c7e2803307e604a2019c8890065000e01c802307aa000c2458eca80b3005c02ac55300721692029c08f00a5011e34780468043004c010862f008f1a4c029403f8d22011a010c62f0d2600840128023001a20ec155803f000a0164047803780c607740278b6a80431a4c155862f0cbe01640e6806100ae023c01b828b010a1c143ab80590bae013c036803100aa16a4794876f009211fc31286871f6e008466d800d0a02120c0d0804680c301640e682ab0c5a0a440178373009e01b4018808d00aa012402881470cce3ca41ce87550e86018402f84e509d2157c5dc847f033e2014037406180c2007604d801c8033018c00c408d8136080464b8ea9041a0234328900c8003024c00040918122000201ac03501a9001e01a8006813b186c000406d80da000204dc2a700010266009803e809f013c00040978d261ffa035c27100d5025634d8052806b00d4014403d807a1a74569409380d2026a048c2a31cb901f603c809700f90026004847880d7002404f400780d6001a047c0090261000e0018006811b0024704408980120652043c0091c25020e00484fe81030024276407f8012131a03ec00912e901ee004893e80f3002421240778012096203ac0091f8d01ce0048f5880e33b04003406f80123592036c67f000d01a6336800680cf0024505405f8012031202dc0091411015e004832a80ab002451240538012262a028c0090501013e3408006809b00244a340498012250a023c00914410116004898e808700245184041801228a201ec009145900ee0048a2280731474003403780122752018c5fd000d00be0048013026d00b6004813880530164347801a8023001c014800101fa0a8c0d6805d1eee004433f87c08057008c0124029800e008c28f802581360002010c00700021a0400f401b801203e200cc1dd16d5005e004886a802b17ec0034013800e0bb4000400f800e145c0d081b10b3d00365088009800e0bc4000c00d000200a44354001801a000401a81d48003001c0078019001a00042fd8f928003001c00a800f0032009400680011b2a0cac199801b04ee0bec03a80131f8a061c07a83f5011a00ac087819700110006003800f0bf6001c01287cb000200540078019001a005c28c80f51f8600840e9802d1bfa379470a8e93042e08bc11683eb07e20f843c2802f0056010c0878095183a2f742c78892805f30840908b62805b001c01081d3002a003c00b85191f86147c01287cb000200341488049005a00bc1858c67029607940188b02805f001c2fe80de805b38540034021800e009400a800f06620cac148900d009217f46e54017800e009400a801b06a23d443bd89ce802b00b4012801503c200840038017033606640c7801b0ded00b6017802d002e00dc7e28c16806f005400c802d01ea043c072402f802a006401680f5004200940f0800100aa005c00689b10392072c01782df085900be0068abd002e287c13a8cf11d020964709880d050a0a041118d171a3a160c0618c6b042e33b421b894d1a3500b60038b9d001d0086006801500323e4a00ac0070bf6003e0038025002e20ec01f8b57004219ac0078e790bee034c68885ef0159) (ReplayFast.packedGroup 0 0x1002a000c002802d0d260012001c0050006004c0234003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22139 : (runProg 6 (evenMask 217) (s22139,get4 s22139 0) p22139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h90 h94 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4510 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1046 u53 53),Z5591,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1897 u53 53),Z7211,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,⟨⟨Z262,Z4994,Z262,Z262⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5765 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),(R Z7463 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z5146 u84 84),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1485,Z6760,Z1485,Z1485⟩,⟨(R u12 Z2255 12),Z7699,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3550⟩,⟨⟨(R u71 Z746 71),Z5433,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z6869,Z1746,Z1746⟩,(R Z2451 u127 127),Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4662 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5635 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1966,Z7254,Z1966,Z1966⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u7 Z310 7),(R Z5054 u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 Z1316 90),(R Z5814 u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z7512,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R u12 Z551 12),(R (R Z5180 u84 84) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1584,(R Z6790 u80 80),Z1584,Z1584⟩,⟨Z2285,Z7742,Z2285,Z2285⟩,Z3651⟩,⟨⟨(R u65 Z840 65),Z5466,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z6918,Z1773,Z1773⟩,(R (R Z2504 u80 80) u128 128),(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4724 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),Z5670,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z7283,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z333 71),(R (R Z5099 u84 84) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1375,(R Z5850 u120 120),Z1375,Z1375⟩,⟨Z2207,Z7584,Z2207,Z2207⟩,Z3385⟩,⟨⟨Z621,Z5240,Z621,Z621⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6814,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2342 u125 125),Z7765,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3716⟩,⟨⟨(R u90 Z908 90),(R Z5506 u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1820,Z6993,Z1820,Z1820⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4322⟩⟩,⟨⟨⟨Z141,Z4930,Z141,Z141⟩,⟨(R u71 Z1172 71),(R Z5707 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z7412 u80 80),Z2052,Z2052⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z370 71),(R Z5122 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u12 Z1404 12),Z6720,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2234,Z7607,Z2234,Z2234⟩,Z3469⟩,⟨⟨(R u74 Z683 74),(R Z5310 u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1701 65),Z6844,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2402,Z7823,Z2402,Z2402⟩,Z3784⟩,⟨⟨(R Z968 u84 84),Z5544,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1852 116),(R Z7188 u80 80),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2640 116),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4580 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1054,(R Z5605 u120 120),Z1054,Z1054⟩,⟨Z1919,Z7219,Z1919,Z1919⟩,(R u117 Z2746 117)⟩,⟨⟨Z270,Z5012,Z270,Z270⟩,⟨Z1235,(R Z5773 u127 127),Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R Z7470 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3231⟩,⟨⟨(R u12 Z497 12),(R (R Z5154 u84 84) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6770,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2260 12),Z7707,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3593⟩,⟨⟨(R Z754 u80 80),Z5438,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1754,Z6878,Z1754,Z1754⟩,Z2459,Z4074⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4670 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z5642 u127 127),Z1108,Z1108⟩,⟨Z1974,Z7260,Z1974,Z1974⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z320 71),(R Z5064 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5820 u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u74 Z2169 74),Z7528,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3328⟩,⟨⟨(R u12 Z555 12),(R (R Z5186 u84 84) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1600,Z6796,Z1600,Z1600⟩,⟨(R Z2293 u76 76),Z7748,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3670⟩,⟨⟨(R u65 Z849 65),(R Z5478 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z6938 u80 80),Z1791,Z1791⟩,(R u57 Z2509 57),(R (R Z4178 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4729 u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1143 7),(R Z5677 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R Z7296 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z338 7),(R Z5104 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R Z5856 u127 127),Z1388,Z1388⟩,⟨Z2217,Z7590,Z2217,Z2217⟩,Z3425⟩,⟨⟨Z632,(R Z5255 u120 120),Z632,Z632⟩,⟨Z1659,Z6825,Z1659,Z1659⟩,⟨(R Z2347 u125 125),Z7778,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3753⟩,⟨⟨Z919,Z5510,Z919,Z919⟩,⟨Z1827,Z6997,Z1827,Z1827⟩,(R u116 Z2587 116),(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4965 u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1184,Z5738,Z1184,Z1184⟩,⟨Z2058,(R Z7440 u80 80),Z2058,Z2058⟩,(R u57 Z3034 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5127 u84 84),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u12 Z1414 12),Z6726,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2239,Z7623,Z2239,Z2239⟩,Z3501⟩,⟨⟨Z705,Z5419,Z705,Z705⟩,⟨Z1712,Z6849,Z1712,Z1712⟩,Z2423,Z3823⟩,⟨⟨Z973,(R Z5563 u120 120),Z973,Z973⟩,⟨(R u116 Z1856 116),(R Z7193 u80 80),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 Z2645 116),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4610 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1064 117),(R Z5614 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z7238,Z1931,Z1931⟩,(R u117 Z2755 117)⟩,⟨⟨Z289,Z5036,Z289,Z289⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5782 u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2123 121),(R Z7485 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z519,(R Z5163 u84 84),Z519,Z519⟩,⟨Z1557,(R Z6780 u80 80),Z1557,Z1557⟩,⟨Z2270,Z7733,Z2270,Z2270⟩,Z3632⟩,⟨⟨(R u12 Z777 12),Z5443,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1759,Z6905,Z1759,Z1759⟩,Z2472,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4698 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,(R (R Z5651 u120 120) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z7266,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2832⟩,⟨⟨(R u71 Z325 71),(R Z5088 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1349,(R Z5831 u127 127),Z1349,Z1349⟩,⟨(R u74 Z2180 74),Z7535,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3372⟩,⟨⟨(R u12 Z565 12),Z5208,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R Z1604 u127 127),Z6802,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7753,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3692⟩,⟨⟨(R u65 Z856 65),Z5489,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,Z6960,Z1808,Z1808⟩,(R u121 Z2542 121),(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4906 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),Z5687,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z7311,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z342 7),(R Z5113 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1392,(R Z5866 u120 120),Z1392,Z1392⟩,⟨Z2222,Z7594,Z2222,Z2222⟩,Z3443⟩,⟨⟨Z647,Z5275,Z647,Z647⟩,⟨(R u1 Z1674 1),Z6834,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2384 126),Z7791,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3760⟩,⟨⟨Z940,Z5515,Z940,Z940⟩,⟨Z1836,Z7004,Z1836,Z1836⟩,(R u116 Z2599 116),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4977,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,(R Z5746 u127 127),Z1195,Z1195⟩,⟨Z2074,(R Z7448 u80 80),Z2074,Z2074⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z424 65),(R Z5132 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1433 90),Z6751,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2243,Z7688,Z2243,Z2243⟩,Z3515⟩,⟨⟨(R u7 Z714 7),Z5423,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z6857,Z1729,Z1729⟩,Z2429,Z3854⟩,⟨⟨Z981,(R Z5576 u127 127),Z981,Z981⟩,⟨(R u116 Z1861 116),(R Z7198 u80 80),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2655,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4618 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z5624 u127 127),Z1077,Z1077⟩,⟨Z1961,Z7249,Z1961,Z1961⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨Z295,Z5042,Z295,Z295⟩,⟨(R u121 Z1276 121),(R Z5799 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,Z7496,Z2131,Z2131⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R Z541 u76 76),(R Z5173 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1574,(R Z6785 u80 80),Z1574,Z1574⟩,⟨Z2276,Z7737,Z2276,Z2276⟩,Z3642⟩,⟨⟨(R u1 Z817 1),Z5454,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z6909,Z1763,Z1763⟩,Z2485,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4707 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1126 u94 94),(R Z5662 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z7273,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z329 71),(R Z5092 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1363,Z5841,Z1363,Z1363⟩,⟨Z2196,Z7557,Z2196,Z2196⟩,Z3378⟩,⟨⟨(R u12 (R Z572 u10 10) 12),(R Z5221 u127 127),(R u12 (R Z572 u10 10) 12),(R u12 (R Z572 u10 10) 12)⟩,⟨Z1614,Z6809,Z1614,Z1614⟩,⟨Z2325,Z7759,Z2325,Z2325⟩,Z3710⟩,⟨⟨Z877,(R Z5496 u120 120),Z877,Z877⟩,⟨Z1816,Z6978,Z1816,Z1816⟩,(R u121 (R u117 Z2550 117) 121),Z4246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5695 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z7398 u80 80),Z2041,Z2041⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z363 71),(R Z5117 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u12 Z1400 12),Z6714,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2226,Z7600,Z2226,Z2226⟩,Z3452⟩,⟨⟨Z654,Z5298,Z654,Z654⟩,⟨(R u65 Z1694 65),Z6840,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),Z7799,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3778⟩,⟨⟨Z961,Z5525,Z961,Z961⟩,⟨(R u116 Z1847 116),Z7174,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2629,Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4990 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1206,Z5754,Z1206,Z1206⟩,⟨(R Z2080 u120 120),(R Z7456 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3071⟩,⟨⟨(R u65 Z431 65),(R Z5140 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z6755,Z1461,Z1461⟩,⟨(R u12 Z2251 12),Z7693,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3524⟩,⟨⟨(R u7 Z722 7),(R Z5428 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1736,Z6862,Z1736,Z1736⟩,Z2438,Z3866⟩,⟨⟨(R Z992 u52 52),(R Z5586 u127 127),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1871,Z7204,Z1871,Z1871⟩,(R u116 Z2695 116),Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4518,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1048 u53 53),Z5592,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1899,Z7215,Z1899,Z1899⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,⟨⟨Z267,Z4995,Z267,Z267⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5767 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z7464 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z5149 u84 84),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1487,Z6761,Z1487,Z1487⟩,⟨(R u12 Z2257 12),Z7700,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3572⟩,⟨⟨(R u71 Z748 71),Z5434,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,Z6874,Z1749,Z1749⟩,(R Z2452 u127 127),Z3899⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4666,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R Z5637 u127 127),Z1103,Z1103⟩,⟨Z1969,Z7256,Z1969,Z1969⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u7 Z317 7),(R (R Z5055 u120 120) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5815 u120 120) u127 127),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z7515,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3321⟩,⟨⟨(R u12 Z552 12),(R Z5181 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1585,Z6793,Z1585,Z1585⟩,⟨(R Z2290 u76 76),Z7743,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3656⟩,⟨⟨(R u65 Z843 65),(R Z5470 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z6926,Z1787,Z1787⟩,(R (R Z2505 u80 80) u128 128),(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4726 u120 120) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1137 7),(R Z5671 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z7284,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z334,(R Z5100 u84 84),Z334,Z334⟩,⟨Z1378,(R (R Z5851 u120 120) u127 127),Z1378,Z1378⟩,⟨Z2212,Z7585,Z2212,Z2212⟩,Z3386⟩,⟨⟨Z628,(R Z5244 u120 120),Z628,Z628⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6815,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2344 u125 125),Z7767,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3733⟩,⟨⟨(R u90 Z910 90),(R (R Z5507 u120 120) u127 127),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1822,Z6994,Z1822,Z1822⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4342⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4952,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1174 71),(R Z5714 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,(R Z7413 u80 80),Z2053,Z2053⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z386 u80 80),(R (R Z5124 u84 84) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u12 Z1411 12),Z6721,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2236,Z7608,Z2236,Z2236⟩,Z3472⟩,⟨⟨(R u74 Z685 74),(R (R Z5311 u120 120) u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u65 Z1703 65),Z6845,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2404,Z7824,Z2404,Z2404⟩,Z3786⟩,⟨⟨Z969,(R Z5550 u127 127),Z969,Z969⟩,⟨Z1853,(R Z7189 u80 80),Z1853,Z1853⟩,(R u116 Z2642 116),(R Z4458 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4584,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R Z5607 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,Z7220,Z1924,Z1924⟩,(R u117 Z2748 117)⟩,⟨⟨Z271,Z5014,Z271,Z271⟩,⟨(R u57 Z1248 57),(R Z5776 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z7471 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u12 Z499 12),(R (R Z5156 u84 84) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6774,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2261 12),Z7708,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3611⟩,⟨⟨(R u12 Z770 12),(R Z5440 u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1755,Z6880,Z1755,Z1755⟩,Z2461,Z4114⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4684 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1109,(R Z5644 u120 120),Z1109,Z1109⟩,⟨Z1975,Z7261,Z1975,Z1975⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z5070 u84 84) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R Z5822 u127 127),Z1341,Z1341⟩,⟨(R u74 Z2171 74),Z7531,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3351⟩,⟨⟨(R u12 Z556 12),(R (R Z5190 u84 84) u120 120),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R Z1601 u127 127),Z6798,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2294 u76 76),Z7749,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3689⟩,⟨⟨(R u65 Z851 65),(R Z5480 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1793,(R Z6942 u80 80),Z1793,Z1793⟩,(R u121 Z2535 121),(R (R Z4180 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4730 u127 127),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1145 7),(R Z5679 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z7298 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z339 7),(R Z5105 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,(R Z5860 u120 120),Z1389,Z1389⟩,⟨Z2219,Z7591,Z2219,Z2219⟩,Z3434⟩,⟨⟨Z635,(R Z5257 u127 127),Z635,Z635⟩,⟨(R u1 Z1663 1),Z6829,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2377 126),Z7779,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3754⟩,⟨⟨Z922,Z5511,Z922,Z922⟩,⟨Z1829,Z6998,Z1829,Z1829⟩,(R u116 Z2589 116),Z4362⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4966,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1189,(R Z5740 u120 120),Z1189,Z1189⟩,⟨Z2061,(R Z7444 u80 80),Z2061,Z2061⟩,(R u121 Z3046 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5128 u84 84),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u90 Z1421 90),Z6727,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2240,Z7639,Z2240,Z2240⟩,Z3505⟩,⟨⟨(R u7 Z707 7),Z5420,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z6852,Z1723,Z1723⟩,Z2425,Z3830⟩,⟨⟨Z975,Z5566,Z975,Z975⟩,⟨(R u116 Z1858 116),(R Z7194 u80 80),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 Z2646 116),(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4612 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R Z5616 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z7239,Z1937,Z1937⟩,(R u117 Z2758 117)⟩,⟨⟨Z292,Z5037,Z292,Z292⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5786 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2125 121),Z7490,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z535,(R (R Z5164 u84 84) u127 127),Z535,Z535⟩,⟨Z1560,(R Z6782 u80 80),Z1560,Z1560⟩,⟨Z2271,Z7734,Z2271,Z2271⟩,Z3633⟩,⟨⟨Z782,Z5447,Z782,Z782⟩,⟨Z1760,Z6906,Z1760,Z1760⟩,(R Z2476 u46 46),(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4699 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,(R Z5652 u127 127),Z1121,Z1121⟩,⟨(R u7 Z1984 7),Z7267,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2834⟩,⟨⟨(R u71 Z326 71),(R Z5089 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,(R Z5835 u120 120),Z1355,Z1355⟩,⟨(R Z2183 u122 122),Z7536,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3373⟩,⟨⟨(R u12 Z566 12),Z5209,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1605 u127 127),Z6803,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7754,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3696⟩,⟨⟨Z859,(R Z5491 u120 120),Z859,Z859⟩,⟨Z1813,Z6961,Z1813,Z1813⟩,(R u121 (R u117 Z2544 117) 121),(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4908 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5690 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z7322,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z5114 u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1393,(R (R Z5867 u120 120) u127 127),Z1393,Z1393⟩,⟨Z2223,Z7596,Z2223,Z2223⟩,Z3446⟩,⟨⟨Z650,(R Z5276 u127 127),Z650,Z650⟩,⟨(R u1 Z1675 1),Z6835,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2386 126),Z7793,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3763⟩,⟨⟨Z941,Z5516,Z941,Z941⟩,⟨(R Z1842 u52 52),Z7005,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 Z2602 116),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4978 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R Z5750 u120 120),Z1197,Z1197⟩,⟨(R Z2077 u120 120),(R Z7449 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5135 u84 84) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6752,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2244,Z7689,Z2244,Z2244⟩,Z3517⟩,⟨⟨(R u7 Z716 7),Z5424,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,Z6858,Z1732,Z1732⟩,Z2431,Z3858⟩,⟨⟨Z982,(R Z5580 u127 127),Z982,Z982⟩,⟨(R u116 Z1863 116),(R Z7199 u80 80),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2659,Z4485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R Z5629 u120 120),Z1079,Z1079⟩,⟨Z1962,Z7250,Z1962,Z1962⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨Z296,(R Z5046 u127 127),Z296,Z296⟩,⟨(R u121 Z1277 121),(R Z5801 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z7497,Z2136,Z2136⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R Z543 u76 76),(R (R Z5175 u84 84) u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1580,(R Z6786 u80 80),Z1580,Z1580⟩,⟨Z2279,Z7738,Z2279,Z2279⟩,Z3644⟩,⟨⟨(R u1 Z823 1),Z5458,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,Z6911,Z1764,Z1764⟩,Z2491,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4708 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1127 u94 94),Z5663,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z7274,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z330 71),(R Z5093 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1364,(R Z5842 u127 127),Z1364,Z1364⟩,⟨Z2198,Z7568,Z2198,Z2198⟩,Z3380⟩,⟨⟨Z599,Z5222,Z599,Z599⟩,⟨Z1623,Z6810,Z1623,Z1623⟩,⟨Z2332,Z7760,Z2332,Z2332⟩,Z3712⟩,⟨⟨(R u90 Z895 90),(R Z5498 u127 127),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1817,Z6983,Z1817,Z1817⟩,(R u121 (R u117 Z2551 117) 121),Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4918 u84 84) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5697 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,(R Z7400 u80 80),Z2042,Z2042⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z364 71),(R Z5119 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1401,(R Z6716 u80 80),Z1401,Z1401⟩,⟨Z2228,Z7601,Z2228,Z2228⟩,Z3454⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z5302 u127 127),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z6841,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2394 126),Z7800,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3780⟩,⟨⟨(R Z964 u84 84),(R Z5531 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,Z7175,Z1848,Z1848⟩,Z2632,Z4422⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4991,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R Z5758 u120 120),Z1210,Z1210⟩,⟨(R Z2081 u120 120),(R Z7457 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z5141 u84 84),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6756,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2252 12),Z7696,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3533⟩,⟨⟨(R u7 Z723 7),Z5429,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z6864,Z1740,Z1740⟩,Z2440,Z3868⟩,⟨⟨(R Z994 u52 52),Z5587,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1873,Z7205,Z1873,Z1873⟩,(R u116 Z2700 116),(R Z4502 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4554,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1051,(R Z5595 u120 120),Z1051,Z1051⟩,⟨(R u117 Z1900 117),Z7216,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,⟨⟨Z268,Z4996,Z268,Z268⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5771 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),(R Z7465 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5150 u84 84),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1490,Z6765,Z1490,Z1490⟩,⟨(R u12 Z2258 12),Z7701,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3574⟩,⟨⟨(R u71 Z749 71),Z5436,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,Z6875,Z1750,Z1750⟩,(R Z2453 u127 127),Z3927⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4667,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R Z5640 u120 120),Z1105,Z1105⟩,⟨Z1972,Z7257,Z1972,Z1972⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z318 71),(R Z5056 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5816 u127 127),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2163,Z7518,Z2163,Z2163⟩,Z3326⟩,⟨⟨(R u12 Z553 12),(R (R Z5182 u84 84) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1590,Z6794,Z1590,Z1590⟩,⟨(R Z2291 u76 76),Z7744,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3661⟩,⟨⟨(R u65 Z845 65),(R Z5472 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6928,Z1788,Z1788⟩,(R (R Z2506 u80 80) u128 128),(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4727 u120 120) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),Z5672,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z7287,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z5101 u84 84) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,(R Z5852 u127 127),Z1379,Z1379⟩,⟨Z2213,Z7588,Z2213,Z2213⟩,Z3388⟩,⟨⟨Z629,Z5245,Z629,Z629⟩,⟨(R (R Z1657 u80 80) u128 128),Z6818,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2345 u125 125),Z7769,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3737⟩,⟨⟨(R Z913 u84 84),(R Z5508 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1823,Z6995,Z1823,Z1823⟩,(R (R Z2585 u54 54) u58 58),Z4343⟩⟩,⟨⟨⟨Z164,Z4953,Z164,Z164⟩,⟨(R u71 Z1175 71),(R Z5716 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,(R Z7419 u80 80),Z2054,Z2054⟩,(R u57 Z3032 57)⟩,⟨⟨Z387,(R Z5125 u84 84),Z387,Z387⟩,⟨Z1412,Z6723,Z1412,Z1412⟩,⟨Z2237,Z7613,Z2237,Z2237⟩,Z3475⟩,⟨⟨(R u74 Z696 74),(R Z5312 u127 127),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1704 65),Z6847,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2407,Z7827,Z2407,Z2407⟩,Z3789⟩,⟨⟨Z971,Z5557,Z971,Z971⟩,⟨(R u116 Z1854 116),(R Z7191 u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 Z2643 116),(R Z4459 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4586 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),Z5608,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1925,Z7223,Z1925,Z1925⟩,(R u117 Z2749 117)⟩,⟨⟨Z287,(R Z5020 u127 127),Z287,Z287⟩,⟨(R u57 Z1251 57),(R Z5778 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2119 121),(R Z7479 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u12 Z500 12),(R Z5158 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1553,Z6775,Z1553,Z1553⟩,⟨(R u12 Z2262 12),Z7723,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3613⟩,⟨⟨(R u12 Z771 12),Z5441,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1757,Z6903,Z1757,Z1757⟩,(R u64 Z2462 64),Z4116⟩⟩,⟨⟨⟨Z35,Z4686,Z35,Z35⟩,⟨Z1114,(R Z5646 u127 127),Z1114,Z1114⟩,⟨Z1976,Z7262,Z1976,Z1976⟩,Z2825⟩,⟨⟨(R u71 Z322 71),(R Z5071 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1346,(R Z5825 u120 120),Z1346,Z1346⟩,⟨(R u74 Z2175 74),Z7532,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3352⟩,⟨⟨(R u12 Z563 12),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R Z1602 u127 127),Z6799,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2295,Z7750,Z2295,Z2295⟩,Z3690⟩,⟨⟨(R u65 Z853 65),(R Z5485 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1799,Z6950,Z1799,Z1799⟩,(R u121 (R u117 Z2538 117) 121),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4731 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z5680,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z7299 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z340 7),(R Z5107 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,(R (R Z5861 u120 120) u127 127),Z1390,Z1390⟩,⟨Z2220,Z7592,Z2220,Z2220⟩,Z3439⟩,⟨⟨Z644,(R Z5265 u120 120),Z644,Z644⟩,⟨(R u1 Z1666 1),Z6831,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2380 126),Z7787,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3756⟩,⟨⟨Z926,Z5512,Z926,Z926⟩,⟨Z1831,Z7001,Z1831,Z1831⟩,(R u116 Z2590 116),Z4364⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4969,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1191,(R Z5742 u127 127),Z1191,Z1191⟩,⟨Z2067,(R Z7445 u80 80),Z2067,Z2067⟩,(R u121 Z3047 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5129 u84 84),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u90 Z1424 90),(R Z6749 u80 80),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2241,Z7643,Z2241,Z2241⟩,Z3506⟩,⟨⟨(R u7 Z710 7),Z5421,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z6853,Z1724,Z1724⟩,Z2426,Z3833⟩,⟨⟨Z976,(R Z5571 u127 127),Z976,Z976⟩,⟨Z1859,(R Z7195 u80 80),Z1859,Z1859⟩,(R u116 Z2647 116),Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,Z5618,Z1070,Z1070⟩,⟨Z1951,Z7244,Z1951,Z1951⟩,(R u117 Z2761 117)⟩,⟨⟨Z293,(R Z5039 u120 120),Z293,Z293⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5787 u120 120) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2126 121),Z7491,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z538,(R Z5165 u84 84),Z538,Z538⟩,⟨Z1564,(R Z6783 u80 80),Z1564,Z1564⟩,⟨Z2273,Z7735,Z2273,Z2273⟩,Z3635⟩,⟨⟨Z811,(R Z5451 u120 120),Z811,Z811⟩,⟨Z1761,Z6907,Z1761,Z1761⟩,Z2481,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4700 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1123 u94 94),Z5656,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z7268,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2843⟩,⟨⟨(R u71 Z327 71),(R Z5090 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R (R Z5836 u120 120) u127 127),Z1358,Z1358⟩,⟨Z2189,Z7547,Z2189,Z2189⟩,Z3375⟩,⟨⟨(R u12 (R Z569 u10 10) 12),(R Z5219 u120 120),(R u12 (R Z569 u10 10) 12),(R u12 (R Z569 u10 10) 12)⟩,⟨Z1611,Z6807,Z1611,Z1611⟩,⟨(R (R Z2320 u46 46) u61 61),Z7756,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3707⟩,⟨⟨Z864,(R Z5493 u127 127),Z864,Z864⟩,⟨Z1814,Z6962,Z1814,Z1814⟩,(R u121 Z2547 121),Z4208⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4910 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),Z5691,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z7344,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z344 7),(R Z5115 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1394,(R Z5868 u127 127),Z1394,Z1394⟩,⟨Z2224,Z7597,Z2224,Z2224⟩,Z3449⟩,⟨⟨Z651,Z5283,Z651,Z651⟩,⟨(R u65 Z1689 65),Z6836,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),Z7795,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3775⟩,⟨⟨Z956,(R Z5518 u120 120),Z956,Z956⟩,⟨Z1845,Z7027,Z1845,Z1845⟩,(R Z2611 u122 122),Z4396⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4982,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,(R (R Z5751 u120 120) u127 127),Z1200,Z1200⟩,⟨Z2078,(R Z7450 u80 80),Z2078,Z2078⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5137 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z6753,Z1447,Z1447⟩,⟨(R u12 Z2246 12),Z7690,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3519⟩,⟨⟨(R u7 Z719 7),Z5425,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,Z6859,Z1734,Z1734⟩,Z2432,Z3859⟩,⟨⟨Z984,(R Z5584 u120 120),Z984,Z984⟩,⟨(R u116 Z1864 116),Z7202,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2665,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4650,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R Z5631 u127 127),Z1082,Z1082⟩,⟨Z1963,Z7252,Z1963,Z1963⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨Z297,(R Z5048 u120 120),Z297,Z297⟩,⟨(R u121 Z1279 121),(R Z5808 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7498,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R Z544 u76 76),(R (R Z5177 u84 84) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1581,(R Z6788 u80 80),Z1581,Z1581⟩,⟨Z2280,Z7740,Z2280,Z2280⟩,Z3645⟩,⟨⟨(R u1 Z825 1),(R Z5461 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z6912,Z1765,Z1765⟩,(R Z2501 u128 128),(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4722 u120 120),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1128 u94 94),Z5665,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),Z7275,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2888⟩,⟨⟨(R u71 Z331 71),(R Z5094 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,(R Z5844 u120 120),Z1370,Z1370⟩,⟨Z2200,Z7578,Z2200,Z2200⟩,Z3382⟩,⟨⟨Z609,Z5233,Z609,Z609⟩,⟨Z1637,Z6811,Z1637,Z1637⟩,⟨Z2334,Z7762,Z2334,Z2334⟩,Z3713⟩,⟨⟨(R u90 Z899 90),(R Z5500 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1818,Z6988,Z1818,Z1818⟩,Z2560,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4920 u84 84) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5705 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z7401 u80 80),Z2044,Z2044⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z366 71),(R Z5120 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u12 Z1402 12),Z6717,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2230,Z7602,Z2230,Z2230⟩,Z3456⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5304 u120 120),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z6842,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2396,Z7808,Z2396,Z2396⟩,Z3782⟩,⟨⟨(R Z966 u84 84),Z5540,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1849,Z7178,Z1849,Z1849⟩,(R Z2635 u52 52),Z4425⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4992,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R Z5760 u127 127),Z1222,Z1222⟩,⟨(R Z2082 u120 120),(R Z7458 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z5142 u84 84),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6757,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2253,Z7697,Z2253,Z2253⟩,Z3534⟩,⟨⟨(R u71 Z742 71),Z5431,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,Z6865,Z1741,Z1741⟩,(R Z2448 u127 127),Z3875⟩,⟨⟨Z1023,Z5588,Z1023,Z1023⟩,⟨Z1893,Z7206,Z1893,Z1893⟩,(R u116 Z2706 116),Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4562,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1053 117),(R Z5597 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),Z7217,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,⟨⟨Z269,(R Z5001 u127 127),Z269,Z269⟩,⟨(R (R Z1234 u84 84) u120 120),Z5772,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2112 121),(R Z7469 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u12 Z496 12),(R Z5151 u84 84),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6769,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2259,Z7702,Z2259,Z2259⟩,Z3589⟩,⟨⟨(R u71 Z751 71),Z5437,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,Z6877,Z1752,Z1752⟩,Z2454,Z3955⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,Z5641,Z1106,Z1106⟩,⟨Z1973,Z7258,Z1973,Z1973⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z319 71),(R Z5060 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5817,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u74 Z2166 74),Z7522,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3327⟩,⟨⟨(R u12 Z554 12),(R (R Z5184 u84 84) u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1591,Z6795,Z1591,Z1591⟩,⟨(R Z2292 u76 76),Z7747,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3663⟩,⟨⟨(R u65 Z847 65),Z5474,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z6936 u80 80),Z1790,Z1790⟩,Z2507,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4728 u120 120) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5673,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z7294 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z337 7),(R Z5102 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1386,(R Z5854 u120 120),Z1386,Z1386⟩,⟨Z2216,Z7589,Z2216,Z2216⟩,Z3390⟩,⟨⟨Z631,(R Z5246 u127 127),Z631,Z631⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6824,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2346 u125 125),Z7772,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3750⟩,⟨⟨Z917,Z5509,Z917,Z917⟩,⟨Z1825,Z6996,Z1825,Z1825⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4358 u120 120)⟩⟩,⟨⟨⟨Z180,(R Z4963 u120 120),Z180,Z180⟩,⟨Z1182,(R Z5724 u127 127),Z1182,Z1182⟩,⟨Z2055,(R Z7426 u80 80),Z2055,Z2055⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5126 u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u12 Z1413 12),Z6725,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2238,Z7614,Z2238,Z2238⟩,Z3500⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5418,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1706,Z6848,Z1706,Z1706⟩,Z2413,Z3792⟩,⟨⟨Z972,(R Z5558 u127 127),Z972,Z972⟩,⟨Z1855,(R Z7192 u80 80),Z1855,Z1855⟩,(R u116 Z2644 116),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4594,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1060,Z5611,Z1060,Z1060⟩,⟨Z1928,Z7227,Z1928,Z1928⟩,(R u117 Z2752 117)⟩,⟨⟨Z288,(R Z5035 u127 127),Z288,Z288⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5780 u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2121 121),(R Z7483 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u12 Z503 12),(R (R Z5162 u84 84) u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1554,(R Z6779 u80 80),Z1554,Z1554⟩,⟨Z2269,Z7729,Z2269,Z2269⟩,Z3620⟩,⟨⟨(R u12 Z776 12),(R Z5442 u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1758,Z6904,Z1758,Z1758⟩,Z2463,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,(R Z5650 u120 120),Z1115,Z1115⟩,⟨Z1977,Z7265,Z1977,Z1977⟩,Z2830⟩,⟨⟨(R u71 Z324 71),(R (R Z5072 u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1347,(R Z5827 u127 127),Z1347,Z1347⟩,⟨(R u74 Z2177 74),Z7534,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3353⟩,⟨⟨(R u12 Z564 12),(R (R Z5192 u84 84) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1603 u127 127),Z6801,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2310,Z7751,Z2310,Z2310⟩,Z3691⟩,⟨⟨(R u65 Z854 65),(R Z5487 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z6955,Z1805,Z1805⟩,(R u121 Z2541 121),(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4732 u127 127),Z88,Z88⟩,⟨(R u7 Z1148 7),(R Z5686 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z7308,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z341 7),(R Z5108 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,(R Z5862 u127 127),Z1391,Z1391⟩,⟨Z2221,Z7593,Z2221,Z2221⟩,Z3441⟩,⟨⟨Z646,(R Z5267 u127 127),Z646,Z646⟩,⟨(R u1 Z1672 1),Z6832,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2382 126),Z7788,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3757⟩,⟨⟨Z938,Z5514,Z938,Z938⟩,⟨Z1833,Z7002,Z1833,Z1833⟩,(R u116 Z2598 116),(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4971,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R Z5744 u120 120),Z1193,Z1193⟩,⟨Z2071,(R Z7446 u80 80),Z2071,Z2071⟩,(R u121 Z3048 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5131 u84 84),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1427,Z6750,Z1427,Z1427⟩,⟨Z2242,Z7648,Z2242,Z2242⟩,Z3509⟩,⟨⟨(R u7 Z713 7),Z5422,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,Z6856,Z1726,Z1726⟩,Z2428,Z3835⟩,⟨⟨Z978,Z5575,Z978,Z978⟩,⟨(R u116 Z1860 116),(R Z7197 u80 80),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2649 116),Z4477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z5622 u120 120),Z1076,Z1076⟩,⟨Z1955,Z7248,Z1955,Z1955⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨Z294,(R Z5041 u127 127),Z294,Z294⟩,⟨(R u121 Z1274 121),(R Z5788 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z7494,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R Z540 u76 76),(R (R Z5171 u84 84) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1566,(R Z6784 u80 80),Z1566,Z1566⟩,⟨Z2274,Z7736,Z2274,Z2274⟩,Z3641⟩,⟨⟨(R u1 Z814 1),(R Z5453 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z6908,Z1762,Z1762⟩,Z2482,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4702,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1124 u94 94),(R Z5660 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),Z7269,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z328 71),(R Z5091 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1361,(R Z5837 u127 127),Z1361,Z1361⟩,⟨Z2194,Z7548,Z2194,Z2194⟩,Z3376⟩,⟨⟨(R u12 (R Z570 u10 10) 12),Z5220,(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨Z1612,Z6808,Z1612,Z1612⟩,⟨Z2323,Z7758,Z2323,Z2323⟩,Z3708⟩,⟨⟨Z868,Z5494,Z868,Z868⟩,⟨Z1815,Z6967,Z1815,Z1815⟩,(R u121 Z2548 121),Z4218⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4913 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5692 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,Z7353,Z2038,Z2038⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z361 71),(R Z5116 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1399,(R (R Z5872 u120 120) u127 127),Z1399,Z1399⟩,⟨Z2225,Z7598,Z2225,Z2225⟩,Z3451⟩,⟨⟨Z652,(R Z5291 u127 127),Z652,Z652⟩,⟨(R u65 Z1692 65),Z6839,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),Z7798,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3776⟩,⟨⟨Z958,Z5519,Z958,Z958⟩,⟨Z1846,(R Z7173 u80 80),Z1846,Z1846⟩,Z2613,(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4988 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R Z5752 u127 127),Z1203,Z1203⟩,⟨(R Z2079 u120 120),(R Z7452 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u65 Z430 65),(R Z5138 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1459,Z6754,Z1459,Z1459⟩,⟨(R u12 Z2249 12),Z7692,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3521⟩,⟨⟨(R u7 Z720 7),Z5426,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z6860,Z1735,Z1735⟩,Z2434,Z3861⟩,⟨⟨Z987,(R (R Z5585 u120 120) u127 127),Z987,Z987⟩,⟨Z1866,Z7203,Z1866,Z1866⟩,(R u116 Z2694 116),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5633,Z1088,Z1088⟩,⟨Z1965,Z7253,Z1965,Z1965⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z298,(R Z5050 u127 127),Z298,Z298⟩,⟨(R u121 Z1280 121),(R Z5810 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z7508,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z545,(R Z5178 u84 84),Z545,Z545⟩,⟨Z1582,(R Z6789 u80 80),Z1582,Z1582⟩,⟨Z2282,Z7741,Z2282,Z2282⟩,Z3649⟩,⟨⟨(R u1 Z827 1),(R Z5463 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1771,Z6913,Z1771,Z1771⟩,(R (R Z2503 u80 80) u128 128),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4723 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R Z5669 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z7278,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z332 71),(R Z5095 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,(R Z5846 u127 127),Z1373,Z1373⟩,⟨Z2206,Z7581,Z2206,Z2206⟩,Z3384⟩,⟨⟨Z620,(R Z5234 u127 127),Z620,Z620⟩,⟨(R (R Z1654 u94 94) u128 128),Z6813,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2336,Z7763,Z2336,Z2336⟩,Z3715⟩,⟨⟨(R u90 Z907 90),(R Z5502 u127 127),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1819,Z6992,Z1819,Z1819⟩,Z2570,Z4318⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4924,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5706 u120 120) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R Z7407 u80 80),Z2047,Z2047⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z367 71),(R Z5121 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1403,Z6719,Z1403,Z1403⟩,⟨Z2233,Z7605,Z2233,Z2233⟩,Z3458⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z5306 u127 127),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z6843,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z7812,Z2401,Z2401⟩,Z3783⟩,⟨⟨(R Z967 u84 84),(R Z5541 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1850 116),Z7179,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z2637 u52 52),Z4448⟩⟩,⟨⟨⟨Z247,Z4993,Z247,Z247⟩,⟨(R Z1229 u84 84),Z5761,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,(R Z7461 u80 80),Z2083,Z2083⟩,(R u116 Z3106 116)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z5145 u84 84) u120 120),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6759,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2254,Z7698,Z2254,Z2254⟩,Z3547⟩,⟨⟨(R u71 Z745 71),Z5432,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,Z6866,Z1744,Z1744⟩,(R Z2450 u127 127),Z3880⟩,⟨⟨Z1044,Z5589,Z1044,Z1044⟩,⟨(R Z1894 u53 53),Z7207,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R u116 Z2713 116) u120 120),Z4508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22139 ok22139)
