import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s34536 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328481304) (lf 90117) (lf 90117)) (node (lf 123158188531870) (lf 6711476248) (lf 123158188531870) (lf 123158188531870)) (node (lf 1441187619047604256) (lf 1080966172667084858) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219142) (lf 6494019608349008805910) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 79791760605869319544422404) (lf 1053934681110429736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670247) (lf 774711501595705384) (lf 3288670247) (lf 3288670247)) (node (lf 99739700883462732043010058) (lf 1080983764853358682) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 7453340379872779288612) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 119856096297032) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 7084360466799689891884) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 7674593206973476683784) (lf 132506252353741) (lf 132506252353741)) (lf 3244315)) (node (node (lf 85232590831888008332066826) (lf 819747494782369816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104465887019174) (lf 8634031088580233429044) (lf 104465887019174) (lf 104465887019174)) (node (lf 120410684874907) (lf 7674611223571009454092) (lf 120410684874907) (lf 120410684874907)) (lf 3162443))) (node (node (node (lf 1204359) (lf 117657073008664) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 128649974808600) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 8855355995265201438784) (lf 14161600707) (lf 14161600707)) (node (lf 1974441) (lf 8191291199919214952470) (lf 1974441) (lf 1974441))) (node (node (lf 24740957921293) (lf 864790093561856052) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653513) (lf 8855247895680004816936) (lf 11879653513) (lf 11879653513)) (node (lf 44535388921869) (lf 5682263782215928414216) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 7305793449980110340134) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 1053954472319729740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494649641645491159056) (lf 1080958476085690412) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430134419) (lf 8781532959386884407304) (lf 14430134419) (lf 14430134419)) (lf 3260709)) (node (node (lf 1279039888305635348) (lf 918828887084204056) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1405152774043533336) (lf 837769591081353270) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 53332690034719) (lf 7674521155976508391444) (lf 53332690034719) (lf 53332690034719)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 954848892238331932) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 6715425576528734748700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 116561454579844) (lf 1008918473160097864) (lf 116561454579844) (lf 116561454579844)) (node (lf 925803) (lf 7453367395972985421850) (lf 925803) (lf 925803))) (node (node (lf 647185) (lf 918834388602028086) (lf 647185) (lf 647185)) (node (lf 8633913991695816810634) (lf 8264979106917989695528) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989323) (lf 7010438362724686807048) (lf 6375989323) (lf 6375989323)) (node (lf 3350935) (lf 7674755355251759988778) (lf 3350935) (lf 3350935))) (node (node (lf 47830836387863) (lf 1008923973604081750) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 7527091336166825705524) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 7231790286609372577804) (lf 52232641470487) (lf 52232641470487)) (lf 3244337)) (node (node (lf 2080595991) (lf 837769590141796376) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 1035927976699035702) (lf 104466155389082) (lf 104466155389082)) (node (lf 8265145767599913156766) (lf 7453232284685629177876) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490145))) (node (node (node (lf 188423) (lf 864783496760524840) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 85768618442780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 1053965465221333064) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503521126143666798638) (lf 7453376406470775062560) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 927837191354269830) (lf 105562176553024) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 96768634470564) (lf 1053934678895558696) (lf 96768634470564) (lf 96768634470564)) (node (lf 1712209) (lf 7674566185375712411656) (lf 1712209) (lf 1712209)) (node (lf 3260687) (lf 8191264200311683235902) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 128652189450340) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 8265006135112823734324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761493) (lf 6272586616372495335436) (lf 1761493) (lf 1761493)) (lf 3277119)) (node (node (lf 1318945) (lf 102261292744728) (lf 1318945) (lf 1318945)) (node (lf 106115691372703) (lf 8855419040162426601526) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 8191048005539336503318) (lf 1859683) (lf 1859683)) (lf 3506547)))) (node (node (node (node (lf 155659) (lf 100064886702104) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 1080976068271767576) (lf 2885984291) (lf 2885984291)) (node (lf 12953567392) (lf 8855446063959214129210) (lf 12953567392) (lf 12953567392)) (node (lf 15504007335) (lf 7453340372176197894166) (lf 15504007335) (lf 15504007335))) (node (node (lf 92368171745412) (lf 837764098019508268) (lf 92368171745412) (lf 92368171745412)) (node (lf 26940786647049) (lf 6715425583125804515368) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 5534653800828964536328) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194289) (lf 7453376408669798318116) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403111059) (lf 9328951368) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 7527091331768779194412) (lf 12819226795) (lf 12819226795)) (node (lf 131956429430990) (lf 7453250292487068925960) (lf 131956429430990) (lf 131956429430990)) (lf 3375389)) (node (node (lf 120407060603027) (lf 918826688060915736) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362526773) (lf 8855401024664405458996) (lf 4362526773) (lf 4362526773)) (node (lf 1794253) (lf 7453367388276404027404) (lf 1794253) (lf 1794253)) (lf 3293515))) (node (node (node (lf 1335435) (lf 123154631229464) (lf 1335435) (lf 1335435)) (node (lf 29140078338053) (lf 6346436651858344083484) (lf 29140078338053) (lf 29140078338053)) (node (lf 8338874188302428700867) (lf 963875880085143616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181262891) (lf 6272613645666841002010) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000833945388945089052676) (lf 963869285364187188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438613270563) (lf 7527091329569755938856) (lf 32438613270563) (lf 32438613270563)) (node (lf 13758980293) (lf 6272559592575707807752) (lf 13758980293) (lf 13758980293)) (node (lf 1949886) (lf 7674737338654227218470) (lf 1949886) (lf 1949886))) (node (node (lf 117110136283283) (lf 981901276328181844) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 954857685714108460) (lf 106114751783081) (lf 106114751783081)) (node (lf 186922681647172) (lf 7674755336560062316552) (lf 186922681647172) (lf 186922681647172)) (lf 3227943)) (node (node (lf 88521223397525) (lf 819754091852234776) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576115755) (lf 8855274924974350483510) (lf 34638576115755) (lf 34638576115755)) (node (lf 105784551419033653416149022) (lf 7231817312605183361044) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440987))) (node (node (node (lf 9463472261) (lf 85771235917852) (lf 9463472261) (lf 9463472261)) (node (lf 810742502000967812) (lf 8633886960198017777692) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56629748359235) (lf 1080976068271767624) (lf 56629748359235) (lf 56629748359235)) (node (lf 925797) (lf 8191264180520473935898) (lf 925797) (lf 925797))) (node (node (lf 647199) (lf 1008906381149601846) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 7527136365566029725736) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 7674521149379438624776) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 7305793455477668479024) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 1008926172627337306) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 819754094939258932) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 8191020978444014092300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178809)) (node (node (lf 6375596055) (lf 954863182198259736) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 918834386253217846) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818464) (lf 7305793440084505690132) (lf 193520556818464) (lf 193520556818464)) (lf 3506533))) (node (node (node (lf 1237127) (lf 918826692289069096) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 954848889621086236) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035945575865442438) (lf 131948912345160) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194347) (lf 8191264183819008819232) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957261) (lf 1008911878707740736) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 918826689671823400) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 6272631650169745866760) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178773) (lf 8781587035567761784900) (lf 3178773) (lf 3178773))) (node (node (lf 1677910025) (lf 1080990363466727526) (lf 1677910025) (lf 1677910025)) (node (lf 99517749035156) (lf 918833285130944564) (lf 99517749035156) (lf 99517749035156)) (node (lf 1794139) (lf 6051252709085342334988) (lf 1794139) (lf 1794139)) (lf 3522881)) (node (node (lf 35736342732817) (lf 105557948629016) (lf 35736342732817) (lf 35736342732817)) (node (lf 105015911309471) (lf 1053942375477182518) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913024067) (lf 7453205264187376533526) (lf 6913024067) (lf 6913024067)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 105557411430411) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 981902372551442456) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 963875879145504832) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 7674728322658879438870) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 963864887317676076) (lf 221195) (lf 221195)) (node (lf 92919941079177) (lf 7527082322370501181480) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768067) (lf 6124949611188743929864) (lf 129207314768067) (lf 129207314768067)) (node (lf 974899) (lf 8191264186018032074788) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 131950455947336) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 8855274919476792344620) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 7453277314084833198088) (lf 6107603027) (lf 6107603027)) (lf 3178785)) (node (node (lf 8043618172539944263818) (lf 1008898681950502936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362526745) (lf 1008905279289163828) (lf 4362526745) (lf 4362526745)) (node (lf 1843357) (lf 7674755338759085572108) (lf 1843357) (lf 1843357)) (lf 3244369))) (node (node (node (lf 1597603) (lf 128652189450264) (lf 1597603) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 756690504137375772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042021443) (lf 1008911876358930496) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407411962027) (lf 6272631660065350516762) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 774704907278172292) (lf 98965107015732) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90068884532267570048622602) (lf 8264961092519480180776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758931085) (lf 7453151213295266594824) (lf 13758931085) (lf 13758931085)) (node (lf 3162371) (lf 8191291208715307974694) (lf 3162371) (lf 3162371))) (node (node (lf 810733704834072708) (lf 1035944471588290644) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030833321) (lf 8855419034664868462636) (lf 132503030833321) (lf 132503030833321)) (node (lf 1745107) (lf 5534689831825006821388) (lf 1745107) (lf 1745107)) (lf 3162411)) (node (node (lf 10805813389) (lf 918833285130780696) (lf 10805813389) (lf 10805813389)) (node (lf 1414164371814629402) (lf 864791190724673590) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321431) (lf 6051252713483388846100) (lf 15101321431) (lf 15101321431)) (lf 3211615))) (node (node (node (lf 10000375941) (lf 774711504212951080) (lf 10000375941) (lf 10000375941)) (node (lf 56628003282983) (lf 819740900799725596) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630151012419) (lf 117654455763016) (lf 56630151012419) (lf 56630151012419)) (node (lf 827437) (lf 7453232291282698944544) (lf 827437) (lf 827437))) (node (node (lf 1433739) (lf 1053942377423388726) (lf 1433739) (lf 1433739)) (node (lf 3020251173) (lf 8633941009990616088616) (lf 3020251173) (lf 3020251173)) (node (lf 16040730831) (lf 6272586614173472079880) (lf 16040730831) (lf 16040730831)) (node (lf 3178765) (lf 7674737344151785357360) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 1053962168901124186) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 837768491569725492) (lf 12550856883) (lf 12550856883)) (node (lf 14430134423) (lf 6051207673089068548108) (lf 14430134423) (lf 14430134423)) (lf 3309881)) (node (node (lf 12819112095) (lf 100062269456408) (lf 12819112095) (lf 12819112095)) (node (lf 96111964126363120197550110) (lf 954863183272247350) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321377) (lf 7453376399873705295892) (lf 15101321377) (lf 15101321377)) (lf 3260783))) (node (node (node (lf 22541666164741) (lf 963862688562855976) (lf 22541666164741) (lf 22541666164741)) (node (lf 8486285992611741450374) (lf 1080949679992897564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 1008918473428697164) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192058031) (lf 7231871364596804927524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288604689) (lf 1035933474257109003) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 8634031081983163662376) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 7453223270889304653832) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162391) (lf 8781587036667273412678) (lf 3162391) (lf 3162391))) (node (node (lf 2214797321) (lf 810733698323546136) (lf 2214797321) (lf 2214797321)) (node (lf 4228309015) (lf 98962757976116) (lf 4228309015) (lf 4228309015)) (node (lf 1558297154224275482) (lf 7305631306099873546252) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211591)) (node (node (lf 87045020344130017658339344) (lf 981890277923356696) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819292335) (lf 8855491097756464660534) (lf 12819292335) (lf 12819292335)) (node (lf 15772442819) (lf 6493992586751244533782) (lf 15772442819) (lf 15772442819)) (lf 9060286475)))) (node (node (node (node (lf 1138821) (lf 112159514787864) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 1080983764853276696) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 1035933474257174592) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 7674737329858134196246) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269899) (lf 1035922481624170540) (lf 1269899) (lf 1269899)) (node (lf 11342766217) (lf 8264952085320225423400) (lf 11342766217) (lf 11342766217)) (node (lf 8634058123378647646346) (lf 7305541231908302716936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859763) (lf 7453277330577507614758) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 112159246549068) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 918828887084433452) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 7674701293364533772296) (lf 14295916739) (lf 14295916739)) (lf 3293473)) (node (node (lf 18143888236565) (lf 1080956277062172696) (lf 18143888236565) (lf 18143888236565)) (node (lf 3557105689) (lf 1053941275965554740) (lf 3557105689) (lf 3557105689)) (node (lf 1008926177527169180) (lf 5903633724897170210836) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3424597))) (node (node (node (lf 1409359877) (lf 810733703893778460) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 8855193845887406506012) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 8855473088855513284672) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857656139946) (lf 8191102050933888303130) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7527046286980775231620) (lf 1053941278180196404) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167038635) (lf 8855256902879259574312) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 5903633718300100444168) (lf 5436465223) (lf 5436465223)) (node (lf 3227907) (lf 7674728333653995716650) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957683957892) (lf 1080980467862077524) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080961229026328744) (lf 1080958476085919788) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1745045) (lf 6124985642184786214924) (lf 1745045) (lf 1745045)) (lf 3309867)) (node (node (lf 2214846491) (lf 1008905279020367896) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 954863182198407222) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070927) (lf 7305631310497920057364) (lf 14967070927) (lf 14967070927)) (lf 3342687))) (node (node (node (lf 13221666949) (lf 819747500486737960) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 864776895194464284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1053962166686400584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929871) (lf 7305793446681575456800) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695879) (lf 102263641669690) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 981877083783888936) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 6125039683181291503624) (lf 14966972615) (lf 14966972615)) (node (lf 3293453) (lf 7453367415764194721854) (lf 3293453) (lf 3293453))) (node (node (lf 963870385950048390) (lf 1035951066443415563) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1482805) (lf 864790089333997620) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 7453160222693544607756) (lf 122609976631495) (lf 122609976631495)) (lf 3522875)) (node (node (lf 14966579355) (lf 864793387331960856) (lf 14966579355) (lf 14966579355)) (node (lf 11732412989545260630046) (lf 8634040096878999814198) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843409) (lf 8781559987581718446100) (lf 1843409) (lf 1843409)) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 92368037249064) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 774711499716657192) (lf 1384489) (lf 1384489)) (node (lf 1477224663142154248) (lf 8855491109851092566092) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040943823) (lf 7453250307880231714852) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 116557292929096) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 8486511172588747358248) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 6494001586253917896712) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293463)) (node (node (lf 50031738724379) (lf 1053928081825431576) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 8633995059783214399540) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070875) (lf 7231871351402665394188) (lf 14967070875) (lf 14967070875)) (lf 3342663)) (node (node (lf 123708011454621) (lf 1053947873035026456) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592305) (lf 981886979388538938) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 7231871356900223533078) (lf 1892455) (lf 1892455)) (lf 85771235328024))))) (node (node (node (node (node (lf 155653) (lf 98965106622488) (lf 155653) (lf 155653)) (node (lf 123158188531868) (lf 126450682888216) (lf 123158188531868) (lf 123158188531868)) (node (lf 106115691323553) (lf 918836585276473402) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012121219110) (lf 7453250300183650320406) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 79791760605869320014209030) (lf 1080956278606266408) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 8486276985408123666472) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 1080987063388242016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 7305793448880598712356) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 123154362794056) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 7822230229749414133804) (lf 12819243183) (lf 12819243183)) (node (lf 123159329751244) (lf 8781397851398063046664) (lf 123159329751244) (lf 123159329751244)) (lf 3277083)) (node (node (lf 85232590957989897477251082) (lf 837761893560287256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104465887019158) (lf 8855392017465150701620) (lf 104465887019158) (lf 104465887019158)) (node (lf 999919527894007962) (lf 7453277316283856453644) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195211))) (node (node (node (lf 1335431) (lf 119855827861528) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 131948912345112) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235342531) (lf 8265096213702441074752) (lf 15235342531) (lf 15235342531)) (node (lf 16108011688) (lf 8781587010278994346006) (lf 16108011688) (lf 16108011688))) (node (node (lf 24740957888517) (lf 98965106786356) (lf 24740957888517) (lf 24740957888517)) (node (lf 792726454291169416) (lf 6863008542915004121128) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 5903624711100845686792) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 7453367402570055188518) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 1080976069815566412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524526761) (lf 918828888695078956) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569875) (lf 7453376393276635529224) (lf 14698569875) (lf 14698569875)) (lf 3309861)) (node (node (lf 1279039888305635340) (lf 954857684640038936) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1405158271735889944) (lf 8264979114614571089974) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 53332690001999) (lf 6051225691885624573972) (lf 53332690001999) (lf 53332690001999)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 963856091493089308) (lf 4630618117) (lf 4630618117)) (node (lf 810742502202319010) (lf 7084360458003596869660) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 954875284410613892) (lf 112156897542216) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 876645) (lf 7674728324857902694426) (lf 876645) (lf 876645))) (node (node (lf 385035) (lf 954863185621057590) (lf 385035) (lf 385035)) (node (lf 8633913990596238000266) (lf 8633913988392851816488) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731147) (lf 7231799291609604079624) (lf 7449731147) (lf 7449731147)) (node (lf 3383707) (lf 8191264189316566958122) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 117656804687958) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 7822239241346715402292) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 7305577262904345001996) (lf 65427317907527) (lf 65427317907527)) (lf 3260721)) (node (node (lf 4228112411) (lf 864791188308672536) (lf 4228112411) (lf 4228112411)) (node (lf 102816283967642) (lf 1053942375476953142) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 7453250299084138692628) (lf 1843297) (lf 1843297)) (lf 3514795))) (node (node (node (lf 319495) (lf 92368037019688) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 1035913683047874588) (lf 127004935774371) (lf 127004935774371)) (node (lf 963883583311200390) (lf 1080987063388209224) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13503521126143398363182) (lf 7674737335355692335136) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1140957193) (lf 105557948629003) (lf 1140957193) (lf 1140957193)) (node (lf 96768634470540) (lf 1080956277062434856) (lf 96768634470540) (lf 96768634470540)) (node (lf 44535523156041) (lf 8191075019440519381000) (lf 44535523156041) (lf 44535523156041)) (node (lf 3293455) (lf 8781560010671462629438) (lf 3293455) (lf 3293455))) (node (node (lf 1677910037) (lf 131950455947364) (lf 1677910037) (lf 1677910037)) (node (lf 99517816152213) (lf 864790091213045812) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843415) (lf 7231817308207136849932) (lf 1843415) (lf 1843415)) (lf 3309887)) (node (node (lf 53328528793625) (lf 1035930175722176536) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575607) (lf 1008906378800791606) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 6272613643467817746454) (lf 6913040483) (lf 6913040483)) (lf 3539315)))) (node (node (node (node (lf 286731) (lf 102263909990424) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 116554944118808) (lf 2886000675) (lf 2886000675)) (node (lf 12953452704) (lf 1080966172667314234) (lf 12953452704) (lf 12953452704)) (node (lf 16040911047) (lf 7674701301061115166742) (lf 16040911047) (lf 16040911047))) (node (node (lf 11275411590) (lf 94567328710700) (lf 11275411590) (lf 11275411590)) (node (lf 2751766537) (lf 6862999535715749363752) (lf 2751766537) (lf 2751766537)) (node (lf 129206375243971) (lf 5682227753418909384712) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507191877809) (lf 7674737337554715590692) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 126452897726536) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 819749696892747820) (lf 16040452267) (lf 16040452267)) (node (lf 131956429430988) (lf 7674611221371986198536) (lf 131956429430988) (lf 131956429430988)) (lf 3391773)) (node (node (lf 120409073868947) (lf 954855485616750616) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691421737) (lf 981883681524891700) (lf 3691421737) (lf 3691421737)) (node (lf 1794205) (lf 7674728317161321299980) (lf 1794205) (lf 1794205)) (lf 3342667))) (node (node (node (lf 1597579) (lf 9060515864) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 6641584557038233780252) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 8855401031261475225664) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 7231844337501482516506) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 981883683873701940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 7822239234749645635624) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027432133) (lf 6493920521460625080328) (lf 14027432133) (lf 14027432133)) (node (lf 1818814) (lf 7674755353052736733222) (lf 1818814) (lf 1818814))) (node (node (lf 99516339626117) (lf 1008922873824018516) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030849705) (lf 8855392013067104190508) (lf 132503030849705) (lf 132503030849705)) (node (lf 186922681647124) (lf 8191264170624869285896) (lf 186922681647124) (lf 186922681647124)) (lf 3260711)) (node (node (lf 10805813403) (lf 837768490630152216) (lf 10805813403) (lf 10805813403)) (node (lf 34638576050203) (lf 864791188845625398) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 7305604288900155785236) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 1035913683047514123) (lf 10000343173) (lf 10000343173)) (node (lf 810742502202318980) (lf 8855247889082935050268) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 56630151028807) (lf 116554944118856) (lf 56630151028807) (lf 56630151028807)) (node (lf 925773) (lf 8781559990880253329434) (lf 925773) (lf 925773))) (node (node (lf 647215) (lf 100064618643510) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 8043645199630836695080) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 8191029983444245594120) (lf 14027448523) (lf 14027448523)) (node (lf 3260681) (lf 7453367408067613327408) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279848181766) (lf 119856096378970) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550840499) (lf 8486322028001467220020) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419007622332438) (lf 8781316788803793485836) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211577)) (node (node (lf 6375858207) (lf 963870381587218456) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244511) (lf 8633995060882726027318) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556703776) (lf 7453367392674450538516) (lf 193520556703776) (lf 193520556703776)) (lf 3457383))) (node (node (node (lf 1368199) (lf 954855489039663144) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 8855392004271011168284) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 1080992560946430024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192090831) (lf 8781559994178788212768) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214731785) (lf 105562176782400) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 8855355982071061905448) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 6493992579054663139336) (lf 62127843434569) (lf 62127843434569)) (node (lf 3195157) (lf 7674755370644922777670) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 1080990361923141643) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148048020) (lf 963869282075738164) (lf 12148048020) (lf 12148048020)) (node (lf 52232909840411) (lf 6125039685380314759180) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 53328528777233) (lf 918839882200645656) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819325111) (lf 1080963973644058678) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 7674566193072293806102) (lf 15772475619) (lf 15772475619)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 9060286488) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 117654455762968) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 981890277923422272) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 8191237156723686408214) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 352267) (lf 963864887586111532) (lf 352267) (lf 352267)) (node (lf 11342766245) (lf 7822230227550390878248) (lf 11342766245) (lf 11342766245)) (node (lf 8043708269824413548682) (lf 6272523563778688778248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 8781559996377811468324) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 963882479772155980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 7527136367765052981292) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 7674638242969750470664) (lf 5704933395) (lf 5704933395)) (lf 3211553)) (node (node (lf 8043618171440365453450) (lf 92365687947288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3691323417) (lf 8634085131775761973300) (lf 3691323417) (lf 3691323417)) (node (lf 1745101) (lf 8191264172823892541452) (lf 1745101) (lf 1745101)) (lf 3342673))) (node (node (node (lf 7158066364012550996100) (lf 131950455947288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552483) (lf 7527028272577902870556) (lf 95119098552483) (lf 95119098552483)) (node (lf 46734412161093) (lf 8855446067257749012544) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411765419) (lf 6493992588950267789338) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 918820095354028164) (lf 98965375451188) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 90068884532266470469812234) (lf 819747497869492264) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 936861435992506508) (lf 7674512142180183867400) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3187075) (lf 7453277332776530870314) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 1035944469373550603) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132504104607917) (lf 1008900881242652716) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916741) (lf 5682263784414951669772) (lf 14295916741) (lf 14295916741)) (lf 3195179)) (node (node (lf 10537312397) (lf 954862082686615576) (lf 10537312397) (lf 10537312397)) (node (lf 1414164371814563866) (lf 8486367065097252634678) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321423) (lf 6125039689778361270292) (lf 15101321423) (lf 15101321423)) (lf 3244383))) (node (node (node (lf 11074117765) (lf 810740300963545128) (lf 11074117765) (lf 11074117765)) (node (lf 56628540153895) (lf 8633895967397272535068) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687883331) (lf 1053959967663112264) (lf 56630687883331) (lf 56630687883331)) (node (lf 630829) (lf 7453250305681208459296) (lf 630829) (lf 630829))) (node (node (lf 1695883) (lf 1053942377691824182) (lf 1695883) (lf 1695883)) (node (lf 3020251149) (lf 8855301938875533361192) (lf 3020251149) (lf 3020251149)) (node (lf 13893198023) (lf 7305604282303086018568) (lf 13893198023) (lf 13893198023)) (node (lf 3195149) (lf 7674755358550294872112) (lf 3195149) (lf 3195149))) (node (node (lf 118209782210711) (lf 1080983766665396314) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 8264979113515059462196) (lf 12282388643) (lf 12282388643)) (node (lf 14967038151) (lf 6272568601973985820684) (lf 14967038151) (lf 14967038151)) (lf 3359035)) (node (node (lf 14966595743) (lf 1035927976698888216) (lf 14966595743) (lf 14966595743)) (node (lf 11732417495893935570990) (lf 8634031089679745056822) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15101321425) (lf 7674737328758622568468) (lf 15101321425) (lf 15101321425)) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 981877087072370728) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 6641602578033813061672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120437257) (lf 1035940071327170636) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194319) (lf 7453232293481722200100) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 1080969472745799744) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 8855392010868080934952) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 7674584199774221926408) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211543) (lf 8191291228506517274698) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 819740897712504856) (lf 1269787) (lf 1269787)) (node (lf 3691307031) (lf 1035926877187407924) (lf 3691307031) (lf 3691307031)) (node (lf 1558295504352788506) (lf 7453205258689818394636) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227975)) (node (node (lf 87046200935750735069642768) (lf 1008911876090232856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819292319) (lf 864793387868880954) (lf 12819292319) (lf 12819292319)) (node (lf 15772442787) (lf 7231862349700968775702) (lf 15772442787) (lf 15772442787)) (lf 119856096296967)))) (node (node (node (node (lf 1204357) (lf 116557292929048) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 123152013983768) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1053947873035092032) (lf 14161584323) (lf 14161584323)) (node (lf 1974503) (lf 7674755344256643710998) (lf 1974503) (lf 1974503))) (node (node (lf 1400971) (lf 1053936880133685292) (lf 1400971) (lf 1400971)) (node (lf 97318121808009) (lf 810740298614734888) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478159274122) (lf 7453115184498247565320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 7305766428382346068006) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 112159514984524) (lf 46731190542357) (lf 46731190542357)) (node (lf 91880723694654925561987088) (lf 981879282807144492) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916691) (lf 7305793433487435923464) (lf 14295916691) (lf 14295916691)) (lf 3178789)) (node (node (lf 18143888236557) (lf 810742494416699416) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362412057) (lf 1080962874132430900) (lf 4362412057) (lf 4362412057)) (node (lf 1826911) (lf 7231799298206673846292) (lf 1826911) (lf 1826911)) (lf 3473749))) (node (node (node (lf 2483101701) (lf 810733704162213916) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 774704902646890524) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561924366530) (lf 8855491103254022799424) (lf 116561924366530) (lf 116561924366530)) (node (lf 130857655943338) (lf 7453250302382673575962) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 139275) (lf 1080962875676033076) (lf 139275) (lf 139275)) (node (lf 129205167022243) (lf 7084387486198430908456) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 6124994647185017716744) (lf 6376005711) (lf 6376005711)) (node (lf 3252619) (lf 7453376411968333201450) (lf 3252619) (lf 3252619))) (node (node (lf 954862087519248516) (lf 1080980468130512980) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1080969475564880044) (lf 8855491092258906521644) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295802005) (lf 6272559594774731063308) (lf 14295802005) (lf 14295802005)) (lf 3326251)) (node (node (lf 2214846487) (lf 98962757812248) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 981884780365283382) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070879) (lf 7453205263087864905748) (lf 14967070879) (lf 14967070879)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 837761898996252712) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 864776897073512476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 1080983764853276744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856897103) (lf 7453367399271520305184) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433759) (lf 102263910334522) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 1008898681950765096) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 7231844327605877866504) (lf 16040714439) (lf 16040714439)) (node (lf 3162383) (lf 7674728344649111994430) (lf 3162383) (lf 3162383))) (node (node (lf 963870386419851398) (lf 126452897726564) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3557187621) (lf 7527136372163099492404) (lf 3557187621) (lf 3557187621)) (node (lf 122609976533143) (lf 7674521151578461880332) (lf 122609976533143) (lf 122609976533143)) (lf 3162431)) (node (node (lf 12819095703) (lf 918836583665713176) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405495) (lf 8855401025763917086774) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843361) (lf 5903651740395191353366) (lf 1843361) (lf 1843361)) (lf 3359091))) (node (node (node (lf 79790579942186610048679940) (lf 92368305684520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 7527046293573482151976) (lf 26940786663461) (lf 26940786663461)) (node (lf 1477224663142137864) (lf 1008922871475208276) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040943791) (lf 7231916400593078714404) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 117656804573256) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 8855446054063609479208) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 7231871349203642138632) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3326231)) (node (node (lf 32437673615379) (lf 1080949679992307736) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015642841239) (lf 8855355988668131672116) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 7453232280287582666764) (lf 122610245066955) (lf 122610245066955)) (lf 3408201)) (node (node (lf 105563922088092) (lf 1080969471201902616) (lf 105563922088092) (lf 105563922088092)) (node (lf 4362592289) (lf 1008908577555415098) (lf 4362592289) (lf 4362592289)) (node (lf 56631493189671) (lf 7305658333195195957270) (lf 56631493189671) (lf 56631493189671)) (lf 92368036757528))))) (node (node (node (node (node (lf 286725) (lf 98965375057944) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 131948912115736) (lf 1335331) (lf 1335331)) (node (lf 106115624206496) (lf 8855392020763685584954) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911075) (lf 7453277321781414592534) (lf 16040911075) (lf 16040911075))) (node (node (lf 92368171745412) (lf 1080956278874701864) (lf 92368171745412) (lf 92368171745412)) (node (lf 2751782921) (lf 8633850937998068514856) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385855918090) (lf 1080992560946430052) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856716849) (lf 7453367401470543560740) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 123154631229512) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 8855247897879028072492) (lf 16040468655) (lf 16040468655)) (node (lf 131955422773452) (lf 6494019600652427411464) (lf 131955422773452) (lf 131955422773452)) (lf 3293467)) (node (node (lf 85232590957989897410068490) (lf 864783491727163416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 100617260679318) (lf 8043744285419708792884) (lf 100617260679318) (lf 100617260679318)) (node (lf 1843419) (lf 7674638245168773726220) (lf 1843419) (lf 1843419)) (lf 3244363))) (node (node (node (lf 1597575) (lf 119856096296984) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 1080990361923141656) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161633475) (lf 954868680830386240) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 6051252716781923729434) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 954862086109429812) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 7084369471799921393704) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 6051198663690790535176) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040845503) (lf 7674728331454972461094) (lf 16040845503) (lf 16040845503))) (node (node (lf 83418980840614172431630340) (lf 1080976070084001868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751783085) (lf 8633995055385167888428) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 7674737322161552801800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162407)) (node (node (lf 1279038238836817932) (lf 94564711235608) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1405158271601672216) (lf 837769592960401462) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 53332690001951) (lf 6125012668180596998164) (lf 53332690001951) (lf 53332690001951)) (lf 3490135))) (node (node (node (lf 2483200005) (lf 981870490002604060) (lf 2483200005) (lf 2483200005)) (node (lf 774711505958748292) (lf 810733699665920028) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 116561924366468) (lf 1035940071326974024) (lf 116561924366468) (lf 116561924366468)) (node (lf 876621) (lf 7453376403172240179226) (lf 876621) (lf 876621))) (node (node (lf 385031) (lf 963870384875814966) (lf 385031) (lf 385031)) (node (lf 8633913991695749628042) (lf 8855274917277769089064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 7305586267904576503816) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 8781559999676346351658) (lf 3178761) (lf 3178761))) (node (node (lf 84022336846697872777953286) (lf 1035945571099918422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 7896026217641687826484) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 7453151215494289850380) (lf 52232641372183) (lf 52232641372183)) (lf 3309873)) (node (node (lf 6375596059) (lf 100060390408216) (lf 6375596059) (lf 6375596059)) (node (lf 855786745484361882) (lf 1080963973643829302) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332689952801) (lf 7453277320681902964756) (lf 53332689952801) (lf 53332689952801)) (lf 3391845))) (node (node (node (lf 581639) (lf 92363808899083) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 1053928081825792028) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177349128326) (lf 126450683117640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503516619794991923246) (lf 8781541979780278698016) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731789) (lf 954868683179196480) (lf 2214731789) (lf 2214731789)) (node (lf 95119165653132) (lf 7822338313941447966760) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750412365) (lf 8781370829800298774536) (lf 53331750412365) (lf 53331750412365)) (node (lf 3326223) (lf 7674737355146901635140) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768329) (lf 131950724382820) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148162724) (lf 8633941016587685855284) (lf 12148162724) (lf 12148162724)) (node (lf 1843413) (lf 7305604284502109274124) (lf 1843413) (lf 1843413)) (lf 3350935)) (node (node (lf 35736342732825) (lf 1053944574500093976) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 8855446061760190873654) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 7231844335302459260950) (lf 7181475939) (lf 7181475939)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 105557411430407) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 1053958868151468056) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 918839882200711232) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 7305793441184017317910) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 918828891312324652) (lf 1138699) (lf 1138699)) (node (lf 3288670217) (lf 7084360464600666636328) (lf 3288670217) (lf 3288670217)) (node (lf 129207314784459) (lf 5903588682303826657288) (lf 129207314784459) (lf 129207314784459)) (node (lf 16174948529) (lf 8191246171619522560036) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161207443) (lf 128651921014856) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 837764093523214380) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 7231916385199915925512) (lf 1728595) (lf 1728595)) (lf 3440925)) (node (node (lf 6862900449933387776138) (lf 963862685005709336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3691421721) (lf 8634058110177997701172) (lf 3691421721) (lf 3691421721)) (node (lf 1843413) (lf 7453376395475658784780) (lf 1843413) (lf 1843413)) (lf 3178833))) (node (node (node (lf 1335443) (lf 9328951320) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 6715371533333206204444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530236715075) (lf 981890278594658368) (lf 55530236715075) (lf 55530236715075)) (node (lf 58830516477995) (lf 7305631313796454940698) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017453136196747268) (lf 1008905281637974068) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 7896026211044618059816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 7231790284410349322248) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973728446) (lf 8191264187117543702566) (lf 15973728446) (lf 15973728446))) (node (node (lf 117110136348821) (lf 1008922874092453972) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607919) (lf 981879283478380588) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531270608053633044) (lf 8781559980984648679432) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309863)) (node (node (lf 88521223348365) (lf 864790088797028376) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 7822284278442500816950) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393488019486) (lf 7453178241490100633620) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 1053928084040663068) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 819740898920677404) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 1053958868151468104) (lf 56630687899719) (lf 56630687899719)) (node (lf 925741) (lf 7453223284083444187168) (lf 925741) (lf 925741))) (node (node (lf 81605370723245044590002182) (lf 100064887078966) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703019) (lf 8265006128515753967656) (lf 3288703019) (lf 3288703019)) (node (lf 14027448519) (lf 8781325793804024987656) (lf 14027448519) (lf 14027448519)) (node (lf 3293449) (lf 7674728336952530599984) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 1035947767908483083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 8855256909476329340980) (lf 12148170915) (lf 12148170915)) (node (lf 14967038163) (lf 5682272791614206427148) (lf 14967038163) (lf 14967038163)) (lf 3227961)) (node (node (lf 10805829787) (lf 981884780365135896) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211743) (lf 8855355989767643299894) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843423) (lf 7674728321559367811092) (lf 1843423) (lf 1843423)) (lf 3162479))) (node (node (node (lf 1630343) (lf 954855489308098600) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 1008892085149630492) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 8486457149184428113996) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090799) (lf 8191291205416773091360) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473609) (lf 105562445217856) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 8265096200508301541416) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192783) (lf 7231862342004387381256) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227925) (lf 8191264204709729747014) (lf 3227925) (lf 3227925))) (node (node (lf 2214797333) (lf 1080992562758418538) (lf 2214797333) (lf 2214797333)) (node (lf 1499191) (lf 981883680853655604) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 6272613637970259607564) (lf 50033349713947) (lf 50033349713947)) (lf 3457347)) (node (node (lf 53330676293661) (lf 954868679756480536) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 8634112154473037873206) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 8191075027137100775446) (lf 15504007363) (lf 15504007363)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328721944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1080981565829988376) (lf 11476983971) (lf 11476983971)) (node (lf 97322144410151951708749891) (lf 1008911876090298432) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 127008828350631) (lf 8781532967083465801750) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 614411) (lf 981879286095626284) (lf 614411) (lf 614411)) (node (lf 97318121824393) (lf 7896017203845363302440) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 6493884492663606050824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1666396739890462770) (lf 7453250308979743342630) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 981896878281670732) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 864785693166534700) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107619411) (lf 7231979435594699227144) (lf 6107619411) (lf 6107619411)) (lf 3244321)) (node (node (lf 8043618172539877081226) (lf 1035920280117379096) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362510377) (lf 8855446060660679245876) (lf 4362510377) (lf 4362510377)) (node (lf 1745053) (lf 8781559983183671934988) (lf 1745053) (lf 1745053)) (lf 3375445))) (node (node (node (lf 1089541) (lf 756690508633669660) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 8264898035527627112476) (lf 99517145063587) (lf 99517145063587)) (node (lf 55530505183301) (lf 1035933474257403968) (lf 55530505183301) (lf 55530505183301)) (node (lf 129207851638955) (lf 7453223280784909303834) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 918828891447050372) (lf 1035926879402246196) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90068884532267569981440010) (lf 8486322021404397453352) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8191020976244990836744) (lf 1695823) (lf 1695823)) (node (lf 3195139) (lf 7453340383171314171946) (lf 3195139) (lf 3195139))) (node (node (lf 954862087519248530) (lf 1035944471856726100) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132504104607913) (lf 8855446056262632734764) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916693) (lf 5903624713299868942348) (lf 14295916693) (lf 14295916693)) (lf 3244331)) (node (node (lf 720662262378037388) (lf 963869282075574296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414162721943142426) (lf 8633941017687197483062) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321375) (lf 6272613642368306118676) (lf 15101321375) (lf 15101321375)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 810740301231980584) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137507) (lf 8855256896282189807644) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687948871) (lf 1080981565829988424) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 7453277327278972731424) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 1080963975187660854) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 918826688061177896) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 7453178234893030866952) (lf 14966972619) (lf 14966972619)) (node (lf 3244301) (lf 8191264192615101841456) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 123154362826848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388627) (lf 8633913994989921583156) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 6493929530858903093260) (lf 14967038103) (lf 14967038103)) (lf 3440955)) (node (node (lf 10671579287) (lf 1053942375476805656) (lf 10671579287) (lf 10671579287)) (node (lf 11732417495893935505438) (lf 8855392018564662329398) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321377) (lf 7674755343157132083220) (lf 15101321377) (lf 15101321377)) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 1008898684568207400) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707362447494) (lf 6715389554328785485864) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1477224663142154308) (lf 1053954470105088076) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175194287) (lf 7674593222366639472676) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436219409) (lf 112159246352456) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 8855419032465845207080) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 8191093033839028895752) (lf 62128917192777) (lf 62128917192777)) (lf 3227927)) (node (node (lf 32437673631771) (lf 864776894657298456) (lf 32437673631771) (lf 32437673631771)) (node (lf 7986405415) (lf 1080962874132201524) (lf 7986405415) (lf 7986405415)) (node (lf 14967070931) (lf 7674566187574735667212) (lf 14967070931) (lf 14967070931)) (lf 3260743)) (node (node (lf 87046201075363972919820304) (lf 105559827677208) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7084410014100092207262) (lf 8265006138411358617658) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1053968771877191842) (lf 7453223278585886048278) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 126452897726475)))) (node (node (node (node (lf 1335429) (lf 116557561364504) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1080987063388209176) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 1080969471201968192) (lf 15235326147) (lf 15235326147)) (node (lf 16175128745) (lf 8191264178321450680342) (lf 16175128745) (lf 16175128745))) (node (node (lf 1663115) (lf 1080958477897957420) (lf 1663115) (lf 1663115)) (node (lf 11879653541) (lf 8486313014205142695976) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 7674476113383164837896) (lf 1679437) (lf 1679437)) (node (lf 15168323762) (lf 7453340380972290916390) (lf 15168323762) (lf 15168323762))) (node (node (lf 46732801155093) (lf 1035940071326973963) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645491191848) (lf 94564711465004) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14698602707) (lf 7453367386077380771848) (lf 14698602707) (lf 14698602707)) (lf 3195173)) (node (node (lf 15944730714125) (lf 819749693805658136) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511056562061215858712) (lf 8855473082258443518004) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 53332690034775) (lf 7305586274501646270484) (lf 53332690034775) (lf 53332690034775)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 85771235688476) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 774704904525938716) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284410613892) (lf 954875276826345544) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 129207784521898) (lf 7453277323980437848090) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 253969) (lf 864791193073483830) (lf 253969) (lf 253969)) (node (lf 6862972516324592599178) (lf 837761894499958824) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 6272568599774962565128) (lf 7449747535) (lf 7449747535)) (node (lf 3293443) (lf 7674737340853250474026) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 981902375839809622) (lf 1237015) (lf 1237015)) (node (lf 1080969475564880040) (lf 7084369478396991160372) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1761367) (lf 6493920523659648335884) (lf 1761367) (lf 1761367)) (lf 3178801)) (node (node (lf 4228128799) (lf 1053941275965161496) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454634) (lf 1008906378532159542) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967038159) (lf 7674566191972782178324) (lf 14967038159) (lf 14967038159)) (lf 3408225))) (node (node (node (lf 1105927) (lf 864783496492089384) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 8855301932278463594524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 123152013983816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503521126143666995278) (lf 7674728328156437577760) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1695903) (lf 1035930175722176523) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 92365688209448) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 7305631303900850290696) (lf 16040845519) (lf 16040845519)) (node (lf 3211535) (lf 7453376422963449479230) (lf 3211535) (lf 3211535))) (node (node (lf 7896026205551422750854) (lf 126450683117579) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187605) (lf 7822284277342989189172) (lf 3557187605) (lf 3557187605)) (node (lf 999917328870719638) (lf 6051225687487578062860) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211583)) (node (node (lf 14966579351) (lf 954865381221548056) (lf 14966579351) (lf 14966579351)) (node (lf 12953575611) (lf 981884781036519478) (lf 12953575611) (lf 12953575611)) (node (lf 15101206689) (lf 6051225692985136201750) (lf 15101206689) (lf 15101206689)) (lf 3424627))) (node (node (node (lf 79791760533807327459983364) (lf 1035920282332479528) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782949) (lf 7822194198753371848744) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 8855446078252865290324) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7453277329477995986980) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 117657073008712) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 1080956277062664232) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 7305658325498614562824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3162395)) (node (node (lf 50031738740763) (lf 774711497837576216) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 8265096207105371308084) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 7231889365801174908940) (lf 122610245066907) (lf 122610245066907)) (lf 3424585)) (node (node (lf 123156108132508) (lf 112155286896664) (lf 123156108132508) (lf 123156108132508)) (node (lf 35738356162593) (lf 102261292859450) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 7453232285785140805654) (lf 61029808136231) (lf 61029808136231)) (lf 92368305192984))))) (node (node (node (node (node (lf 548869) (lf 100064618266648) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 112156897542168) (lf 2617548835) (lf 2617548835)) (node (lf 12953567408) (lf 1008908577824047162) (lf 12953567408) (lf 12953567408)) (node (lf 15504007367) (lf 7231979443291280621590) (lf 15504007367) (lf 15504007367))) (node (node (lf 9195012228) (lf 819749699509993516) (lf 9195012228) (lf 9195012228)) (node (lf 3288670245) (lf 8855211866882985787432) (lf 3288670245) (lf 3288670245)) (node (lf 99740291233317385788735498) (lf 5460866824533992112136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194321) (lf 7674728330355460833316) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161191059) (lf 9060515912) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 819749695013699628) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670284) (lf 7231889363602151653384) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3326235)) (node (node (lf 102814874558611) (lf 92363808899096) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465886920854) (lf 963869283015376948) (lf 104465886920854) (lf 104465886920854)) (node (lf 1794261) (lf 7453340366678639755276) (lf 1794261) (lf 1794261)) (lf 3260747))) (node (node (node (lf 1204363) (lf 123154362794008) (lf 1204363) (lf 1204363)) (node (lf 55528894308389) (lf 1080992560946429976) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235375299) (lf 8855392024062220468288) (lf 15235375299) (lf 15235375299)) (node (lf 7449960523) (lf 6125039693076896153626) (lf 7449960523) (lf 7449960523))) (node (node (lf 80999653353768227677749252) (lf 954862086377865268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 819747495990444072) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 6124985639985762959368) (lf 114912724082885) (lf 114912724082885)) (node (lf 1949918) (lf 7453376409769309945894) (lf 1949918) (lf 1949918))) (node (node (lf 99516339626131) (lf 963886877818667092) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 8855355984270085161004) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 8781541966586139164680) (lf 1744981) (lf 1744981)) (lf 3211559)) (node (node (lf 1279039888305586188) (lf 1080958476085461016) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1531963) (lf 8633913996089433210934) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 6272586620770541846548) (lf 52232909938767) (lf 52232909938767)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 1008892087766876188) (lf 4630683653) (lf 4630683653)) (node (lf 810740302977712260) (lf 810733701544968220) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1630279) (lf 1053954470104891464) (lf 1630279) (lf 1630279)) (node (lf 876589) (lf 7674755346455666966554) (lf 876589) (lf 876589))) (node (node (lf 385055) (lf 981884783385329718) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 864783492264230952) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 7453160220494521352200) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 7453340386469849055280) (lf 3211529) (lf 3211529))) (node (node (lf 84023517438318590189256710) (lf 1080981567373705302) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405331) (lf 8264961099116549947444) (lf 3691405331) (lf 3691405331)) (node (lf 12618104422856248672326) (lf 7674512144379207122956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3522869)) (node (node (lf 4228112407) (lf 918834384642424856) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 7822338321638029361206) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 7453340371076686266388) (lf 193520556818512) (lf 193520556818512)) (lf 3457381))) (node (node (node (lf 1122439) (lf 92368305455144) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 1080949679992668188) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 128649974808648) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192090855) (lf 7674755349754201849888) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473613) (lf 963875882433953856) (lf 3288473613) (lf 3288473613)) (node (lf 96768634421388) (lf 8043699242826365239336) (lf 96768634421388) (lf 96768634421388)) (node (lf 62127843434573) (lf 6125057697579801018376) (lf 62127843434573) (lf 62127843434573)) (node (lf 3522835) (lf 7674755369545411149892) (lf 3522835) (lf 3522835))) (node (node (lf 2214797335) (lf 1053968763756265483) (lf 2214797335) (lf 2214797335)) (node (lf 12148162708) (lf 8855301945472603127860) (lf 12148162708) (lf 12148162708)) (node (lf 15034138836) (lf 7453178237092054122508) (lf 15034138836) (lf 15034138836)) (lf 3375425)) (node (node (lf 53328528777241) (lf 1080966172666970136) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 1035927976699265078) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 7305631311597431685142) (lf 7181492323) (lf 7181492323)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 105562176487448) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1080980466318344216) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 954868679756546112) (lf 4765294659) (lf 4765294659)) (node (lf 15503777959) (lf 7453367393773962166294) (lf 15503777959) (lf 15503777959))) (node (node (lf 106507) (lf 954857688331354156) (lf 106507) (lf 106507)) (node (lf 97318121824421) (lf 810740296735686696) (lf 97318121824421) (lf 97318121824421)) (node (lf 129206509461699) (lf 6051162634893771505672) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507124760752) (lf 7674755351953225105444) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013756563) (lf 128652189450312) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 837764095402262572) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 7305703361494888349704) (lf 5839167571) (lf 5839167571)) (lf 3522845)) (node (node (lf 8043492070650799079562) (lf 981877083783626776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362526761) (lf 8855419039062914973748) (lf 4362526761) (lf 4362526761)) (node (lf 1843405) (lf 7674737324360576057356) (lf 1843405) (lf 1843405)) (lf 3211601))) (node (node (node (lf 1597587) (lf 126452897726488) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 7084306414808068325404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412128323) (lf 8855419045659984740416) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407411962059) (lf 7453205266386399789082) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552835717) (lf 1008905281906409524) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 8043600163634562908200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027432077) (lf 7305577260705321746440) (lf 14027432077) (lf 14027432077)) (node (lf 15973728446) (lf 8781559997477323096102) (lf 15973728446) (lf 15973728446))) (node (node (lf 117110136283269) (lf 116557561495636) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751766697) (lf 8634058105779951190060) (lf 106114751766697) (lf 106114751766697)) (node (lf 186922681532436) (lf 8781587002582412951560) (lf 186922681532436) (lf 186922681532436)) (lf 3326247)) (node (node (lf 10805813397) (lf 98960878764056) (lf 10805813397) (lf 10805813397)) (node (lf 1414164371814629418) (lf 7896071254737473241142) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321435) (lf 7674539170375017906196) (lf 15101321435) (lf 15101321435)) (lf 3162463))) (node (node (node (lf 13221568645) (lf 1080949681536499740) (lf 13221568645) (lf 13221568645)) (node (lf 56627600613411) (lf 7822239228152575868956) (lf 56627600613411) (lf 56627600613411)) (node (lf 47834057990211) (lf 1080980466318344264) (lf 47834057990211) (lf 47834057990211)) (node (lf 827469) (lf 7305658338692754096160) (lf 827469) (lf 827469))) (node (node (lf 1302667) (lf 1035927978913873974) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 864783494143279144) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 5903651732698609958920) (lf 14966989007) (lf 14966989007)) (node (lf 3326217) (lf 7453376415266868084784) (lf 3326217) (lf 3326217))) (node (node (lf 100615985488019) (lf 1035947770391609434) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 7084387492795500675124) (lf 12148170899) (lf 12148170899)) (node (lf 14430134471) (lf 5903633720499123699724) (lf 14430134471) (lf 14430134471)) (lf 3277113)) (node (node (lf 10805829783) (lf 1008906378532012056) (lf 10805829783) (lf 10805829783)) (node (lf 34638576148511) (lf 8265096208204882935862) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321425) (lf 8191237155624174780436) (lf 15101321425) (lf 15101321425)) (lf 3244399))) (node (node (node (lf 1122313) (lf 963862688294420520) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 8855446047466539712540) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 8043744298613848326220) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 6494001601647080685604) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957257) (lf 1035933476472012864) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 954855486690852904) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 7305649318299359805448) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293461) (lf 8191291226307494019142) (lf 3293461) (lf 3293461))) (node (node (lf 1677893641) (lf 756690501989793816) (lf 1677893641) (lf 1677893641)) (node (lf 4228309031) (lf 1008905279020531764) (lf 4228309031) (lf 4228309031)) (node (lf 1558297154224275530) (lf 7231844329804901122060) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162439)) (node (node (lf 53330676293657) (lf 963875879145439256) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 8855473083357955145782) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 6272631657866327261206) (lf 15504007331) (lf 15504007331)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 112159246352408) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 119853479051288) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 105559827742784) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 7453376400973216923670) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 94567328940076) (lf 1155211) (lf 1155211)) (node (lf 11879653543) (lf 8043591156435308150824) (lf 11879653543) (lf 11879653543)) (node (lf 8634058124478226456714) (lf 7231754255613330292744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859795) (lf 7231916401692590342182) (lf 1859795) (lf 1859795))) (node (node (lf 15944596496403) (lf 1008918476045942860) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695672361) (lf 8855301941074556616748) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586627) (lf 7453340364479616499720) (lf 6107586627) (lf 6107586627)) (lf 3277089)) (node (node (lf 1286173) (lf 1053934678895296536) (lf 1286173) (lf 1286173)) (node (lf 4362510361) (lf 1035926877187637300) (lf 4362510361) (lf 4362510361)) (node (lf 1679517) (lf 5682272796012252938260) (lf 1679517) (lf 1679517)) (lf 3391829))) (node (node (node (lf 872488965) (lf 774704907143184412) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 8633832917002489233436) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 1080969471202197568) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857656139978) (lf 7453232287984164061210) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 918828892453707914) (lf 1053941277911760948) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 129204361732267) (lf 8633895973994342301736) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 5682272789415183171592) (lf 5436465227) (lf 5436465227)) (node (lf 3219847) (lf 7453367404769078444074) (lf 3219847) (lf 3219847))) (node (node (lf 954862087049461892) (lf 1053958870366240852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864788446912544936) (lf 1053936877919043628) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1745093) (lf 6051198665889813790732) (lf 1745093) (lf 1745093)) (lf 3260715)) (node (node (lf 1302559) (lf 981883680853491736) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 8855301946572114755638) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070935) (lf 7231844334202947633172) (lf 14967070935) (lf 14967070935)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 819747500218302504) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 837755297430192156) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 119853479051336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929895) (lf 7453340377673756033056) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 1080963975456096310) (lf 1433735) (lf 1433735)) (node (lf 3288702989) (lf 954855485617012776) (lf 3288702989) (lf 3288702989)) (node (lf 16040714443) (lf 7674539163777948139528) (lf 16040714443) (lf 16040714443)) (node (lf 3260685) (lf 8781560002974881234992) (lf 3260685) (lf 3260685))) (node (node (lf 963857191810515078) (lf 1035951068658057312) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6863008549520194945170) (lf 8855274923874838855732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036119) (lf 7231799293808627335180) (lf 14430036119) (lf 14430036119)) (lf 3506491)) (node (node (lf 12819095707) (lf 1080963973643681816) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 963870382527004726) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025113761) (lf 8191264177221939052564) (lf 123710025113761) (lf 123710025113761)) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 1008898684836642856) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 7084324435803647606824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477220814650114056) (lf 1080976068271964236) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040943847) (lf 8191102056431446442020) (lf 16040943847) (lf 16040943847))) (node (node (lf 1204243) (lf 112159514787912) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 1008898682219397160) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 6272640657369000624136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277079)) (node (node (lf 32437539397651) (lf 85768618082328) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307581975) (lf 918833286741590068) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070923) (lf 7453223273088327909388) (lf 14967070923) (lf 14967070923)) (lf 3293511)) (node (node (lf 87046201075363972919787536) (lf 1035933474257109016) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1581121) (lf 8855301948771138011194) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 6494001593950499291158) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85770966892568)))) (node (node (node (node (lf 1597573) (lf 117656804573208) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 126450683117592) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 918839883811356736) (lf 13624729795) (lf 13624729795)) (node (lf 1892521) (lf 8781559988681230073878) (lf 1892521) (lf 1892521))) (node (node (lf 1155085) (lf 819754097288069172) (lf 1155085) (lf 1155085)) (node (lf 11342749833) (lf 8633886966795087544360) (lf 11342749833) (lf 11342749833)) (node (lf 44535388921925) (lf 5534689829625983565832) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 7674701309857208188966) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 1035940073810214988) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 1053936877918814252) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 7674728314962298044424) (lf 14430134467) (lf 14430134467)) (lf 3227941)) (node (node (lf 18143888187405) (lf 864785690750451736) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405158271735988264) (lf 8855491096656953032756) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 53332690034767) (lf 7453160227091591118868) (lf 53332690034767) (lf 53332690034767)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 954848891969896476) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 8855211860285916020764) (lf 99517413499013) (lf 99517413499013)) (node (lf 112163408068740) (lf 963882476215304264) (lf 112163408068740) (lf 112163408068740)) (node (lf 1071985919098699946) (lf 7453340374375221149722) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385041) (lf 100064618414134) (lf 385041) (lf 385041)) (node (lf 8633859947400709554314) (lf 7527109343968265453608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 6493929528659879837704) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 8781541985277836836906) (lf 3318163) (lf 3318163))) (node (node (lf 30238650343447) (lf 1008923973335646294) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 819754093060210740) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 7010429357724455305228) (lf 52232641470535) (lf 52232641470535)) (lf 3211569)) (node (node (lf 6375612447) (lf 1080962874132037656) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454618) (lf 100062269603894) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967038111) (lf 7453223277486374420500) (lf 14967038111) (lf 14967038111)) (lf 3440993))) (node (node (node (lf 73735) (lf 864783491727163403) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 918820090991411228) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118211393151171) (lf 1035951066443415624) (lf 118211393151171) (lf 118211393151171)) (node (lf 110620845065368920025317422) (lf 8781532972581023940640) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695919) (lf 1080966174479351866) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 1035920280117641256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125297862) (lf 7453205256490795139080) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3244303) (lf 7674755366246876266558) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768341) (lf 126453166162020) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557072917) (lf 8043645206227906461748) (lf 3557072917) (lf 3557072917)) (node (lf 15101255893) (lf 6125012663782550487052) (lf 15101255893) (lf 15101255893)) (lf 3244351)) (node (node (lf 14966841503) (lf 963872580610506776) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 8634058111277509328950) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101206689) (lf 7453178242589612261398) (lf 15101206689) (lf 15101206689)) (lf 3473779))) (node (node (node (lf 79791760605864921497911300) (lf 1035920282600914984) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 7895981175048344272936) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 1080980466318475348) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 8191147092427720228900) (lf 16040911023) (lf 16040911023))) (node (node (lf 82814444134824463330082835) (lf 119855827861576) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 6715425585324827770924) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 7453232278088559411208) (lf 132505178595533) (lf 132505178595533)) (lf 3195163)) (node (node (lf 85231410240267290920763402) (lf 810740295393411096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 954862083760619572) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 7453250294686092181516) (lf 122610245001371) (lf 122610245001371)) (lf 3457353)) (node (node (lf 1008911880453079196) (lf 116553870278680) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362477601) (lf 1053944574500208698) (lf 4362477601) (lf 4362477601)) (node (lf 65427854647335) (lf 7674593214670058078230) (lf 65427854647335) (lf 65427854647335)) (lf 94567060045848))))))
set_option maxRecDepth 524288 in
private def p34536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22284ac4cd01c1424e26780e098df15146374fab9f5602aa044c2a1011142463468622810f01a4043508d81c2006404346df80be033402f86db0dbe1fa43f286c50dea01ec8468144a11f1a1427c508d84f20db4137508b81263f9a844c76f0d891afe02f80950d7e4172843c19703f540260359008a10b0b1c18d5015a02a07da829c41320a5420e002807a9f5f3ebc066508185e63dca83fc7710f071fac3c1507d81360bfc0704497813a125a83dc36f04c141e6142805f019a1b6c3f486c500fe0014823507782f21fe27d8c0cd1f62051a24dc09d093541d6035830101c141b60e1809120d941ce1b78f72a0e30fdc1eb506f86ee3dfa836c0fd20d70ddc7f35069858e0912833c2b5001e05fa832c0370155418e2e185aca0c33fa439a505d896e017c209905ca0bf017c82ec47108b1416682c80cca0b71e3427c4f779eee033282cc6df1fd201fa802c05f0076082480282b48dcb1b9406650578b8a16aa82ac05f02ca051a829c62b090d40ee067903aa0a33fa43c8504f87f60f5235dc05f0d754136164831aa0970b3415750498db60332823c24b04b541160b48f7ea05f40bc06650438d1a0cf2820c05f04fe00ec03d503f87560f4281ecfe90e8140ee25680b2a073105c231503782ca03ac14182ed1efd40d61fe8320a06706dc06d866307ae1a0c818c3f706793dfe02f8fc10f6e1cb412c800f000a3dfa7e0c05f0d9a1be47e04faf9f5e097a817c6e10ec31f4c3b0502d85ba40ae34683389f0b17140668f8503ed40a61fb9027858e0cda812c0fd0382024c1d5837702fe406c811cfb50e013e4e00a80cd1f261ad2810c7b70e71407e03481dd0aaa055a3bcc7650ef13eae7d580cca03b1b740664feb9fd607c280dc0fd02890ab61d582aca03314542ce85709ecf01ac7b3501781260ab280acfb50e29404e3e98736a0230abc807c0a7201b1ce43db86d8a0170b7419b50098c1e11a2803c09705ba3f5a802c739002a1edc35e5003860209ba7b3c3011ecd40067da87349fff1b8c06647978fda1e5a79bc34307611d4e3988f3706351b0e36187529ffb012477e4ffb89a203827fcc35f04593fde0258f009ed7033c7b54ff5855e3fce0668f930e653fc63f487309fdf082c2fe82609fdb1f943944feb8e2a3fa63f286c89fbb018c1418fdc9fcf01840668fb102993f9639e83209fc71fbc3a94fe18bbe08027efc7331f760c7a7eec03900f53f6e3f586d29fb33dbc18f4fd780a602c27eac09300c6082c7e482af0e4e3f4e3f587329f5f3ebc3944fd180c63f227d5c6db0fd21b42360c097009202c235fc779019a1b0437246b38e4a1cb435986bf0d8a1ddc7d547738dbe033235dc0cd0db61b7c35986bb0d8a1dcc7d5cfab00fd3f3e3f287729f9b1c947e44fcb8e5a1edc3bb4fc98416096a7e3c4130a8a11727e2c04b1df93f0e03080ed051a05a406686db0dbe1acc35d86c50dea3f0603d800302893efe0268f0a9f7b029c18d86d31f771fac39f4fb9813a132c0704fb79f6203327d6cfad01993ed63f286f49f6703c41ff8f709f631bd47d7c7e50dbd3eb63708f2f02891d1635f87449f57001c22c4fa986ce09227d3c097035a3daa7d2c7e90de11ade03086b69f47018401d80eb02ca3db603d80cd1eda1b127d0c7d30e053e7e1fb81f09ef73dec3924f9d838205127cdc3ff06353e663f487249f2f1fac37f476f8fd21dba7cac0cd0dfe3e4e3f586dc9f231c440f94f8f81260bac1ff80f11f113dde7bb86e29f1b018c14083ff04b207c439287e90e213e2e25a8f8983e23e1e0668f859eda1c420c8c09903211ade07e80cd0db61b7436f86b30d6e1aec38886ff0dea07cc0c0859d028d3e0e08081549f031bdc3e9872a9eff051403d8f7d8de23dee3f486c48dd71fac3754f798092021a791c09d1e453dde12c8f758d7e1cb2125c72d019a1afc3714243848600741254f73841609627b8c31b1edf033439e8f6d8fd21b6a7b5c05101613da6035830d1ecf08341374f6580d60c3410682709ec7013c7804195813206527b0c66f0d513d7e10b82190d393d760bc81a08a8f1a7c22685469eb70d241b34767842200ca361c6c30ecd3d661a583669eaf1e5c3f687bc9eab14442954f538a1e14aa3eec7dd0d291c3638687998fce1e623d3c7ef0f4d3d462b886950f521f9c3ee4f4f8a8e1e543d0c7ef0f413d3634e8f4b805a00bc2fa4f4986120af27a3c50f0a513d1600d802f08793d0e1df83c30136083c18482be8ab3156c2ac81129e7f163479f4f418b1e3cfe10181fd03a2101a79ec363020a04c2784c41f1e113cee04e84d3083e126a79cc7251e6f1fa439e4f3589b207742ad85c08eb71fa43ad4f3381ba07f2798c7751e5f1f4c37b4f2d88ca3cae303869c9e530d2c1b24f2781a6036401942118422084c34e4f2580da134c2314f2389aa126a790c1cf03f53c7e26e80e09e3b041c2924f1b899e3c660e985c09e2f12dc27d4f15839e07f23d7c7e90f5d3c4e08081329e23175c787c4cf0a113c36033829b01113c2e033829f01113c2604e84d3092517460e985d103f93bee04e84191df53c1e2668f0580da105c2324f03899a1422780c06701113bfe03384cd08c93bf603380869df7129c26584929df3133423147c5842a0af228dc7ed0f89146628c851b00653bde1a283c9075d3bd610a830704ed) (ReplayFast.packedGroup 6 0x38dc72881c307560ff487587eb0dfe1ccc15a8fd7001e4262875c75d07a943a60b581991f9b1cb40f847039f7602ac7e68702a1cf0bbc872c72900c60dbc85a8f72a1c703b47ee4fcd8416073c04982ef00d205540ad802d003600bc07b810b02023f3466a8dad01da0a0c01c90e121660abc1b382c70592092471a50e18396155472450b38416018c04987350e661f943f586b90d921ca436e801500fe3f2406684490bf212d42328e449f9b025c80781971f991c0e7dd80ab19fe38dc1d581c3039e0bbc034815502b603dc0808dc10e060a348594703807203b402f81cf01260fdc0fd8201032e05fc38087030fca1f4c364873705620c5403f85570bbe3a9c2388eaaa16700e407b801b0756070c076805f01260bbc81f819702fe1c0437f87e50fd61b2436e873f00fe033419084b50d0613ac8658eaaa07f025c7e6c0b30b1e07f27ddc0ab1f7638f47e68e98a05f01a40e781549f9b3acc17c809104160eac15a87330fd61d740e18fcd06de42cc81f4fcd80d2073c7e68155032e03dc8074fbb81560bbc7dd902f1c76024437a8e5301e20ff47bc8d7f0336021c86fc035009a39e413d82d51f7940be177809304161bd47bc902f1ace38bc16582af0e661fac39f82812189437607382cb0336435a86dc0f70202403c86cd0d9033606646a250d99ae606746dd50d781260eac15a87390f6e1b648078003014d431617790c4a1a70104116502f8416024c03182ef07560ad439a87e50e520dbc81750738e6a1f94394806305de41ca862c0f107fa0c6a861c2af0e661ce43f587b70e7e1b6418d80a707ee421a833c36f218540e616582c91aed403e04981c3075643140bf4fcd880e3c827ddc2ef1d2a38dc04981c307561bd472880f11ef235ec165819b05621ce43db86d90e0a43627bcc0691ef13e362e28eac8e5b024c38b87130fa61fac39b86ff20cd1bde7dd87328deb01a40e781550036021a371d00f056102ae7e680ab1d3a3b1c71f8eb51c120bb40e0820b0dc6395c07886f51b0e066c1b981671f191bd671f86e31cae03c410580fd0382024417683730502059c7c690c704160bb40318067055e3f5439a87330bf21f943f586f50dba051c066853d08aa12d42348edc8dc7082c07e81c101220bb403186e31b0e0b2c15787350fca1ca41b9902e8dc7082c176806306e60a047b9872b0fa61ca437b87e5028a1cd40b182af1b8e0b1c7d340ab815638f474c8eb31c0a02440e183ab05f2082c1bb82b50e661fac3ae83d881570bbc7fe90d7207238ec7018d7f0122070c07e83770156113e7df8e788157039c0318067040e09ec16a804104b21cb439287b70fd21b8c35e86d90df21cf406680150156053418f840d089e139c29e8ebb1df23b0281cc2ef0126082c86990391bbd4366053800302fd434e105809300c60bbc1bb90d906ee082c049806305de0eac86982b4a1b3359c16582af21a7434c39a50d785de3a5471b8dfd1af6024c0e183ab01fa0b2c15887390f6e1c140bf819d21ab3f146e050d38fca1ca481750d181261c5439a81f1055e431e0cb82c70d8143067d38daca0730eac15a87350fca1ca403182ef216240be1408f72a037070c031837720353c6e2eb8f1a9f9b40bc8608e3e89d303b404184fb055e1ccc3f586dd0e261cfc06681f3063e12d42e184e90d06142476f44fb81da01ec01e8ed90106025c16380b5093a12b476f84fb08e23b8476e806d09b2154c81c446b80c640e423586c50bf21fa47e650b78062092281cc07b007a40e476c44fba13a12ec2e286db0fd21c443c681f7063213ea857c021005e1192841c091218d40be85790b71d323a5467f8e371bfa42c43784fd78126025c15a82b104120b1c7eb8e728de303f40e180ed00be0eac04982ef21a206140bf81970b4e3ab437881650ba23942378c1c301da017c1d5809305de406c37886f70dea1fa43e987e50d8a40bc39b875f05620c5481f502f80be024c7e087b70e72420c15a45a78b4e053437c876307b1169e2d3902f07b1434602f80930e021c0c3f287d30dea1cdc80d82b102ca05841638e511f4e370285bd0af216242da865c5df0a1142de17c8063216e335471e8e3b1bbe03b414180930416071c81b8f731efe38bc39481610fca36b439a8fa7058e0aba85bc2f900c602440e190cb0756082c15a87350e661f943f587290eba3dcc85b903ea197432c75950cf8baa080a866c06d08d5432e17c81c31c063424822c283208943267da875ea18f0614862c2b52027404c38150afa15e43040e190b1218a3a6474a8cff1bfa0bbc1fc828d01da05a481f8fc10ec71edc3b150c583860be485a90c51a2238146c1816901c63dfa862c2f903860fe48618e031a1241160769044a1870be403181c3207e42e47b950b5850242d2860ce9d1d8e345c70482ed01da0a0c0b490bf838242f61b98f7ea1770fe475950b98e521f943af50b787f242d61428d10a1670fe41fd8e54a1630dbc1b88dfca15f38dc71f8cd51c7a377c17c828306ee03b40b481c71efd1e2e3b2878a810b012c04246fd8fd21bf2856c09903b2424a855c02f00361102854c04d1e19429e0e780e0a14b137483a50a3841a0912850c68d052a0c04204833c9fe73fcc15a509f809e3bf283dc06320f5427607a84bb0199426e37080cca133065c0bf502580c6409284bc023003a)) (q (ReplayFast.packedGroup 6 0x3cb60368f2c9e7b024c80246bf897e1afa359c0650d651fbe0dd8fa28fdb0bd480742ad81260ab23f5c2ef20691fa604a90528fcf0be483647e580ca3fba3f1c4c11f8d1f862cb8f408fbf165479f408980da02223eec06d21291f6e0dd90548fb306ec81b47d78972417a3eac08f20c91f4e1798fd480ff017c03f407b80be01ea040c05f010101f602f807c8107017c041417f812205fa12cc06304b102b604780ac8567024c15942af81260aba0c0c09103010616048818488b3019422c40a7811e029a241c0950905115e032845688bb019422e445b80ca116a0c1c09103050976031825c84c3018c130425b80c6096a12fc06304bd0536030814c828f01840a3414980c205220a5c061029505160308144890302542404485812a1212054c08f01510ad604982b4890f025424342b181260ac2042c06901091f363f387dc8efb1f9c3be470b8fda1c2a35cc7e50d711d363f2874c8e3f1f9438f46ed8fca1bb23e1c7e920911ac63f486b08f031fa43e6476b8fd21e0207fc76b01fd1da63b587688eb31dac3ac47478ed61d1a387c76b0e1d1f063e187c08f571f0c3d547a58f861e923cec7c30f3910563ec84148f971f643e5477f8fb21dfa3e3c7d90f8d1af63f786bc8ecb1d943eb47b98eca1ee23c9c7650f251ede3db87d48ea31edc3a847238f6e1c8a3dac7d30f691d3e3e9874e8e2f1f4c38b46b58fd61ad238ec7eb0e391a563f186948edb1f8434a46e78fbe1a5235ec7db0d2910563b6841481ff1b9c07f40158d7a005235cc6b900291ad635a80148d631ac400a46d381d6017c3694f258756070c17a83d09e17017c0dc80ed02d60a0c01c81990da53be603190809deb03f40308f9c8dff06e437f47c580923c023a9c4cd20111cfe03590028e73026c7a4473380ae3cf2398c05b1e151ca60368ef88927027424940b9812e02e205ac097016909be035826e892b027424a4499813a126213bc06b04ed09ce035827284e301ac138427580d609d2162c09b05890af604d82bc857f026c15f42c181360b02371c09b0f890b0e04d82c288cb01b4232415580d205520adc06902b50576034815c8117019c04540b3812e02ca058c097016102de04b80b682b301a40ac415780d2055a0c7c099031d063604c818c832702640c9446780da119a234c06d08d1118e03684628dc3107c79246dd80d63bd236dc0490d9306b481f43cd812e02cc08bc58f03fd03361888ffa815702ac08b8e9d1d8e38fc75a82ed0122082c1e68e5701e203346c382cb05020ffc27440cd9d8e0f3472b8e3f03723ad40488f791a2e139c0668dc689d31d4c15740cd8202014414180f104160bb4031806902aa05640ee8ee10d920b1c7b5819702e203c427486c50fd21b6c06646c984160bb403182af0e661fac36e80cd819a131436444e781e2082c04882ed02d6139a364c5571db90f3675a820b1c7e024476382ed2132371c1e68d8701ce0b2c01f819d20210f3684c8dc71c7e3de468b8ec7039e3ad4034815b079a07142aa8ee0879b00e414180ed01f6082c04882ed00c6155c2aa8edd079a3b82273cfdd0d8a1fa4398904a822f02ac7dd86e120760bbc08b84e71c6e33546b38e3b1c5e0a0c04782cb04160abc37b90c489cf070c27380630d9234246bf8e5301da0a0c01b83fd033605c4369cfeb00f51b2604882ef0756082c15a86c9050641ca364c2ef19be437464d44e781220bbc74a8cff1ca235ec1d580ed033600dc16586e2822f045c71d8d7f1a1242646e1816f033a3a54684828301da018c0e1809100720bbc7ee86c50d8e1b243f487eb0fca1b6c3698741019a02a427390bb0641139e24e84b50d06139c2828ec0879b131406690470db61b743f487eb0d8a1ad403f84490029045e84c81cf05de01a4049909d1b5a38dc66a8d670072018c10580ed05060b2c15787350e661ce43f287eb0f6e1b24394873f0db2438c7b9831b014e045c1e68155005e42ca84ec09321320bbc0e183ab213a082c15a87350fca439a872ccb1033a326a84ec0931af6370416580fb033a0ac4809817ea133073c7c1c0691f051b867dd86e1207738f474c8fc99d6602441d582f904163f2237fc09101f606640bf46e19f7602ac37f8e3b1d2a342404881c300c60a0c84c8e5307fa43943708dc28e0717c401946e182020144034815502b205c40ee8ec301ba0ff407682ef0dc207dc0f885c5032e3b0481d8703007a3ada370c0ed05de1c5438b87e50fa61b24370874300f6427481a803d1d821a0c75b90eb895a1412872c0ed02d606647f58fdca1333a5485d81cf00d205540808dc30072006c0ad828300c6070c04882ef0e0703b404b85570aaa3aec76184c5019a3dc436d82c70fd202d4362807f08e211bc76084ad1d6d1bfe7dd80ab0e061bfa392c7250fd21d241d14fc9856a1cd43f290e48dff1bfc7e48cd51c5e0ff4202836f02e2270a7e4c20b00c6024c177806903860eac15a87330fd61b743ae8fc921d604040aa815903ba426407680cd21da0ff473484c50aae3982876c1c305de0f5284cc1c305de426466f4fc985de024c10583ab056a1ccc3f586dd0e6a1f9439486c90d72070c03180fb201e066466f80ed050600e40668fc9002a01fc25a85f9081a11242328e60a1d70bbc049820b07560ad439987eb0eba070c6dd909987fa0f5237fc09305de) (ReplayFast.packedGroup 6 0x10c68e50ef993643947ef8cb0a1db1cac3a7839c86333efc18c50eb9f1e3562874c03f033a029a18cc20b20a60fdc18c90e783a2434e2c882008633082c81c865b20a60fdc790820b20a60bac18c82af0e6a1c7c7f682591f1e0e246fa90d31ab1414e049855f09d20b2c6bb4fdf807e029a023c1170156011c0288fdf1dfa337a7efc20b01260744398cfa7035a0b1c27483f703f50f367c78cc6808f045c10580ab079a337c024804720a6196e1758fdf055d011e024904b1b7613ac726820b01f6012403182eb01260b1c3e982af09d21cd481086ed1fda0964873865b0166065c1c48121008e1cc472d465b81f6019c04b865b1ffe07140e08e691bd2163c2c484b11e6a396c7308047081e1ae232dc4b50cb603841888e6aa1cf076c86fcf8f1bd10f3608b80ab1ffa32c42758cf100a60f3486ec2c7036202c21e6c4eb19e2082c04984e907ee06c402981d10799435e16390bb83621b02836c1c5206b13147ff4fa9805a042c7d44f8f86e61e9677c8f811de9045e08b8f8f20691db63d2876ca0bf3e9477a4f8f84f20a1c8234f7381fa06e436a86d10dae3ed437e8717028a05fc0f8836d074e0fdc1fa4117822e3944078905f19fe3dcc07881b907fe05c42af8e7300a642746e090b7058e435c01e8ea3217605c41ff805f01e20bac7c781f1096a1c5438c874506421a0c8368fe9010541b6029908120d9435e36990bb832e02c285bc2eb01260c6c2748741000a42ce7f4807aa13b06e40cc80390da5425625680b4a10311c475390738a76105c220506da1d63aaa832d021055d4186104803b055e418403d505f822e39440788ffd1ee735ec0cd83ff05960bac0498f73000a13a282ac04104124036053900d055d414e163904b8d8241262cb80b48abf024c164820909d1045e17580ab022e35ec16580e70abe40d413c8ff71b82067401f80a70da23fc41578209208f39cc81bc04d1e01157e6bd80e7059640dc739855f1b82067401f80a70daa3fa47df8cff207705bc03d455f9af63f1467f90371ce6015c07382cb03a2157c1fb803703f608040cb80a70daa3fa403d807f02d237f42ef810102ae3aac2ab84711d4d157e01b80e705960bac18d8f730e82065c7f4807b02d237f40808f1302ae157c0fe503781ce0b2c17580930082082415784e90e6a40841fb8fb50e3e1b6411680a7032e0e5c1c48ef51e4237f281ac28d19fd40ce2ee81fe883b107420d869ca023014c807c1b1207d3f560e284bb0ee53b1e03d8f7d1de9045e7fe8cff051a3ff467f80ab03a23f547638e7301da00e40b7807b03621b343a2805303a20bac05880b3058e0c6c1fb8116a0130b1c1244fd589d63b1e3648dc08de316c435344eb85d60b2402284e784120d7c157822d0e3e1cd2055c0ab0de2139c2758e3d1d663b1c6c14fa385a63e8a763cec704163f246e282f507560db415a87351fda096413c8ff721693f260ce8fbc89d7139c37884eb1f9238ec75a8d7f1ca6070c1fe819b05023f54684803702e21b4a7eacd7f1ca60ff471d819b01ce024417690df1df913ae378828101561bc47e48e3b09ce35fc1c380e71d6a070c04882ed00c60db48028d09006e42ec80487271eea3e648078fdb0d9a3ffc39e8e7900fe12d4190873309d602a4760849d1faa140a804ceb51afe342485d82ed06da09641038e7920121cce0cb819d0e66370a807c03701ce1c9c38e8fdb040e0b54117864f0fa9402601b80e705da0b5c7b95005889e039c1768041040e0b5412c87271f323f6c39e80a70636065c1fb8f209f931bc417684e701560db41058fc91ace0b2c80282ae9f93082c1768fc9200b1cd47f6828104b1400e7f68ef89f930ad415783ab0596361a273c6f11ffa139c7638fc91c793f1e0b28ef489cf3ff437880ab09ce38ec75a8d0903863f1c72983fd1e16370c0b8836d1d6a0ff414182ed200a0964002820720061b4a802ceb507fa03b43958f750e2e1b340f890412007065c3998e789fdf1b143ad83d69f8f0e1c0e786c91b8605bc7e34feb858e09027eac5d50bbe3b0c25d8ec09f8f03b41418eb505da438c366874507f20c84326831a8d93014436444fb81da0a0c871807b1b8600d436444e78de20bb47fe80ab06da024c1058fc71faa345c71f8e57050606e42738ef91b8e1c9c7ba8fd30d9a0abc028817109f53f5610582ed06da3f541418cdf19aa0ff41d58f251fbb0ad47e9875c9fab082c176836d1df21c9c3958fd30ec20ad41d58e2f07fa06f41eb47338e660e027e3c20b05da0db47ea8d1705063be43938f751fa61b3415782c71f4e3f1c6e34fd586da42d410582ed1df21c9c7ba8fd30d9a0ad415783ab058e33547d38dad1f8f05bc8714fbd81f61fb27d5c2791e013e767e584588de302ac1b68e371d3a3a5474c83ab05ea1bc46bd82cb05621cdc3b083f91e491bc671b8e9d03863a5417a83ab1d3202ac1b680971ffa33fc07686f11bfa01a47de8e5107fa0f447d5875f0eba37043a68fd300a2040415a82b1040a082416380331ce63e741ac8171051a0e727dece370756070c3788dfd039e06c417a81fb1fae0fdc7ddc7370ec20f4227dc05f09f51b7e03586de8b4f072c2d34faf899240ca7d5c1b921d11ade0e286b689d30bac2744fa385ea435a7cec01f216d3dce0478fbc9e93023c7d54f4180c6411a79fc0631f5d))) (q (q (ReplayFast.packedGroup 6 0x1a94762500f9a1200dc03d86cd0e8a1b1c375836d02aa426407b8dc3033a04841af900f1cf10d7600a81171c7613a41ae80aaa07f0dec34e44fb89b243f220ac4150dcd0d760e882ed0502342485f8e0300d2025c871835d038a3b0c88d8ec509f61b2481f86c50d8e1b346e181971f321bac3a280fb007204841af8e79201e097c2fc85fd210a3aea88dc3111e3d421626c9132a01f0d641b68389210a403a871c09100c600d4028805300aa01ec6e18e791d6e1b1c07d820706be1bac38e86b5024a10c4118435d812e0bb414090bf1c0601a40e8809100c60f1c27d86c9207e1b143638dc3032e1bf43e186eb01f600e40c0817f096a0484091851101c20d7418883af1d8a1d5c264911a89d3005471d84e91afe438c77e51079f96116a871c035009601346e18e7901f6067416a901186be1b6e05381210dda1b52274c0ab022e00541408e3b05da012416684e90382021a274c1d10db6370c07d804909d213ae12c8207089d13a63958f2f028a021a166c04906e6021e0438e02802b045c17680930416005416580e7055e1cd47f682cd050213a41c88ef8859b045c10582ed002a0b2c15787351fda039c04982cd050213a477c83f707fe0db41b98e2f1bbe42646d6803f224a065c79042cd822e082c176801505960abc39b871701ce441c0dc819b07fe07c200ac11701560b346b3828109d6438c00a81712021438e0e886c91b5a05bc808cffd19a913ae08b82cd1ace40442755051a0a213da808c281041603c404983ff09d20b1c2af8e3500a64042275c2cd1ace02ac71781d10d9213aa86ec73506e6400a275c2cd1ace38bc08b8281226233542758e3500a6082c1768dad21c61b147f890dca263012489882810092082c17683731df21c9c7e990dda1ba0aba899c55b08d144c60438dde859b045c883828107fe03c41058093059a13a2839ce0f20e6385a897c051036602c2896c10102aa04c41b6835921db43b477c512b9f6a44a61b98ef4a0ab0b3c82a500d806e038c80651278d06188a829c1650416018c03d86c51f4a3e643e186b10fb63f4425a840d0a7a115482951258596403208bce37022e3a52891c55b08c54486179820b00c600d401e8ecb095a02d416382af0fa61cd47e985f91fd24074783808308963b3a88ec0390372024484e83f72239447e2668502a21b443425c806d1d9d447607782f300c601ec36291030f86035c886511b8f5615ba18cc1b3063141961639064a233105c88bc55308c54456018843ea2231f0c37286c50ef2444200ac0151c5d444e1088244a22301fc0038456a21b12ec88681df1da9443e2a2814ca21b12d425e910b81c20c4476b505b8f86416a884c7590d29408e2d1859f028e408c0c050f5a1ea0fd2883c11705020052882c417219940e67df8d768e630b1c05a4015822e082c17580ab002a03b439890391ae60b2c01b82af0e6a3fa487d807a9fab3fb47ea510384163e647f890c384b20ad4836c36d074e0fd281cc731002a045c055903903a203b4105806305d6024c861910302d2356484c810106da055c80f8ef90aae364c7ba906d1b19440e10581d1218603b42758d7700ae43ac84c837b06da3be47ba86cd00f600f46c49101883a43fe29d8440a1fb156c86650538bf243346c65039815607443988015022e082c8618d4520720db477c8f750d9a414c8715039822e082c00a80ab03a2430c39890532071430e07682eb01260b2c01b90c2a0a705bc6a250398156074408b83cd03a203b4105809307ee13a482982c7059643ac0aa801b1f511cc600a80ed022e0bac0558731207243ee049816f1b76018c0b48de903b604040aa8157203e0db42ab8e691df2398487cc1c51eea40d281cc731002a045c05590391f1e37a408084eb1c9a03b417581db00d2014c04b820b02aa055c1b6837b1df21c9c7ba8fd30d9a0abc03d8083058e00f405a8e5b095a1074733803308e208442a78e60a02705fc80982b4a0731cc400a811704160bac6dd903921c5404682480b0a01f055401682488e63005407681170416024c05581d1201e1cc40b781d101da43ec8088dbea16f3fa403f50398d8a3fc416682aea01f074416680ed216e0fdc1e644eb81da0bac1649060879b434c0fd4015822e005480783cd01ce326c7df8d7709d63f146a243cd84160bac0499039079a326a81ccfbf20710f3616583cca073082c1759053207243e2807d00f1ffa337a87dc20b05d60b242af90f9855e0e4487bd0030e6943d618886a6a01f02ac0e88ffd0d9232c4275901119e10f3615784e90e6a3fb41c88258802b045c00a80e7079a35cc64d900f009a021c875500f81ce082c17590391aee0abc39a8fed04b20db487584eb213235121e6c11701560f3466f900f21e73efc726500f84160bac16482af0e6a3fb412c836d1f1e13ac6f490ef1b750f3605581171ffa403c1e650f18cc234b2807c05303a2403a1e6c20b05d633c416482af0e6a3fb412c836d21e232c484c83cca1e313ac6784319895e02ca023cf8f1c35005608b820b05d602ac02380151ae60b2c157873520423fb436c825906da0c647c78de921df076c7c143199ae643647ef8dba802b082c03182eb01260c6464d82cb0fa60abc2fc873520423ed47f686d904b20db48779099198e070407e81471ffe14f422a84b51a4643342068417002a) (ReplayFast.packedGroup 6 0x540558cff1d2a38dc7eb842d1d3a0c0c20181d11e7a39cc01d8087017e03bc7559033035a370427382c70d1a0cea79ec1b1200d021e03d86c70dd63cf40d68dc101f6021a216ccff085a06b46e080fb00721fb4804820504121c0473986ed00a60b740908359053a0902804c3ab038605fa7ebc01501563a5471b8197085a3a747e6c4031e7b07440fd442d99fe401c739803b05ea0eac7eb87351fd201ec04080ef1d5610b4702cdc10d93014418c442d9fae1cd438f803b041203ec1af84e71e7a08c4163842d0162015475140ab802a3a540558fcd1af638dc7028e510372066c0728feb1d3a0c0c80486c88dab1b5436b86ed0e2e04841ca81f0a013039413c8041059e415405382f70dae3abc38b8689206207c27f5c2f507560fec6c14e059af609e474a8ff71b8203ec0ce8feb1d3a0c0c201833d208e3814074868d1d553fae0ce803f01f60bd41d581c31f9205fc10282090e021c1473986ed2042013409082b106b23faa7e6c0ab04f21f127c2c63b174d1bbe31e869904260d9c12340ab9d2a02ac7fe80151ca235ec0728e37033642a473990550dde43527bcc3031e37077c84946ef841203ec022835f022e1ba437786fd0e461bfc153822c9daf012476ad0071da70b748244ecf808a0b442734eb383be446a74cc133027604141b24e558bd618f26c1c1b91f9902ae00a8e951c6e02ac7fe8d831af538f601f8f1a9c0b00fc16790109b0707442018303215207ec1008e73032e170c02082cf1b0602fc2738dc11b8b0a847fb4d83859e01041049055014e031c06582f70daa1b447578fb50e3e3fc43d7822d05660d7c1d38dc107ea0db43528ef51d5a37f42d681011a2314f40ab42d7808a435c27340ab9d2a38dc00a8e9d015635ec16b86c9a15239ca16bc2091f924352055ce951c6e3a741d5801521521f1473980ab1b823e9c0d6832f1e420f041c390b1138102ae10482f501f601143f690c709cd005605580151d3238f4759806305e6024416b8ed31a2242d40b8816902de39547028dc503a21b2484c81011b060db480f815701c63be476a85571eea071481a8ece9da73a647c28e991d660bcc7fe8f789d971d9439742d7802a38f40488eb31d320bcc03180ab05ae344485a8f8f1c0a3b2c72a81b901d63b5c6c18037033601ec36286c70d961f0c7ed8717096a02a40f9849d0b8613942818ed29daf025c07581b903b601a404882f300c63b5c76790090f861b1403d8083224211c47694ed7812e03ac0dc809105e6018c8868ed32242033403d8ed70d8a42cc3e1510d81d606e40ed809105e6018c88e910d1b8a3ffc0808f751df20db42ab815ca1fb04040ae4ecb9d663e3c70282f31d96030407780e31da6360c04b80cd1dae43f476791338bfa1f4c7e8910b8e5e1d94326865ea1fb025c0668ed71d660bcc26690fd0bf23f4439787650cbe1a0c86550fd899a155c2344ecb84160244179806321fa360c01b807b0d8a1b1c7cc8ff11fb61bac77c82af06da0b3c84c8e7d1b8a03ec0ce86b1024602a42068527093a10bc765910180b610f287ec1db00d2082c1798063012e43f42fc91011daa446c8428ed70bfa3b3a880c0970122071488084b50992442a880d01d0f863f4c36282af00f60b1c01c8fa71b8943f617987d31fa20b1c7ba8fa70d9a371401c807aa1670bcc06484c922423b5403d90850d8a17e47cc8fd0819b076c03480cca01312d4263910aa00b055c017846285af005474c82d71f0b09e413e90371cf90b5e00a8eb31d320bcc16b8f799b06427c76580431f8a3bf46e2804d1cfa3c6e16784e69e17067482a42d7802a3acc74c8e3d1f1e3de47024117808a021e1af8120802b02ac08b806305da005471d80910502021c16b8d0901da05c40b4816f1ca6380c6e181d10d9242640808d7f06da0dec0ab901f006e155c7618ebb038a13147ff87c31eea1b1412c807f040e11bc73c8eb700ae4402274c41d08810b5e1408e3b01220bb403182d71ca603c40dc816d02ce370c701810103b6055c0aa901f0aae0db47618ebb098a13a47ff42d79ffa35fc14082d71c0640141b686f48e63006c77e42d782c60b367e28dc2810f045c00a82811c76021c72981b907fe0b3468482d71afe13ae01b819b0da50b5e03182ed01220a0407881b907fe42fc7018f0b1b8613ac76090e305ad13ae080901f1d8612ec7c242d781e20b5c0cb81f10da61c6401e87451d6e0c6c1aec4ad0e610b5e05880b3058e12b418d8eb70e8200f485942cd859a38ec72980f105da0a041ff81b9033607c438c874505ae0c6a166cffd1afd021e08b8015050238ec176835d01ce03b46bf8d0900920b340438ef50df213a67ba84ea86bb02ac0e88117002a38ec274835d1afe3c6c0e290091d85403e20b8462a0130a0468482ed217e380c804801b203d40261408d09006e01ec36386eb1fb61b147cc82ed217e380c8078259040a003c1038e792012370c080901ea013342401b819d0242029c1ac90089e370a04684803700f61b1417690bf1c06074404880630f863c6c00d90fd02ad44c60ce91258152194c0534f1b80c60bb404882811a1200dc03d86c50f8612d47cc86fd217e380c0e8900f04b2097c00785f921fa055c0178101219a370c75d819d097213140c08ec11d8615a478d50fda1fa3b0c26285571d7543f62ad8ebb098e)) (q (ReplayFast.packedGroup 6 0x3be2769c2f304160b3c15787351fda3eac77c4d95830638bc0de82f3041601247d183fb21a23fb46ca8ed31c6936561b78d9483070bcc0c181970362359c82a9031a15238d21d0c72b0e9e0e820c1c2f304163e8c6b390a91c6a0b3c0c14feb85e6082c1bb81c71f7636b47fb827905363be471a8727059e3f4c1574fbb85e6082c0498063007e03e40a286f30df23cbc35a8f752136103413084b508a217e42328e449f470bcc10590070d8238d4163818384fa0abc1b790f68157021c10580150156060c38f8fbb1f46345a7ddc2f320aa3eec179905521523fac726471f813e0bcc10581970336436466f8e5700960eac15a87351f6a1c7c80d8de921b60214854813104f239341ac8041059e08b20c1c2f30416202c0c18d170756070c7e49025056a32c4663873721321d841b683d883070bcc82a81831f7742a47404f35860a40c20c1c2f304160eac3f68fc9204a0ad407b87351fda060c81790a906da36fc77c82791fed202e04f82f30416065c0ce872d1a2e43941d582b50e6a1cdc7da876120363e347908cc68e5b1cb46e3804b1fee09e47c78e09039e3c841fb912c8e5b0bcc10583ab03860ad439a87371f6a3fb43b0901b03063c842cfc3f71015060e6cf8ff704f242c477c40ab810e0bcc105809300c600540558fbb056641a468b8c9b19be0eac81280970e5a0ad466381f30e6e3f4c03485c31f4240740c184b50ad2167c69581dd1e6a03846918305098e34b2834d0571b0e3fac6b94fbb8156021c179820b1f76345c64d83ab0fda409415a80fb198e1cdc65881cf0ec206b47c681fa9f7702ac04382f30416415c6c383ab0fda409415a80f701f6356439a902f1a8a02147f6836d1f75415e00a904f8092411e1508f00a06b3eac7c7500d81f61bb408b8f0d1d013dce179820b07560ad439a8fed1ee63c027ddc2791df102ae04382f3041602ac1598fbb1a2e337c1d582b50e6e1d848274fbb9ffa1f527c2c20b05e60abc39a8fed1ee709e4757c36f1df1202e1b783d0815702ac0cb808705e6082c04980631016345c64d83ab0386025c15a87351fa63ed480e901b096a331c751c069214d202e04382f30416024c031801500ce3a8c6c383ab03860ad439a8fd31f6a407480d84b51ab2073c07083c110153a8e179820b200e1b0416382af0e6a3ed47f686ad1e42360c80d90b11bea365613e8ef89b0744a470446ad865e1f12055c197010e005418280ab0d5a345c64d83ab200e0ac46788323078218ec13e8ac28d5b1ab43eacfc521b11ab60cb8d828567070c0dc8e568563065c36080b119be01440cc8cb081570054179820b00c60acc0558015060a036c0ff85d70d5902ae00a830501261f541588d831a2e02ac6964d838d8201241918f008fab3b7c1d58f21070e42c41e08f8485670bcc10583f7064a0acc6c386d78756070c1b784e39f760ad2159d0070d8233c468b827d20cd0ac60498d871b2a02ae1d581c3097a3fca043c0151c6e3a540558cff010e35ec158830305663a8c72884e30dae0bdc75780e3006e1f546c146d79d2a005471b80ab19fe021c6bd82b10566038c7518e51037200dc02f80910dae1b1436386cb0f863f6c38b84b5015207cc24e85c309ca140c75546d789c606e4159830301c600dc02f809100f6360c13c8eaf066e0b1c80680a7001e1b4436b86fd0f861c5c0c084c9098e07cc2b48ead1d4e170c0ef8f351ee637f2271c1b905660c0c071803700be02441fb86d303e209e438a87130e2e3fa47ed807d014e02a416384e321360bdc75790318d120ce2271c49d096a138c755868d0a093a8e00a875d0561360e03d82790d120cf23eac6c71fb60b4c053475d83a210b620183cc8567065c0cd8fcd1ca10ac60558cff010e35ec07180371d2a38dc00a8e9d05ea0eac0e182b120aa10b43d7872d1ce61b443628279014e02a403e82c7093a0acc6e0875d1d561f547288d8303e60fdc2e1833701be140a3eac0ab19fe3a5474e82f5010e35ec07182b120aa39cc01b8e37085a1b1403e87af04f21b4405480a7058e0acc6e0875d1d5612740e1805f0122005481a80df096a0cdc84d87611f191d7602b847321023a8a159c42d0dd203ec7e48121024608141ac84330482016c75142b19c6e3a740e18e9507560bd40558cff010e35ec071803700be024400a819b1ca240c403d807d04f20a2c73982b30eba0cdc16382b11fa6408480e86d9096a1f5424e84e31d5640d62ee85028ebb38dc6bd819d1b82015c13c819b1ca23a5474e83ab05ea3e343ae8fd3056a0ac41029068a063066c728819d1b823a741d582f50d8a3fc43ad82b5056208241638e7305663e34808c29d066d3e361fb8f2506da426485842b3860a1aa2043c0ab19fe0054043828b1ce6401c0298ed2810f005404b80ab19fe38dc74a80871ca203ac15987af1d3a0c0c7c6803b007239cc6e081b3200d3e3607581b900be0244369807b07ee1b143658fe91f4a1bf438b81f31f1a37f407e87db1f8e05fc0c0859d06da0e9c7568fd783be0fd27c6c06903b6038425a877305ee3abc066911b1f1a3aaa3d7c42d0d8a01ec00180050fd910b61d582f50dfa3fc4804800f05690ace07581b9032e06648038dc11ce60144104803b016202cc03d82c70d8a41847f887af01960bd417b82b31d3a3abc0bc86a5095e3ab482b8eaa810f) (ReplayFast.packedGroup 6 0x32438c82a1010a0cdc19e82c70d060abc39a873b1fda1d9477c836d2102198436886731c95213633c86a68e3303240ed806706060bcc2018e2f037e392415080851da6038488d84d91c9639142fe87d31fa20b1c3978a37067101060ed806706060bcc10587191fea440c25a871b01c2006401380971ace01047868e34808338f4167804120aa36b4116819706b204c238cc1db00ce0c0c179820b00c6100c717884d010a36b47698f89032e067c38c8d669da736b471780971ace06d40cf8834909b100c71781db00ce0c0c179820b0126018c14d832f1c6a21340708f89096a065c80e87191fa6359c16782ae909b025c6b382cf1001060e15881828e4b132425d8e4b0d16391a368cdad1c5e03841fa80970786359c0da8699033e18f442646b786e60512158c27d2061060e179820b056203240dd81c91c5e3924201818306061c9c3978fd30eca0abc163833b0d4a1a0c3308e4a8563019c18182f30416024c03182b10d6e1b4471783731df21c9c3958f751fa63cbc38b8fff055e052c0f982c70b460cdc724829b03be38d47c482cf012e359a368c6b700ce0c0c17981d11fea12d407080971ace41541b98e351f760a6c7fb8dac8d6f0fdc2018e2f03e20dcc801871485630c0c179820b032e0ac46b386b70e4a0744717819f1b5a012c36847258d6e065c1588d6700ce0c0c179820b1fea12d407080190da30dcc77c8ed30e4e38d47e9829b014d1ade1fb83730e490ac6179820b0d820b1c86e82ae83070dcc77c404786060bcc105809300c6011c3688cc700d2076c7c88cdf0372060c13c827d19e20ac464d819b0d6e07c41fb8337067a0b1c344868d055e34b469487139fa612f480e46b781261c4c3888fd30d6e1f0a158c0972016401c07083f7032e3e2a0c1c0471f22337c0dc86d1198e076c03483030306326c0cd9048830706e4179820b0126018c04b8f8901c2060c1584f91808e1b4470b8cc69e0706bc0fd4e178806076c1e64a378eca1c86341865e8dab100c0ed90868da30c0c179820b0126018c0e091291f1e1bcc79782791fa6426c35bc2af058e0ce4344868d1a5a12f469440a78e420cda023c30305e6011c04f86d10d6e385c82a8a3704f2021405381b921523932053c2f320aa42a413c82f30126018c7268dbf01f600fc36a80a7058e0ce419b86890d1a0fdc7498e8f03e212f47c34a378dde39340dc8f028ddf0a6c0268085036a1bbc51b4f0383b6019c18190491c99385e0ed809f06060bcc1058197033643640258101010a09e414d912d026239341fb835900820b3c881871b04591ade36882f31fd6385c82a8f0303be1adc7df8df48d6f42a407e82f30126393474891290d6e408c7d28f909e071b441798e1720aa3f7c13c80671e063e7e00c8f009e073fac18182f30416024c03180e1096a1f0c80e87111fa60abc1638f03066e3e7c6f44fdfa152387e7c78df49c2f027c0cd90d91bd2012c81a46d1880607443688dd7a1a63c82368c40306060bcc10586d104f23fdc19b82c7055e1cd48108fb50db243a43ead1291b3d1b460e8840306060bcc88186d1210e41546ca8df505363fdc19b8d9f058e3f7a023cdd7008e387c70b8dd71c3e35cc0dc81db00ce0c0c3ea90499f12009c0ed830305e6082c0aa883106da3be4393872b1fa61c5c15781f1058e0fdc19d90298cd218ea70fc1db00ce0c0c179820b0126018c04b80e1096a387c13c90b503721c647ff909b032e408438b81f120520aba70fc06703b60c0c04b80e1096a0bcc70f81b9038a39a488d84d91cd639842fe87d31fa20b1c39787650cbe1a0c15083389c3f019c0ed8303012e038425a804905e6082c04980630e323ffc81082af058e4122023c04721d6385e13e90a91aed011e7f580471c3e430c76b8e16a18742d404b806706060bcc0498f0303be430c35b80fd204607cc8958714a18709f476b8e90a16b3b5c859c27d1c993c0e179809300c6038425a912b0ee5387e179820b032e0ac480382c7055e1cd47da91291c2f09f46fa4047812e3fac033830305e6082c049806321663e3c6f48f8903be387470b8fff213640843db8717055e07c40f982c707ee171419d80470d061a2c3308e1e9c2f077c70e80dd0992131425d8e1f1c2e011c3458f030b1e14127c4c2f30126018c07084b51fea0fdc7c450b380923fac18182f30416024c0318197056202cc38c82c703be0abc7e9901d1f1e387425d90a7895e011a7f5c1b9038237a26ebc0670606100c0e88feb215208046eb8d7704fa429c07084b50b663fd40e28d92a14f0a843fe4dd783a2100c1008f21032e42a4033830305e6082c04b81ad0f8a038413c84b522061ba47fa81c521020db477c87271fa616cc15a8dd702f6045c748508183a20fd4817810b07853fd6179820b0126018c3b98fff1fda40848614feb83a2100c18182f31f9a065c6ca8d59035a3cf46cf8df501f609f408b91030dd136560e8840306060bcc10581c101fa404c1d383f506da1e9477a82790de60cdc7e98721858e0aba38cc0670126025c36080e103070b1c25a8ff48157021c1798015015638fc66a81831c5e06f46ca8d671fd6377c39083fb06de07c438c90698ec60f5a390c20b032e067c6d6804b0202021413c829b026238d41ac83fb06de0104167822d073a1d3c3904feb9b2a3fac6b347258e4a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec3638fdb04820b348928d7e859b38ec142803900f61b1c3758241008e39e43628fa52252380c7f483030122018c04b82dd1e7a0eb472984b5037242743b983f705f60cec3398ec484830a1401c807b0d8e1c740cb819d1afe438c80380b11cf20b1c1038ff8824305ec0208e3b010e005475a82f903860a141b790bf0566380c73c829d08d60be4142836f056639e401c807b0d8a1b1c7cc8fdb04b208141668285007201ec36386eb01f6438c16e90070482065c1ac812088d7370c2358d7f006e01ec3638fdb224a066c7298733213111ae17c828506de0acc73c82dd200e3e9c0cb8e5307f61b4c0f880050e2a3fb412c42cda26235fa159c20720823dec12c417b8082021c00a8d0902f60acc1818d09059a0a84235833721520b92235ce3b1afe0a841fb84031ca606e40cd81f10e2a1bb47da91291c0602143778dc3008e39e2228c4db08c90b3616687c51a110b4e1a48364859b0a84684417b802a0104684808702f60ace13e818282f7010475a80151a1238ec043817b03060dbc0e182f900ce0244031820704b21cac7ba8f2f1ffe406c25a8e0305660fec72981cf21190ace1b782f9040e0964395874f073a0d7c166417b80823ad4043801506de38ec06d80df060a3b140bd818285630dbc17c820704b21cac797874f20360e74701835f010a370a0c1d0a91cf105ee0e182f90122018c10382590e563dd47978fff203613242638e031d863aec2ad9004808f03ec08b4041810e0054020804702f6060c6b38285006e0bcc105807b0d8a3fc416982ae83070a140bd818305621b14820807b1c6a00e480381b31b590ac60db809706060bcc7cc91031df23f4420183731c5e377c0df83ad1c92137426c8e4b0bfa39120c1c0970606060c3628711208238d479e90071c5e065c0f883f7053a402a0c1c2f30126018c7cc87c31df212d41b983ad1bbd05ee1428183038a06e4179820b0126018c15882b31fd635cc734803700f61b147cc8ff11fa20ad42fc817b0d621a942068e6b0bfa13ec730444b89b24332159c4510563060c0e081c5036e0c0c179809705620acc20191030d8a01ec0418035007a00e40f9806908d63de4225841488d73cf4748444b812e0c0c238844b075a3cf474884d91d11112e8398d9e882b3cf474742b3812e07140dc80c9036e0c0c1798feb1cd201a41d6911b1ef213647358e671cc217f423886b31fa10ac604b81c5037206dc18182f30416410436286c71f323fc488186eb1df20ad4201836d02ea05ec7f58e69022e0eb42de90fd1b75060e142818308d60c0c10582f3082a0abc16382b10d8a3e6477c836d0566076c03180930f8612d41d6802702a90ace17982c721d6112c15984eb1c3e0fdc80842b180f60ac401a803d006e00e46c48d45053a091401890fe88d7060c228c30305e6100c0e891030d8a01ec01b8e1721d50ace179809300760b3c6ac8d7301fa414a158d04100f600dc6bb418383060a14181809705e6018c04982b10d8a1f0c25a83ad04163fc415782c7056a0e9c36587171f323e9477c836d08960acc22887d485670c0c02880b1032e07c41fb82b307e9112e85f8de8875b01a40ed80e0856706cc7b542b1850a4104181807b006a3b5404b82f30416024c0318e1f1c9a01a40ed80e11f1212d40cb8fff20ca02c20c1c30305e6100c0e882b10d8a440c13f8182856307442018097060641040c18ff5096a038403481f39e7a387a0c1c2f30416024c031827920160cdc19e82c70d1a1a241578e8f0e263a4a023c041008e005404381831c7e0a146b3803700f61b147cc8eae830738fc0c18285037a38bc0f986c5208201ec71a8039200e06b46d641f385e6082c7cc8ff11df20f3c15a41839c7e060c717828505e6082c1fd836f1df21c9c3958f751fa61c5c36682af03e201ec1638197006a02c20c1ce3f05e6082c142836f1df21c9c7ba8fd30d9a0abc03d82c700724302023c041010e0a1402340ab9aee3f246df40478082021c179820b0126018c00a80ab0306070c15980471b0e00dc03d86c50d8e3e647f88fdb0dd63be415a82af06da05d40bd82cf213202a43588e811b8e127420681230a4e10bc8808ed8808f070c15982f30416011c7d38dc701f600e403d86c50d8e3fc437582b502ea045c79e8e8083070054043804101560bcc105809300c60ac420a82b507560eb46c3803700f61b1436386cb1f321f0c7ed86eb0e2e3be47e884b506da1a840c18dc72132395c0cd80a903e612742e184e51dbe1a3428341838dfa060a20ac2f30126018c39a8fd31fd23fb480e807b01063f4425a803d006e112c2fc8d891e0a3632158c015010e010405582f30562011c20a8e5708a244bc6e3445181f6427401c819900f61b143638f990dd63be41c48120882b025c03482f30416024c03181cf1f4e371c07d803900f61b147cc87c30d623f4425a840d08a2038476e830508d63b8c2ad84c91dc10ac6179820b0126018c1d587af056a065c39a8fd3200e3fa47f6901d208201ec0418fd1096a00f422585f91d0a3c14744418381f6067435881810152048c2f484510a2e10bc20a40ab85e6082c0c18e0907561ebc15a81970e6a3fa4820807b1bea00dc055418385e642fa055d0071ab1011e16382dd20c23a02020c087002a02ac0238cd50562060c6ef81db00ce0c0c179820b0082) (ReplayFast.packedGroup 6 0x25c01c81170606100c0e887dd22063914362808108de390434684ad0bbe142a08bce3f022e377c1b781e903623c820f4c3f721da0d7c79e8e34822f0ddc07c8ef91f020512056c041010a038c07780eb018202f405f8087002a02b46b98d91022e07a46c38403050a074487581012132055c1b682010a7a3be42e185d70e56364c0f9c7b50b5907a610583ab056a1cd47da8fed2036356484c836d02470a1477c4117824a361c18184030246351407d81251b0e074420183030416440c3748fcd032e404c08b83a71aee0fd41b68ef90e4e3f4c15782c72021049614286d0815b010404280ef01d6021c00a80ad00a20a1409281e90632399a0f4c051035a1b6485380b2824b02b4020808501d6021c10580bf024a11ac72b412584163e9c16382af0e6a3ed47f68ef906da42648588d82815b01040428087002a02b41428303012e03bc075820b017602fc03181251b76399c07d803921be076c06687dd1cd639842fe8fd10fa61c9c16386b5081e396c02a9094824b0c0c04b80ef041602fc20181d122061b14374871b03d200e40408125046207cc03480cd1ef21a9a118c30303a202fc201910301f61ba41188197022d08c60e884032065049607d8415008e0d7c2738197024a08c416384370162015477341e983a20c0c04b8dd51e7a1f747c78dbf1ba2367c01d80cd0102376423785fd1b961f4c02a835c816f107421e40ad8082021407780eb010e082c05d80bd017e018c00a80ad1cae36ec73383ab01f600e415a90130e6a065c7f48fed0d72401c2068e4d04fe02047e884490bf2048473040ad810a021c1428041010a03bc05f8087002a02b40bd80390da207a40298e8109ce0b1c0d880b683d302fc0d8900701620b3474040b7895e02da0bdc20b08d6371a090c4cd08c902b6105846b1dbd021602080bf010e00540428cd5015a38fc18181211ace03a40728e471c5e100c09181e91f8a36b2090c0ad1c7e0124090817b1c5e03cc18c8e46824301247d58ed71c6a36b402280bf09ce0b1c09040ad815a1ab46b38ff7215238d41678f848d5b02b40d98fa2815b02fc6d680ad1ace07a413e8fbf1c6907a671e9030815b36b40568e2f215238d41b783fb06be09f487640ad83623e8a042c041010e00540428303015a1ab47e28c9b01d203946948cdf0806048c05686ad1f8a326c0728cdf080603a4694830304163e3c663909906da3be47f681e88ddf165409b46ad815a0c0c35686ef0daa09f46948cf101e63cf466f46ef80a23e3c66386d919be03cc18c8d288db3076c20181ad03f505ee0d68fcc815b0c0c10580bd017e05ec0568cb121ca326c07d80e901ca404c6948cdf074e100c0e883f506da07a47f68ef9024709e482140ad817e02b486c86eb0db2048c37786ed01ca3b3c6bb46ed9ae638f472646d98db2039413e90388db309f4879442f885e03940798d90885f35cc0748e66824743ac07290de815b100c0e88dd708060c0c10580bb017e018c3898279066e0b1c157873520421bb47da86d90faa03ec38c819d007e365409186b9015a10bc7b18e0e8e3344a46ac471383a2100c05f90eb210e36546cf8e3d215237d20bdc303018202fc04b904f196205ec66f80f31a521b547c78cc703b603343ee8d2d2266348a36bd10b0fa51b5613c827d205a33c20f4c0c1017e1cd43e782af058e0cec341868b21e105ee181840303a23cf4678827d22063e3c3748cc70daa011a09cc7cd0f5215ba090c049209502160208087024205ec09c81e90e26021464d80e519bd07a609c8121010e082c02080bf0d5a345c66f83ab056a1ccc39b4085841602fc1d59025056a1cd439b8fed0ec23abc13c80851bd242c41fd8f248273048400a80870416010405f8dc51a2e04e427283ab06de426415a83810e6e0d241a8876113560e54792417b82420454043820b008202fc00a817b0e3e1c646b98d8703d21b5a38cc015010e010405f8121032e401c3568cf104fa1392356c0511df905ee0cb880b0e5a326c0bd84e48243021c1058041017602fc00a812109f61ab438c87af1b8e395c07d80f31dbe42a4740827d0092082c031804509ce045c16386e9016a3e6435884ad1fa2103476c85f91dfe103c76e47af84160eac3f682b501f61cdc6dd87338ec20fec1b78f248e331bac07d87ed0e27361c0728e568dd736ec0728d448d5b021c1058015008202fc09084fb0d5a42a4369850701f61fb413e8e808da71b446e38d871c7a3a02368c20b08d51ab610580491ee6371c806873521ae0aba27dcd171f7a32c2090c197024213ec86c90070a0e0664859450784fa36fa27dc12104f2065c105880b02f6326c6c38f0104fa0134055417b84f2401c3e2827d19e104e61058d17198e0eac80d90010569048627281392152048209cc20b08d605ea090c4e5032e202c09081391e420fdc27590671b0d13ae35686c089cb082c68b846b87560dbc87b82b48273387c09c90eb008a1b04166c2c709cd05ee6e381991cad04e668b8cc706ee1e92090c72d196101060438015008205ec0908285059a04e46bf803700f61b1c7ed9124848319cc35341398482370c0d98138859b38ec0cb81391afe066c7e68e52827309046e182851c76438c80380b1016639e416382070076410436286c71f4a1c74894822d1c060d640808593027109061428e3b0072)) (q (ReplayFast.packedGroup 6 0x58c6dd417b810a02f402382f30416010400a80ad01d205ec1818403059a07440f442cd998e367c6ac90a90f8a37d413c82d683d308042ea81fb032e03f480983a707ea0e14353869b0d320d4c1aa816319623514033909f012e0124070803309b610a20bdc2b1215205ec7048df504fa0b320bdc17b02c635120bdc2f30f8a09e40b1817a814f3f1415840858082021405381e902e238ba0f4c0a7010a011c02081e90082011c04280a702e2113c72b41f58be61c0a0f4c2f3050a05c487d4183830612ec2628eea83073bcc25c8eec824b05bc0b88dba814f02140238041002a04940b78dad0306391c0f48fe101b603740e881cf03a638fc6ef8e49014e1c9486541e985e6018c04984031c7e0a140b4836f1bbe3be408081cf1eea407c0ab8e4921c2155c7ff84c51c89060e0b78dad030607a42248e3e83d3060c1798063012607a4100828506de3be47ba85d51c9212ec0e58ffe83d3036c0e98e490976029c0e78dde814f0bcc10580630126071c1bb8fff1eea40840538ef883070bcc0318093080638fc142816906de377c77c8101039e3dd480f81571c92438425d8ffe824b00540428047008204940fa81e9030600540208047010a04940f481f51fc2073c227846a83d30bcc10580630126100c0f4828502d2382408081cf2132055c80f836d0aae3b8477c90f91db907d600a8041008e021409281f5095b100c224c1d11e0510862fa869c83eb112421081b7039e074c0fa846b82d23822210c2f300c6024c100844f1dbe0a140b48e090baa108484c444f850a0b320fac2f30416018c1d58081056a1cdc3b081f506ee0f62224c2f30416018c04981e91dbe0a140b48e090202426480f842186da3b847ea8ef885bb3e9c0d6805105ba02cc2c98e98824b1d74092441582de37521d0c16902de367a092c2f3024a08c21bac20b05e60eac15a87370ec2070c2cf423182de371a0face1b09763872042c04705e6082c031809300820054042823119aa337c0dc831903ea0ac40b38303198e04040ed901f02aa055c695836d0aae348c262901d1ffe3f4c7ba82af1df21f9416382791a5a1a2c19c41f583720bcc1058063012634a41ba8d1702ce331c08081db203e05540ab8d2b06da14f425d85c5203a3ffc3e1909b1fa63dd438887b5056a3be42d4839b02f207d21bac1b90416018c04084bb097234ac6918375198e04040ee855b02ad0dd610582f307560ad439b876101fa0ddc3f681e51e490c6666f816d196108c600a804700823f1411842cd85e61b42118c2311c5e05b46d64231a1520bcc7fe90d9015641546df816d1c9902ae6a2816d1ae5021602382f30416010400a808501563f1466a82311fc20bcc1058063012606dc0e881cf03a6345c6638d2b075603f41bb85a7210502ae10580ab19aa0c640cb82cd09f50c667e682b081570bcc85480ab1b5a38d418c819720aa0d767fe8d668633058c6ef85df1e2902ae85480ab059b100c0c1c1d11fc102ae7fe80aa810b005402382f30416018c0c18fc519aa34a404282311e050ac6179820b1a2e13941d581c306de0e6c27142318806345c0f4c3ab1fba3e320c1c015008e082c03180ad0306335404281e9032e13ec20190d283d302142e881fb1a56100c0e284bb0102345a0c1c015008e0bcc85481831b5a011671a804504fa139c71e82c72176359a0c1c0152152011c0c190570156100c8734183a1523ff47e680ab85e61b4c28380ab1b0e3c2c74040ab841609f405540a784f2029a042c1b703a2074c68b80851a5502b61798d291baa42a4747804504fa139c71e82c721763642023c041008e33fc05681711ca1045e21184210d3902b60238cff008202b407780e31d5635ec0b78e04815b011c67f804102de37040b48dfd0202073c0ab85571d4e02b42388eab0bbe06bc0fe40ad8082011c67f81691bfa00540b78dc10202407c75681cf02ae155c75384c51c6e071429e805f015a10b474e40ad81260bd404086e50026021e3bc8456810b12ec04040479f8a011a040c09305ea0eac7f9404780823704023816d1ca1011e00a90a91ce6370471b82091ffa35ec7e4875d1d39010600a8087008202fc05e8081008e342407580ef01c6394c7608d7f0d9238ec08b8dc304fe0214181840303a208c42ee819703fd021613f82071b863ad41af836f07420962023c081008202ec05e80bf010e00540428e53008e03cc76080e51afe012418c40479ca638ec0318dc3215203ec0cc8e79040e011402386e90dfa3e6435886ff0302145c13e820704b2096c2f4834506de0dd488483ae810b3f140438041010202146bf81e91c7602f405f80151b8606740568303080607440c1823181f6081c02386e90dfa3e640bf906d04b107a613e844e815b020471d80851afe370c02080bf010e005475a819d06de07a2042cfc5002a021c0208081046238ec05f8dc3010a0c0c76b84031cf2081c022835f015a065c02386e91f4a3e6489482591c060db484040ad840e3c843608e03058e02b4894423184fa045e79e8e78810b3ad41b78dc3010a045c0cb81e9a15239e4103804704b23e6437441179e42401c3608e031cf20b1c80d8207008a0d7c056c22d0e461be2042c1b107ee401c3608e79065e0ac2040c041017a02fc0438015010a03ac07780e3015a38bc7238d6701021b246d64081850a) (ReplayFast.packedGroup 6 0x127c6ab42a78942128c708408d811a1654051c53d0acd02862c38566811b14f406980cf1b3e17044438d2b0056006404c8dad08c63bf40fe8dbf1052050c6e1808d108e1674422408d838a027404b808d013605e40bb88950fe625242d181e71bc6353c6f48de7054e0aa405080a308263e4a6e1cddb02e232da414c8250b3a20a26dfc0991b7e370c83b88249b87050c6f68171199537060bc8dbf9bc20dcc71c4db58d0e14226d6c0d1005209bc30f82769b3f16246cf85891b4d35366a683731abd369e3298d8c9b3f2234327889691b7194446d483b90760b1c00c802901320924424822b1b4638940af8ddc9b2b36c40cd8d369b27067c6ed4d919b22088c115887a9b23215411288b29adb21144a882ab1ac3026c6b08d6d033606746da4d6d9ac2025c04d8d3b033235b26c6c651123520166c68d91100a047c40e4d91823604644534d8d8ff220ec08e88409b13365c698819b1b3111fe21c82ab08fe3ada6c3c7470f3d1bbe04b80270032026437781b49b0b025c04d80991aba38c41658e32806f00dc03d4d838c0a1a724b6c0970132389c6d2819f1abd235e4b688d69ac3025c04d80991ac238a40cf8da69aff20dc32888489af7025c04d833305c525b632586491235259604e80990a3a16dc2c148cd813a026c814489d913a25b4326889a913b1904323889c910f2334443496192c21924321896c92c3258432089649ae708e41724d678ea21b32466c651119934b6334868e9a57009c06781549a2f0c1c10a82709a133df40a24cf1851e428a66ac301041a0a3c1384cc795de2b9421a8ad69963086c10e869c946f024c1758ffe93570834149827092d712fc209845d20fe121a4b3c063040e1ac24aec4c3082617f422e49598bfa116a4a6c0fd0e0524ce24a85890935247604a84c10f8523c617c81cb0ee508b613f8207045923760eb83bb0319212e0e880e09017074c07047f589b611a23f6c2ff05b21f5610782bc8fa70744181840307e91f1601786fd0a3204ca3d7c05b09d11eb638c80e101320f0a3acc4a1093e3502158c2b108ad1cce26d86a6874312e423883a108b518462a984230d4e1844232472d8eca1cea392c61704ed1c7e18183f48e3718ac330471981360c2407047138c723cea07cc0f901fa34ca381c0611f611bfe02d80328dfb17b434e46f7a1720f5a376c2eb06361bdc80b46eb85d6082416482ae8dd3037c13886d9803a3c0236bc68506411b560ea810902b91b4e2a986d189b211a2222c4d308891b260dd8fb702951b060eb83bb06120fd2356c3bb0e71196e0d784088277040c0c641358276006c09a4445883e119221dc43b003e1112301c34b078517ce1a583688bd30d241b445cf85720f0a2d4c7990ea915ce19a840a8a2f08e4169408f8a2e15cc04745a7864e0382047c5a7011e25642d985b50fea02342e7868f0d520c0c07045a7811e25642c7891d0d4e19a432289668b3f19d4070457392ba19a432189668a2f25ac324895c87670ccc205408f92ba024404a864f0c86192448e896712d616242cb85930cd2253442589330d52138c3d6870f0eb2023c1d988f0876b0ed47f187088a0f0ae431c43b38122024c1e383b307ba237227dc2b9077913ae199868e89cf04b41b544e5865e101a047c091011e068e0f681a289c714442b944af80c61ddc7e78f750ee6002c12d44ad812a130c3e1446b812e0382227c60308931f2c373405580aa02ca1ecc3ab07b110be7ed8770885b03bc07180ed1b09105622c83a1a11201fa1bac1d321250d7603085450fc63cc40a6431985de0ff41e842dd8bd618da16bc2ef07fa3ffc3b183d0859b00f423784590563422403e4231809202ca0f4c109205d06c614e902a83530dc40a2417b8d120cea092c04f208d02b60e383770289021608181cd03520632022c243048a0d341b340418592082432d4015802a01040228e9500e6342404281711ca5029e362807e810b01cc684828502d205bc7018dc3039e04040ab901f0a7a155c7618ebb098a0b746bf8037014e038c04240a788e23b0434685df0a16165c0fe408580fe1b143b78457081a103c75b807580b243fa039c2a10115011e048806305f2070c7bb404580820054023808501820114039807501d603bc07180a71c5e399c6b98097024a05a42278de91cae040418180cd075a076c73584cd02aa055c730836d0a7a17f48838ef8814f029c0568d6705ba05bc6d640ad82f60b740b4844f1ab202b46c3417b8742073c056823106ea3f82056c1cf0157100c7f040a79b220b7420a4045810a01140538cd51c5e03941ae40a7808a0214060804705e6010400a80a701563f1466f82b101ca0c0c0b38c9b0daa331c04b810103b603340aa87dd1a5a0db46918ef90bfa1b5a055c2f3063242a40458efd04f2012437580ab01ca1bb2053c045010a01040538fc519be03cc69440a7885e3ff418c4045808a029c7e28cd4814f029c022c04705e600540568cd51b5a42a402240ad808e010400a80ad0bbe05ec20181d1040105ee17982b121523bf4024808b04f21b4a056c01502f6073c2168085002a010402380ad01d20bcc15890a9036235dc13e86d2836300540208047056205ec0d884eb1e4105ee042804102f603cc0b38e1a82f705ec0f48fc519bd07a60bd80a7808e010400a84ad014d05ee020817b1bd2))) (q (q (ReplayFast.packedGroup 6 0x356e41384f51065220e43184f511050b3620782cc92b7232c129895a9a9f24c412988c2928b21bc46282531289267645a899d02da291e0b38c9e933b01a445a8067126b32e40b18ca2916b05c40b781691b3120e61308f8102991fde41c87f681af036406b88b5126a164c2814935933a257c49a499d81aa25262ca81fc926b227c4b6856101b203544038935126f161c2e048b58ac2036406a806d00d601a403382790c3e188428488b5127a3bbc7548e191a4a0dcc403838707c61a941008ef11cc60bec0dd80eb1efd22d606c850901aa01b4034806712be08040fe8929129222d470c81691a4922d60348067126e11344678143071a332445a816f025a368249bc06b00d2242c45f8935126e050c3528dff0bfa388a49ec82f1026113440f489f914224a442940d7948e03644ce893d0a0624b434686a90fc2035a429c89f10a61fec1c5880290a70e341c98852913f201c42b8399113d1f863f0840a81af035c06a8021002e22844b683f5069635361b38a698b2e04ca4b6c06b00d20d241c248a192da228442e839710a522861cd8399114124f606a806b00d224f41c383e3070a08041a4895f12db200c3fd8395101d24f60128017088201ac4b6893d0ff620ac409881b050a10dc752496d804a005c220806b00d2019c4b6499d804a005c22080d901aa01ac03480670a122672523c0d901aa01ac0348067004a005c3108509088226764a9895f040224a449e896d9992340468f8373117e230c21b88ca927b01b4035806902d238846ff8e191c2211bc45f893d0d4a24da4b2c7cd0f7d257e034806712be33240b38ce092bf05c40b48dea92a720cc4a8c6491055253e67d828d1d2d252e4888649120d25264a3864912851db634f876d0a8d250643188e1072a228a49ec06d00d2019c012801706e6332470c8e23050a17f42208e1108de218c30f890a926f01ac49b837106e63a7a49bc06b00d237fc1b78e0a926b01ac03486a7125a3ac41b98e20925b03646da492980d601a41f18386924f0074137491f8d961dd42388457000e01f218cc1bd0631245e1768f40922b05a485e49138d66096a482c2c506a20efa47ec20711b70bec12d48a5a16e1e4244ecf2708c9226e30789aa9133037410048958832124a449cf5f04dd223e2b58184911b070407e814c911701840e48ffe9113147c213869c910f041400e834d026121a617982609093071c0a648478c8a190c63b484389ae18bc2138494907f20fc4218977023a29a2421c119023e282a41fc9bb148e046c5bf47f78fee206c08f88029073210c41c811d107d210e08d8119114921060348157004e038241dc06b04e200a40704837933a02944b945e7868a05e47a845e58bca179c639452d814a14b2412c66f0d4d20861f186aa9003074438c47f382e2172a296c1a70e1a14b22d1c09d0136395223fc08d1af6188a155c09701360cbc11c82de811b023446d8888811b34ac443808d0b22158c1558893106e025c013801901321594099888f1002046c0a185db1b110aae2c88d2b0556158c421802b004e00644248565108204cc3fc883d1dfa11040a184371b3605bc66142ab9b5a164469582ab02f2009c00c85650266176c41042ab9b5a158c2c8809d0136026423f82ab002a1594695809700560064220858f0b0a176449e8915104a050c153447f804e00642c685db02663582221c4090baa1aaa21ec11b1ea502364438d2b01a6025c01580191b5a110c23f8595011a25942cb8503087a1fcc49689051292245c28884330a52168c3ca87a70ade128415383731d491fce69588871b5a11fc2ca802b0032165c21e80d30a0620ec3f988471b1a22323f9c7f31115211e2778433108b3a941b98e1090771fcc44748299be60dcc738408d811a11fc44987f38b2e369a23fc443011a36b44438d2b08fe161c2b08829108511fe6bf808d1b5a221c69580d3019e009c00c87f303fa04cc4108179129211fc4948825120223340f3811b12a6142427a8dbc9053034c0678099127a17046e047f39b5a34ac04b802b00322594449892711fa162448980a5086610f42d1cd5706e635e2221c08d01a6025c01580190886161c4b2858b1126250442189270b1210f4281891311fa029421984ef1b15110e04688871a56033c01580270032110c2d187f31292211449e8561125207f40998825120211044a581e7023610dc6db47f39b5a027404c809b002a033c01380190ad61fcc0fe8133104220dc3fc883b06d6102c14e80449043026404b8d4d12da0dcc6c98d968fe7033c00c80990ac22504421882103fa3bf40f38dc306e6389a2d1c0cf01360264312847f0b4615844498941108620840fe82ab02f2079c71445a39b5a033c01380190132191c41b817903fa04cc4008efd1b860dcc4b6447f819e009c00c8895127a15840fe81331ad9110e2d1889d0b46165c2ca859b1b5a221c69580d3013a00ac00c809b00520264310861b048a119435386550d12102c0d7856706d615742868443113624dc4188951002a22e46c8856b023a368a221c02b0032110c1a287f308fe20a449a447f813a026c4148899123e11fc4af4829868a1a842f3844f04a6191443447f39296253c43985e50d42094c22745a38b2e0234695809d013618f42cd80d30b46369c44945a38d2e18442ae42a98b2a159a153c2a71ab6) (ReplayFast.packedGroup 6 0x14a272bc5451a91395600e873e9ca7027c0d3499f8732267a592c05301711d1e3a383608ed31da45924c7586a20f6c1df4b2598ea19443278b2498eb2cdc3298c748ed3191432186471645068e387876903da0f0c1de8173078e068c200809f06260b8a728c3eb0d5539365cc8b798c9e2de2725c41f09a61252724c1ed03ca286a70bce1714b5391e17f82c49c8b007c1234e41865e0b9a71fcc6b0c92319a71ec51f006538ee2d3868e9c73135c18582c50062126a71bc38303aa04240c74e3587ba1aaa719c2f9122938c61ca8ae09c5f148434e4e298a4205442ae4e23823e04744ba4e2180b611023ddc7a70f75387e23186189adb047c0f68d6d1ea51b2603086c894df29b43248a6e9c3b2e443248b949c2f079c4fa4e158666101a709c215060e0b120ffc1cd03fd0ed61a183b503492e7e5cf8b990c822e6a5cfc6490c862e7a040c1c30101382e0808fa8923f03bc48f4915850a245236bc0f50dad23c603188f0874303bc1d04e0981e23e6a1aec1c906b90f6617a83d89c0f0bb482246bf81de1afa01cc0392075223e0e2888e845b00ec1164959898e2562702c303109506a60e381a8855b0bd415647eb81e21faa3f4c4bf0fd11f9617b87e48fc701943f1420f80b6083a6d6c4b71b59356e0ec8d5a8e4b0c3c3924d938c12364a371c3070dc5380e02d843e9bff3af475c846f1a1537f630e84649bf717f44894df989ba0c2c0704df589b244626f4c3510701378e1f186a89bc30c0413a4ddf805a006c1234ddd841a09ca6edc37318f137667be807c9baf1a6c1c24dd186960efa6e3c28f1ecd371616490c49b87135c18586330d01244e279891298f3081c13e825890d3082c4344847908e31e4325864918e931e64238c850c9e31e2423c641108d37061e182d91e8536fe21c843715a936f610382f904b1083e14e82d9041e0912074c0e9097a3d226dac5ef006536b6208849f0901369e30584509b3f0be41b78f3e8b0304442c081949b3305c4075807a9b2f17c424586369b271a5c14b8f5f060209c26c6c01f08c5236e2fe88da92d301a44b4846f08e238426bfc5110a5135b63cb87bd0b95252e103894a9acb174c2b485c09ab715fc0c74d4fa02e408451b4ce19e621172660c1c9194315140a34c8d85f60bcc75f499d99b633842368cdc92d301a40338cc312cb11b466447d986ee1f624b1c0ed05060bb43e187030d8a000c03d495b84163d024a6c2f31fa10ace13f82b2929709ec48b49458a7635e24a0cd2909463272495ce5908e23972488c7751f9e3cbc3b98009028d23d63c1872691d30be483748c19a6a06ec698487d90fa38b40ce8d7090fb067c0cc8d6490af17f433146b183822532289c69b0ab9035e06b8ca3190e066c65040d781ae32340ce8cce81af067c0cc8c8a80bb21f402e80d70a26188442b88c104aa0e4435848c181ae017443e85130c42215c4b686b1072e22ec27a88ac84ab095446448a186be17da42bc8e909ea23ca289c05d0a26215c450896d100d215e450896d10ad144e02e851300ba230243ec05d10fa22fc4708879071e218a460c80f11070e3c3fd487d92da01744a088798c42252a42bc8bd102f0e6c42b451387220e4c42e44f38026001420a405d80ba035c2798827102613bc2c9881689e7144c279482f8d4a1a3a289c05d01ae1ac43fd82850a251ac63108d5b1025144e06b806d00d6009400b881308e211cc2208ea089e70174409805d01ae01b40358067004a005c40d8d5b0c42186c3fd882f088220ac21b8d1b19f60a042fe8d0d0d12348202ec92900b90d1e0368347086311c42398dc8868f01b403381e3995e11b465640a980d2019c4ce405d81ae01b4034805d0152078c238847302de05a46ce853b1c19078e02e80d7120635b4310891109e6164c47a40a980ba035c06a806d00d601a403380a919fa32ec0b18167194e336429d81fd19f604b42368d608153035c0548903117e0e4c1a386b0815301742b080d7015213bc27a843103c6164c46041e38286078a218c9470c42186c4a241e381ae01b40348067199633141b7839319820d1c3528ccd0bfa21f43108968815301b40348067119224fc0a18393198a21d4226861f12ad01760348067004a005c054805d0882078c4648903125610c44aa41e3804a005c06b844103c60d1c28988bf0d63242c036806900ce0dbc1b98cc11996331435285fd1999144e034806709ea144c310885710d610c443c451380d2019c49c88d512c610c621b842f86e6330a1a3c61f0c36220a0f1c1e30c360e4c45f825589ea23520f1c279004a005c22081e312b60e4c06a806900ce22fc27784371182330c0b3859703fa336a0f1cd4f10d5017606b80ef015235fc3f88903117e23e44838d6d04f2187c310890b12221a8412b82550bc613b4217805d007a10c403f86c50f861ac40f183470a2625942e44d7f88e610be0128017088205a403680691c26383423888bf1ada0dbc30f8e0712161a942fe8e148153035c03580690ace14f4054842f02d235e46fc442f88e622fc01e847301de01b4035806902d20e4c6fd807f0972103c362876f08ad02a6035806700da01a4010801719fa32ec25c816302ce329c66c8133035a065c64880e91af233ec236840f0086129422b842f015135e60128017088135b645f839310c5358645f838d1145)) (q (ReplayFast.packedGroup 6 0xb2c175831aa06732c439c5031a07a0c6a816cfb5035140ae304869ca04b0a2403d50238c9a192458e501981ba1412738c4cb1ce140562388d9c9f97006c7e55013868a0ec2808c1dd02b5291e0b681e1116a291a800c37f08093dbe1788f6f0dad1bb610482c90dd93fe669e8d370abe34ea7e5c02f087d3ebe018802f06ae10727d6c1bb202a05127d1c09305d60b247b848ad86e622b27cec215060e09ba78dc30106793c360848fa29d37134c20f90cc9cdb090c8518e698692015c1b34e5b801a004c7a04e438992199271ccffd0545381e08081589b770c3c13a4daf83b6056a5f6c59d0b912f7e25b84f88493016c1244bd9823614ba5e9c12d1eb52f2e26a849288931124300466b8cd618e25dac0f5211d2e9e02f905892cf183c782412386e6048a4abc0671e35255604d830701c10b0625f841308ad087616082bd043a18da494c1091ab5240e0e4910e918f174c78648798cd218e2431c87910c522ee3cb877a916322ec32488b09157227c4aa88c70a8201742ce80a11155231e2a08903118e0e3402e859d0142208a463c54100ba167405088c6920703544948201120618844a949038a8203641cb862111e6142448188e092ab22a440f838d072e231449488e6928b03b403f493f871a2312481c4f512bd138e263820709c523260bc9018915b0dc474d4875823e14ba413c5b70ab91b9e1a186bc814f00ec4b380a68a83150403580670042005c4a286e7127e1584413816302d2059c6538cd9035e04ca373c54100ba01b403580670a8a33f40b488268a8301742cd88ad10ea01b40358069128a2e9c46483850c3e1a6c19f895712aa240c2ae85e3127e1a7c22685410dce1f2c30086550d4d2e9e1b98945904e22b443a80d900da01a40338621120614245d38e19198a11cc0b78e0d128a36725d3c8ad10ea188406c85091206187c4ab8025002e25a422684410ac224fa456c8ad11920e4c41348ad92da22b41cc8826967710dc59d4905861632c44824a539eb6091a48fc4b9123d1b5e17886d687b3070c1ec491186e6381a0c1c59b0305234e3198e388f8b00c43e248d185fa3eba3edc0611f590b5e0de82d682f70c140bd467f80c224422a3c36f1b7914062fe895d1f96097a271c5fd1f3a236a1f6c473007a01f2158c72b0d9601ec002825a834f059448f84711e5e1f6c00880030561069604886b0816f14044ea85650ac62f0c5e98bd90a1e069c5da83ed0b2238d435585850b1e3fe45298ba7078e0f9c5ef8bcb0f2a1e7c08d8179032210cc3d38fe30e1e138c0d283b109420cfc6d78e4300b202da1f6c3ed11a623442da85b301c1069e2b18bd90aca2f4c2878bc30a0227542ed85850b22163c2e68ff917be294c5e58e930f3e046c0f284330e1e06840d385470ad636ec72d80591e8a04ca2a3ce6d094239a21f6c3ed0cfe2fb45f485b117b216bc5ef85150b3615945e18bd320021e8c2a343ed97d216bc5ef80df13aa234c46886a91fba0fb45da8ba70b1a16445e98a5317e307943864be98d4e0c44355450197e22f2c2808be897e32fc434385d30d4d403611c8364a01719fc3545003869e0d9a800c7971ff3163c29484331795167e339859e9feb08e47944bf18c962fc2386c511023614ac3868f5c9fe73f7435486ab08123fae2038fdf860a202a7eec3e707ca03827edc1ed0b913f5617382e5064a0b127e8c15107093c5678a8e2e9f9b1a641c14fc98cce19c41624fb181b2140a73ec51f085119b63368fb10d1d39e633386389aef35dc73e82cb1cf13e4604e8f909f7b077c1df4fbb85fe0b027dbc0df066d3ec617f83050c713ea617f82bc9f4707540ab4f9b83aa04240aa4f91883200ca0c1c4c103053e3e27f868e9f1b0c241624f8b8c560aba212c42509253e261c2838103b6055a7c2c30d04e13dfe26c84649eef15143584f7386920e027b5c3490d393b466898ecd08de3b427b3cf150d393d461c28f49821a1a7279ec12700653c9e1a6834f00653c561a98f149e43154434e4f1586aa00ca786c4cf0a053c2e187827092c7018c4b14f0389de172a77fc1530ab93bce7448a89151a0e444bf4ef1820a041c34e4eef86aa0e02776c20103693bae7088cc308e23832773c41708cd3b8e76b83649dc30fb476fc6750d512c0e3288b029dbb1a746dac5ed1b693b6601882449daf08d411e80328adf11f42b746fd8a3e1bf276ac5bd0d4d353e1758d4e965f19443218b2e9d033a043554ed380ae428a59bcf571afd191e59b86410c8e190c59c4e899d120e5c1c48395130130b66168397142d3b3e1cb897c9d8b165c3b44ec3844a25fa760c39714453afe1cd8ae29d7b0e4c4d64ebb8d5213743554eb989aa1702292c0310a491ea63d48e9c9d6f28041cd8adc9d6b045c8664eb181ba140a756c6550b361a9a24bc4d5092d3aae28f869c9d4f04547ad47a98f521e646bf4bc587122f1274fc4d509293a7628885709d2b055c1c34e93892e3a4626a84d70d4d0f0604c809b07813a3e06782010ddd3a26744838d07322a92744c9c307162612742c3dd08113a062e084dd0d5139ce1f583829ce3106424a4df386a20fac1df4c8586a20fac1de4b3b9d0615146f94b37967619343248b3697d32fa43248bf0967732143288b3a816301440584e6b87860efc18482be9ccf0cc41734e618456089c53b4e59886e) (q (ReplayFast.packedGroup 6 0x16964ad8d3d01ea0a2401d807f0d9e1e4c36687450d8a1dbc25a85a50bf2429c6a584dd09ae35246a28095058214f42a28d311fd63c341bf8d331a7e070c5ef50a79a7a0a2407a82f121f21a1468b831f059234ea2d2c4b501ea41746a284d71a961a1427ec5a509f941be0ae8d309d3f131474f8d488e6301cc69e8efd213e3504398804d1a6e416c7518d38a0b709ec83185fd0eee3dd447e4fc980e634f27a0c73105813a8e14c808a8e6314f47518d31039e1cc2751c53d0a8a35242ea82a90ba11cc639881569caf019c75180e11a62074c72b4e5581de01fa4adc47108da43c464344e389c643dc6434895859209ec18f45a588e2131c3eb905d08b6416c6a285a5112a352239dc62b0dd61cec3b2871a924f249c780472d852a3954780465d85ee0abc396865e8b03345c7ce806b05fe0dfc32e85811a61197637c87b71f3a345c2fc8215060e0fa40ef833d1c2635243418fc90c4a352c264865c8b030db42be833d0b02075c0e88d331a6a1b060b38ef48b0341f483782408afb0db41f0840307b634d42c081bb02ce03e40a2429b91ba34ec04d857d190e0fdc1ff8d3d06061b0469980911e7e3d041b982071a6234dc1d6829b05b23eda360c30311ba34ec033809903ae0384360836d1e7e02546a284d504820a8419e48dd8126256a2bec06302e2443c46e90a7012602441fb836d1a761b04699421180b606dc0df81bd037606e46a48d3f1a6234cc26785d30aaa01a404c81090b821b542be837b042243aa46ec17105621c5c48a81f11a62065c853836f1a7e443c04980911a7634cc08488dca21f1f0c7a086c5000a3662886c093012a34ec6a284cb0e31429e12f8f3f1f320004853510b84f6441e1419103a1fe34da880d0fb21ff3efc64350fb81ea0bec1418ecb88e237ea738c4a71ce13a7e25f84b91a8a351c04e89569c07129c6a046ad85da018c7a08fff1fb2081410587b7058e34ec32f86ad0e7218941db8e6a976b072c0e18d490afe34ca488c9111a6124a60dd81b91a6234cc2cb8928912b12e470187cf0f023f3c3c68459176a1034009840f093a22546a04e0385e21a1425c8662912b135404e82f10d0a12e444a8e9f0afe18946998e030386070469b8d3f1a6243ec69c85fd04f6197c765825aa1f701a40db830d01c1416e00682f10d0a03d425c80650dca416c3b286450cc143e669e90f785e203d413c84711bf634e434284b9052634dc01d807f0d9a1b3c3a28793063e194c5da44e384f20a6414f8d391a6e138c879c46d21e3427c6a050eb883a00ca874d0a904fa34da873c55708c5418e2fe840f098e11726fec53d0ab637f46a485090992072c83150e581c2167c12084cf0d1d438e1b28f5b186b015c0994a1f986a2e5c1cb8a1ea18f26946f8c653140d268632789a09aab0cc48634d518a9e1a72167cd51059e0b246aa4d519aa20b2c6f850e182e205a46f24dd58eb23732251d0e11baa128c6a350e1894a127c6a24bdf85de2e9a452c0ef114a2f7a86fc01f08c943762d98240a1b713243e1478f893e2f7c315878f0f06120a86cc2850105435e1b687e497bf127c5ef50d59a2e335417247ef89921fba869cd1705c91c6e17b871a9fc70f0c0eb83bc9f27270c51ac9cf03da25ca517cf93146a07bc0f38a2e946b2b340f28a349f2726444c281ed12dd2c66087818c948f2a347308ace926b193c58c48b5916a291c49a4e2d886e2d22712c1ed1eb936c6288811b0a5535ce04b809b1ae536962d189609b47025c04d82e49033193c40c4d958b0e009c00c858b026535ae0bc8e2c8557180c155808c9ad336546d14c959ad238940ce8db082ef034c06785870aca15842e0417582ea05dc7c94c93833a35aa43ec87d1b49323e6498fe3191e0b2464a4fe385960b3c6754f3781a2033c04683f49a07027404d863c99ef33dc3158d029a0b0f0485b4ce99fc63cda301c09b0132180a649cc9319d20b5468250d18a3a160a66ec16719b90d5e018802f06ad431e11c82e0a18716dc35342bb9e523d6402b82ba97cb1864370863697c72f8c3248be4a183194453950bf8ca2266a85ec5c5037e07da85dc649169142e64d489c9023e25ca85bcd7b011942d64dd864f136142ce2bf8f18a163081c13f825ca14f1b1403d509d84ee0a8a84ac5bd04813fae0aa802d04ed3dbe07a8f6e85770ae415d82449d0b0f7475d86ab0d523fac742508f8c32224c1bc869ca113154c3704893861a224a843ccb1057d420e00e9114a10319dc6f14f159e2a00ca83fc3e31042378c20484071fbf13747ef50778cee1a9a839c5bf0d5541be26e84d505b93ef60ec8fbca0db1474212506580be01840328cc4a0c307040dc8cb8a06340941449030a0b31a9c7bc86a8a0af16142c8818e8093012405a4f4f9e8e143c7a74e798bd639e282ac6891b85199e33382dca09f0dbc827505381360c2c7fd4d5f833e06646af504f85f2097a6fdc4c71bf5412e0de80f30dc938ae18582c49b6713342344d6f9fba1aaa1efd01107be1aa26b1cd63033a06646b74d639ac6067c7154da59b4a350a585cb0b1a7136ae14a90009b4b36e40cd8daa961736940cd8db28447412c5a482231615412e113822515fd243e315890ea04b00ec8125049807601f2823c28305614116015843ea07b32c415e489589aa225281dc60d04e140e63a2831aa06b) (ReplayFast.packedGroup 6 0x120a2bec2971a790a6e18784db0d0107c607a8d3501e6059c03381f10bf217f46a584e31a8a135c04e83111d6603846a481d70a8a34cc04887a50d6234ec17690551a7907c610380f51a6a03cc0b381bb00ce09743958f2f03e2052c0a2829b0a8a03e417d8d4901323acc6a5437986f2168469f80f51a6a059c0dd80670afa34e437b872b0e5e3cbc3b2814b028a151407c8d4903b21a942e984cf1e1e352c887868310ad1bde103806711b631e477c8d4b05d20bb469d84d11a7a1c6415083e7208515f607a8d3502ce0a6418680f51a6a06ec7cf8f631e02255c6a0801d1a92103c13885450bf215f21bcc5a11a7e03d469a8167037609e413e82871f3e34e469e8125061a1cb47808d411d3e0db400e840f04e217e41bc8d4712ae35242a2857d99c2052a1bccd9306f21a740928d41081e0db41868e9f01ea34d47cf81670376019c271846d1a8a11643ba8f2f029605142be854501f23c6c19b8d4903b213542d345a181ea34d40b381bb00ca0dc42d08d47097203cc3a18d390ea209e41438d3d024a0c047808d41003a103c23682710bf2183422c8d4b0eea1de417e8f2f0dee412a3a8c06501ea34d40dd8167097203cc3a18d3906e20fec0f8885f0df21d441d1485f81ea34d40dd8065029605142a2800901f2352484d809903b20bbc17e8d3d214a352a0f8c0f51a6a03cc0b381bb1e5e1c5c0a5814503e2151407b80f9032e35246ad84e31a891d0e1b8820704fa0be412c872b1fda3cbc3b986f7801205122d0c37101ea34d41fd81bb0b4234e4103827d05f21bdc12c47318ec20f5a1dac0f105de0dc41fd821f02ce06ec16382df218a0a943a0873d0e863ed43a6875b0e2e3bd41ce83d1076a07c22d0c37101ea34d41fd83c7043e06ec2d085e90532428469e840505de34f41438a8d10be087c0328a47159e08ac16f8fb31a2e131c3068d4a8b4303d43968d3d080a0a1c14c8aa4863b0dc469840f581ea350c2d0831d1a7d03d607a8d390532448400f8f0081eb03d46a58da70deb007c77e40f5811603d469f82a11a7a0dbc39886f51a611cc67df8d37011609e407a8d3f0a8e3fb43a082a11a7a0fe436b8d47099a1cac3da81cf200a3bf400f8dfc863b3a8c69c831d011516863988d4b1cae34e4045829f054234dc69e85a109a209ec6a34f1798f234da72bce5705323c0272bc299003a0c34138860f0c1a350c3988d4a81eb03d42d04dad888a35123afc11708c91bd60e382ef07f21bd464380ed02d20a348348fc08deb071c7df808b1a6e36b43af86f49b5b09e47f68dbd053234e237ac2ef0dd30fe41eb431d9f7e34dc13c85471fda1d043958f2f0e4e3f4c1508d3d07f20dbc17c87311a960c7469d809b06161ba406e81cd039e395c8958d328dd30c2c04d806720a6351c13d80e0863b3efc69b82c90dd6190418e45a180ce07442d08d430e62352c188908c8b43019c4008d3b1f7e34dc04582a11a7a0bcc1038279049a074437a82590e4e3f4c37590e71a9618ac6a2861f088903d607a8d390532183c37440f589a6133426c84b500ce07448738d4b1f920bec7df8d37040e09340318d45012a35246a3828101ea1a1484f8d410eb21bd412c87270e5e3fb43c187930ee636b42d08f16a1cf0c446d384db0056038237ac36d1a720dcc37a8d309e73352c34284bd01ea17e417480df0a7a439c6988061038e003c69c83071a7628dc3db8662801f071c030837710721dcc7f38fed001e098241cc009001620e244ac68501ea0ba418683091a7234ec880910b1a6e253479c8894a1cf118487349178126082c4a59107122d45161748301060634e469f820b06ee450e1308f81111945062a98d48a27f0b7c164828914f144f634186850a12351a89dc1bb037a44e6698913786fe34fa7a4c10b1e9144d610482f304fe096a7bdcf7b00fd44ce0b2913182aa34c2837c53d0a8a41ba0f4c1c9038a06fc6988d3303d234d2897c5a5190d38a6087869d005e00b4186861304ee11443528e28a25b34c40b4814aa257223469851258c4a0b126edc53d05f644947df8ddb1a6d44963958f2f06e6052a890c60f0dd2119288ec06701c11b061b6837f0d8234c288dc4710ba6351a88cc09305ea1dca88ac30f01c1443e17682f31a7a41f469d50f7898a131c7b78d48a1e70a346c98d3c8dff107437f44e392b6138a878c1b7037606e46988d330aaa04240ab44e381e6019425b809500e634f43c684e30ee606fc0dd81b91a9234c469990eb8212407a36ac1dd02ad138e25b8fcf058214f40798065012a1e342718d49037e17142a2909b1a621ed47868d330ad616aa271c4b708263f3c22c82c10a7a138c0de81bb037234fc6988d330daa0dfc69c85fd1edf1a946a544e389c63d067df8d3689c7019404a84b70626104c7f681e109c60ffc1438f6f158e352c352840489c709e414c84e31a72352c2a38bdf8d4a34fa3c6c2e905d60bb41788d3b1a72352c10a8299207509ee13d820705da12e403280f509ba135c6a48d45012a2f7c69a81bf0b8a1f0c3c690f31e813fae1ff81f69e8312e427b909f0eb12f7e04a84b900ca256c7a087771f9e3dd43b98259039207141b68d3103d234ca2d2c95b00ca34f407a8289007601fc362876f1f32169469c82ed040e43ec12c8d4b06da137426b8d491a8a247416081c9038a14f469886d51a65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34e437c8f75050a004469c8377036e036c4748dbd1df203b469b82d19a7634f40d8c2d90361098e345850884533df404141a983a2076c69a81651a6105d665882c480ef13046d64011802201dc69a80f5039e3a7c643407780ee06a40b8801180ee00442be415381ba1422008c011028f03c407680bb9a6a03d4643401180220ffc1fc8d3503a234fa008c07700221d047f481530351004605d80770022051c6a182931a6e183c36e8d3b05d641320a3c17504523e9403b801104c634fc177831b05260b1c1778c8704521e043ad80bb036e036c69b814705920dc469d8d31042a1b7415f81dd0bf218343128d491c86352a131c1b703b6075c0ef8d3101f232846a442298d8a054c0ba8c8684430bac1648e0882eb0a6403b415380ee0a5c1498d3d1a6e03b481240bb80ee0a4c03b8d37017615f20a7c1cf039a34c477a8d32817702ec643803b06da00440db80ed00f61b143ad8fa50296051c69f414b83a2076c0eb8d351bfa34c20a3c0ed07f20bbc81883d1058e0b240a740bb80ee099c1b681b701ea0a5414881471a6a34dc69880bb1a96054c37c8ef5029634cc29e81d70fea34fc2d08d4282a734f469b836d00221d8c3a283f31a7e0ed418c8dc5029f34ec1d386e2828f01dc14885e904ce0db407a8d35052a34f41ff80f11a6e00440db80dd03b60754800837d02a634fc69981b5101a26b44f789751d6a20444fb82ef1a8611542298fb305ae0884114817480ef01dc0458c8680ef01dc0e78d3502e2051c03b81cf1a6a03ac02f81dd1a92075469981db1a7e00440db80db00f61b1436586cd1fd23fc43a78745029e09bc7ce8205041a34ec69b8dc522320ab469e84c909760b1c19c8d4b0d16351a0a7c077039e34d40ed8d3f00220db41fd83a2828f01dc06d80d5019e00ec01e8d371a820834137837d029e1bfa03bc08b00ed03f60b48c8680ef34c464380fd00ee34c207ec1691a6a074469f81d31a92073469980db028e09c41378f1b0bf20db46a58ef509920bf437c80fd0ec61edc07686d8828f34d40e88d3f039a03e46998205041a085469b8d3b05a20ab4816873480ef321c00880eb02ca01dc6a58f1b041a085469b8d3b007601ec36286cd1f4a1d140a38d3f1b8a2a920a3c1b703ae217c07c814680ef321c0b280eb002206dc468826300ee0004001803b0fb634dc17882f7113634f41f48d3a80ef0594008826301d606dc03b807b0012342203bcea300be00440db80eb04c63b1c7b68d3305fa075c69f404d81ba3634780401181b609e42c08011124e09e42c0801100ee34c4780804d1a6e0a1c3968d3c8b0309e42c08c871e02013469b82871f9116066ad807784f201dc6438169002101de13c808a8023036c643801113561ac2008cc8700be06dc06d85f90c1a183c6a58d43098e004469881db03aa073c69f8d331a6a0bf404880eb059a40747ff8d411fa61edc331868300ee09bc7ce82051a760ab41638317067234f203bc0d5019e09ac145837d029e1bfc69b40118c1a352c3078d43098e18246438581002235240ef81d300ed160664380db04de083435840779cae34d2008cd430a8a352c2fc81b701ba0db40a586fb1e5e1de448f87e3051e11746a38d4500ee11bc206800d00221f6c6a082fd05e20bdc2538d3f1a7a34ec24a83e10b02423a78dc0db20752a965528d3c9d4705c469a81cf1d3f05a46984d5b9a62073c546c1711a69234626384c90986350c6a490891a891b664688d3c851f151422d40bb84f202ec0e88d350db205940d4c299190d02ee14c8d3f04f2321c14780910002002405d8d33039a34d40b2807b0d8a3e940d4428f990e05a46438d3f05fa2a3469a81cd03a634cc6a484c91ab600ec69b828f01fa03b469e4d5b83a6352426482fd04f201840db8f6d01da15f2546cc871a7e0bf40db80eb052e0a4c69e8d3707fa40941b88fee8db3075c69980910532321c74f8a8d0db2356a546c1df1a9213240eb8d33012203e40db80dd01b6321c0758e9f1eee2a346a14e9f85e215f2131c36d01b609bc7ce8275041a34ec69b809305ee3a7c36c8263190d3a7e1b88d3e9caf09e4643889b0d612a9630690d31e691b2633f86c90126003469d845d0bf2345a44dcc8701d6036c1068aa5113626ac6a185f90c1a352c26382cd1a82016c5294dfd9f8e34ca6e1c2d90671356e1068d3699c338bc2314aa583c234fc6e38d3d080a0ff41b889c281fb03f404881b706e21f6a1f4cdc707d21fb2546c091034a1b7c29e803d0fdf403c6a046d983a2077c69a87ef1a91098e13186d892af3c04643485f8c1a14f401887511a86215e2a287a58d4a35223a8c4db21991cc60ed815c8e5b0dfc07a872d2142351a396c1251a8203d469a837f1a7e0fec89d836d0e62183c396846d1a851cc614a8301212e09c2396c5f90c1e18346a18d4b0972103c17e84590e621dd237bccd50d630a2c69b43d381de05c485e429b84f20c3c2708299052e0a4c3068c871a7a34dc01d829b1a8611c472a86c50d9a3fc43ad876f1f4a1d141e980dd0b490f4e643842d1a7a0c3c34086250dd634ec36e8dc306da351416086b11a620dfc69f83f905de0f4c18d83a7058e1b8a358cc8700d605a42a28ef51a9234cc0ec8954853700ec30684e109b63c1414d8d410c4a11cc72a86c51fe21dac3758d3b1b86351425184b70822) (ReplayFast.packedGroup 6 0x1f0c36281a9036e17f469c8cd51a6e00ec37b807e836f024c17b84c7035201940798fff1eea1b943bc847100061aec147845b1a6214f437b8d3921ae056a0d4c06501e61b943bc8471000617e435d828f08b609e4698853d02ae056c1458d371eb6377a0a7c3f701e6100c69a81bf1f0e0f4a07cc301052e0ce425c84d50102351482e87770f6e03e469d82f70c56199207cc4d51a8a41743bc86cf08e203cc16c8d37007603e20a5cd3b040a022617b8f8a810303cc00185f90112321c23880811a720c0414b8cd51a2e20ec13883391a6e34ec26e84d5040a0b1c01d8d4b1a8a0bdc31582af0e6a3fa407cc28b00fd02060448c870bf212e40798065000617f46a584dd060a1a0435286251a7e02b483e80e11a76026410580811a6502b617c80691a62071c48a4089800603d41508d351f3e138c6a284d520ea447469c83050bfa352a03bc0771a8603d469a84cf21e2174c2848fbf0d1a34dc69e828701ea34d43468d3d01e21a1c6a582f1098e3efc69b868300ca019c00180891a72255469d809305923f62044c68d1a7a1a1c6a582f11f7e34dc07a8d3507fe081c07880670006236c3958fed0e2e1d0411083211a7644f438c85c31a7e06f40fb4077800601dc056801f011234f420f8d45012a351c25b878d01ea34d407886d321e2182c3078d4b1a721a1403187c307fe0a047f240ad89b2154c2e988c70b12170203bc4d9222d01367ba8868802303d469a8d310376376a001c0111a92000c643814f1a86037477e801f222d00460018c8700ee351c079814f1a86004469c81b701ba12ec7df8efd1a6e007c23285f9015a252c7e44003800601dc6a380f3029e350c0088d3901ba11cc6a08f05201e37d42fc860b0a7a155c6a48d4b1a620ac475182fb001e069469f81d71a65000e03b8d47000612dc6a284bb1a92053c8448d42800701dc6a380f3029607c469a8003190e013469f81db1a62059c0ef8d490b8a075c07c8d33002234e41b991291f5a1be41ff8f751a7a42a469b820704fa0972026c0771a8e03cc0a58003190e053c6a180dd009a34c42ab86f508c501360088d3900ee351c07980ad036e0be40a78d4306ee003c79f853d04f20132056c0771a8e03cc0a78d43002234e406e80950122030c6a28d33083e07540eb8d311a7e003c29e8462800707c469a80771a8e03cc0088d390006024400080091a6607540eb8d311a7e05946ec80ac800707c469a80771a8e03cc0a78d43002234e406e80031a96182c7828d4104a20be417982ed1a7e34ec69e81df035241546a483ed09461714828425180ee351c079814b002234e40db9078800701dc6a380f3029e350c0088d3900c606dc06e8ea305f61dcc7f483ed00fa3504001841708c614f438182298aae34c20f8c0771a8e03cc0088d39036e03d40e781d1190e34c47198d3e81e703bc07980ba83bb03d469a414b8bf2052c643814f1a86037437a8464829717e40a78d43002234e40db80dd0296119422284171a8a350404a803d050a2e9a0a5c0111a720be412b82511a7e06a4114814a839b0a14489414f829e34c40d8c1db03ba1aaa0a7c0771a8e12e40088d3900c606dc0a78d3501e606c42a28d4903be076469f8d3301f20be41bb80910ee61f6c7f68165190e004469c8fbf011634dc13c8dbc836301dc6a3814f1a6a03cc25c81b11a7e075c69981cd02ce06920e6c0111a720bb469e81b11a7e01dc6a3814f1a6a12e407981a7190e004469c90a91a6e09f41b981f0836301dc6a3814f1a6a12e407981a7190e3efc2d08d36829f01dc6a384b9002234e407a81cd03a607446438d331a9234fc07785450fcd01de03b8c8701ea34d40088d39036234f417680f1029d06c606e868d0a12163c80c414f80ee321c7df8d3701ea34d40088d39029e059c69881db03aa07741688d3f1a6635247f68091056223c20a7c0111a720ed46a482b1036202440048d3303aa075c6988d3f029e0ddc1d143b5876a077469843b583b234cc0ef8d3f002234e41bb901b07473e041d142b1898a0ac46a143a3802234e403b8c871f7e3c5a0d8c077190e3efc69b80111a72018c0db909b1ffe3cbc7ba82d1036234c2168c0111a72076c69f836f18f106c603b8c871f7e34dc0088d3900c606dc0a780f903ae1d0c69f414f802234e40db86b680ef004469c80771a7e076c0eb81a91a6234cc0a78f2f2251053e03b8d3f03be35240d481d703a234d4075814f1a860ac46998091002234e403181b70d96410469b81b121350ac626484c11a960ac46a241b1802234e406d82f305da0b420a7c0771a7e075c699809103a234d407581df1a92076c69880f90352004469c81b701b613142a28cc112c63ddc7978d3d05e61b2c69d9041036234da03bc0111a7206dc06e82f9029e34c40ea81dd039e34cc6a48d35012203ac1d180771a7a1a341fd83b50e2207dc2e18508876b004469c8063036e24743e18d45099213146a58d430563107c6d340778746053c69881cf1a6a03ac0ea8d33012207746a480111a7206dc06e828307fa01dc0fb85c30a12004469c82f900c606dc34186870fd6352c86d873c80ef0e8c0a78d31039e34d407581d51a6602440ee8d49002234e417c8063036e1c4438b87c3056213142fc80771a850e8e6ad814f9d46004469c837705f206dc1d1814f1a6a03ac48a43a38022)) (q (ReplayFast.packedGroup 6 0xe8c009840f11b6350413c910b1a7a0ed4312865f0d06049419e814f190d0ed607b802f005a0b141d381850ad212a424c43a38fae0de2158c1091a66024405f84b5018e34e4031909b1f421b943c580cb1a961dcc7e780f7003600b46a282b1058a0e9c4478d4909b2133c6a18d470bfa41741bccefd190d0ac66a28d4b096a024405f80630dca1e2c3b98fcf1ffe1edc31281810ad6352426c84cf1a86351c2fe84130cbe11642788482830312d4017801b090e1214208849d087e3502065c4b501ee00b426d84dd09ae350c6a48d450ad6223c20980ca8183031c69c8063021234cc048810b017e03dc01683c7038603040f582b11f42077425a84db09ba135c3728d431a9235143c5856b111e104c1d58181090d0bde10c869c85eb156c3a842b18182042469981c3012202fc0638d3900c607ac84d8295804e0084001828f896a0382133c62f0d3907ae0108027000603cc07084d11a8d03060848d3303860f1c0638d39021602fc07b8021004e00b40018d4b04ce03cc0708d47099a133c2658d431a9235142fe856b01821f443c38e430fd20606312828f1a7503060798d47099e35242658d450ad603047d087b5030216ac0cb85c303d63ccc69a42679a96042469981c3018e34e40318091017e0a541588fff0ee63dd47e782670a7a155c6a185fd08ba004c83d4267821234cc04880bf0386031c69c806305623ffc3db802f05ea352413385fd08ce350a133c0bf1c86189413342f5818e34e403181091a66024405f81c305623ffc7ba802f0896350c2fe836f1b3e31e488582851a6e34f4177d0a9190d0ac608581090992131c2618d491a8635142ac8e9a84cf042469983c7018e34e4085802d051e34ec1b78266852b352c0848d3303860f1c0638d3900c60244086810b017e03dc017802d0d3a17ac1478d3b04160eac14a82b50c563514158909b1f4206142b48f230d5d0ac60858109005e132425e84c71a92351c6a185590e510a5604880bf01ee1cdc7e98fa1203a061426384c30ad2350c79d8d44851f0efc162426790d21cac3b083d8818f04246998091021a042c05f8003018e0db41bf869d1a7e070c1478d4300ca0a5413380c50bd6352c1588e13098e34ec1d582ef1ffe1d8c79283f707f60f3469a42ef9c2634ec00d8021004e000c07980e11e02351c2658c871a8a43cc3158ac2852b031c1bf8021004e000c14a80f301c2351c26884cf0d5d0a56016827104f20a3c6a18065021234cc063837f1a7e070c085810d0d3a0db404880bf05de352c17a8d4709723ffc3b182f707f234f466a829512b634dc643803b174d0bde0e180bf005a3c941e88d3b074e18c471542f5821234cc063837f1a7e0a3c6a1802d04e20bbc6a58021004e000c7fd42ef80ca070c04880bf0042009c00184c70dca1e2c16880e11a8e131c26584cf1a8a3524209856b0c4e121a168c299190e0b3614b90f8851f031c1bf810b021a1a740a8802f0c2a1d4486684d90d5d07c630a869c8197121c1d39124818f0434085802d205609da061c2931a6d02fe17480c71a9600b406180bf0c1a09da05fc0c71a96030c306835506da031c6a5828f1a8607c431280c3019602fc174802f00360084013802d04e209e414b8d3d05d60bbc69d8d3f0c6218cc1bf869d1a8a34c428c8111082634cc1668c8701ea0a4469a8d370d821bcc3c183790882120c3ac8d46859b05a4763803b135634da063c1f101860ba4016865505e234f406382dd055f0a5c13840c785e234f406182e9005a0abc0f882f71a7618d41788d3d05fa34fc1478d430186032c06380bf05d203dc016836d06aa0dfc34e8d310a46044469982d10bf20b340398c86859b05a416681451a823cbc77d820f0d96351c69b847120910b461388cd504f20a5469b8c87007605a4763428f83e2030c1478d4505a20bd46a542d1805e00b439286170c5e0d5416842f585d2030c01682f50c1e09da17ac28f1a8a134c0f882f71a7618d4017835519c10a3e0f880c308fa0a3c1aa82f51a7e0dfc1d18d4b05e234f46c98636874700bc30b87510a4238a408942f586aa07c4061802f05fa0bd46a58d3b0c2e18c4168ce2f0ea10a3e23e81f101860ba401682770e4a0b720f8c0c305d200b40f88d4b05e234f414782af852e09ba147c0c303e2352c17b8d3b1c260bf41f58d3e83e3030c17480f7005a0a3c26884db09ba135c6a38d431a923514157827706da256c0f88d310a8a240c79882c083e300b406182e9055e09dc084810d06fe34fc48281f085630d54084837f077d0abe30680c2851f0ba40eec021004e000c07040c58c261a72061c003004e0ba4061802101c1030e69c82fb1a96135c6a284db1a86104c26e8d49004209746a382f31a760bb469e82f91a7e032c06380c501860ba407b802d0cf20afc16282d9074e0eec69b8d33040e15ac44787010e0e1ae43dc803b0b56321c2e281dc84bb0bec6a5800309a2443a10cc4d70c5e24ca10bc25d042e08646a8425d8062119a12bc62b1a75094617d85450bfa450a110c4bd098e130c6a38d431a8a02743ee41f185ea34ea023c0630416024c079828506de011c77c8d331fda23c488c8d49038e43ac69841d59a7634fc3628f99050a3aba0dbc283128906a6263806505ee024c0d481cb037e34fc69a814f00060f320d4c47101e6131c03282f70126) (ReplayFast.packedGroup 6 0x3dd405d8d390bfa03dc3ed81739e7e09848858013040e34f422c8d3700f20bba063c0fd1a86018c69880f70042009c00180f301c2351c26784cb1a920d746a240bb805a02ec06381471a7a0c0415740c7818e018c6988173060e0c341808d3b1a7e34f41b882ac82e70bd46a5809100c634c40e080bf00c205cc05d80c721363cbc07e8d4301ee00b4001827704e20db41aa82d11fce240c0898d470a7a352429182f7899e174c2e042f58122018c69881c1017e018405d80c721363cbc07e8d4301ee00b4187827706da0d544818d4905af1a941c140c781fa350c0108027000612d426391151a9502ee07e8d43005a031c18682d705ea34f417b826f06da43dc0318d310382024405f80f70fb63f0c0b380ba85ef0bd469e80c7061a0b5c0318d310382024407e8d4300c202fc3068d4b0532131c1498c870f8634dc362816920490bd601682f5052e1cfa17ac09100c634c40e080bf018e0c3416b806101fa350c17a8d470972426c79780f700060db436089031a6a352420185d504010bd6063830d05ae024407e8d4300c634c405f8021004e000c7bc80e11a9212d47bb829700e6410c20188b485af17e407e8d4300c634c407b8021004e00b400180f3028e03846a38d3d099e132c14b873f1a9235141b6835c818f018c01680c7028e0b5a063c063005a031c16bcd3d052e1cfc158c3550705031e0318d310bf234fc3068d4b01da018407e8d43098e070405f80911ffe1edc1568d3b02fe0e9c0638e1282ff03f46a180631a6202440e080f7017e3f9c2a28d4900c23ffc3b1901d1f2e0b5c1e8817f1a6a0fdc0cb90ce855b03f46a180631a6202440e080f7017e3f9c2a28d4900c23ffc3b1901d1f2e40241d58f25032e0b5c1fb90cf1a69069603183731a6103f607e80631a620694086429186060c2469e8d3b028e0a0c46e41a58c1e06920f8cd3f0e3234ea0eec0631a620084013800303b9069601781a508c907767bc8d3f20ea0ddc69c41a581fa0db40318d31005a037c13b810d86e634e207ec10d09b235240318d31096a07242668d4701e603dc05f84d31a8a02543ed801b1dfa03f2086c01b06f2043469e802f08c6148429e846500c634c407b85531a9207240a68f2f02d2051c2fc80631a6202fc8238d3903e2185c0878d4b1a6613240d2418180fe001412c410d80c634c407b802f03ba0c0418182ff1a7234fc69d846308ca14f42fc884902133e0443440ed80c60c72055c7050ec640843808fed04160ddc1568259062a3c92031c0bf01ee00bc084810b021a34cc04880ab030203b46a5830506220c2c1878d3d1a7e34ec69c81470756018c15882911a860bd46a482f71a8a223c2608f94852302ac0768d4b060a34f41878d3905020c4469f830b1a763abc05580ed1a960c3c69c8063021234cc1888d3f061634ec1d5820b060a34f40a3818101be024405f80f7005e1c9c7f68fd31f2e1dcc15a8185097e189414842b181da352c086810b1b0503b605580ed1a7a0c0c17f83011a7e34ec69c82b10e4e0e8c2fc836f10d10e8e1588727015603b469e83011a720c0c69f82ff1a760e8c6a1836f0fc90e8e05580df215d0ac60848d33015603b469e83031a7e0bfc69d83ab060234e4105818101be02fc07b802f1fa63e5c15a81850c4a18ac148c56909363512076c0ab01be0434085802f005a03b469c82911a860ac40f890cd02a209ca158c2911a8603b469c80ab01be00bc13284648523042469980ab01da34e41868d3f060e34ec1d58181028e024405f8291190e017c263909b0ec20fe41ea4291821234cc05580ed1a720c3469f83071a760eac08583c500363eac69f80f51a6a0ff40a383130dda34dc1488405157503b600d80ed01e309e4141895681db051c0768d49099203c20e1c1470bfa252c7a040f18302018c0848d33012202fc3b98fcf1ffe3dd400180f11a8617f446d8f3f00260db422e853d02b503c605580df021a042c0178f2c81db00bc07884bd098e351c0768d4281e3018c0a38181015604246998091021a042c05f802f1ffe3dd40788d3f0302042469980910156037c01791231a8617f46cf40f181be0c2469d820b11b603c46a141818156037c0848d33021a042c0178021004e000c0e281b90386352469a8d3f1d6603d4702830d1a96321c69e8d3901e2350c87d8d470aaa0f7c7f040f18ab63cac86640ed8ab61ca2063c6250cc903064ad8dfb190d02ae0ee80c71a720ed40638d3901560ac469d84b500c604246998091017e03046a184d909a6136c6a48d451a9607142b5862b0dca1e2c0c040c18182351c0638d3901560ac469d84b500c604246998091017e03b46a584dd09ae35246a281c50ad6104c372878b0c52121a076c20b096a042469980bf0036236c2fe872f11ba1de40e283a31a92104c066c4d51a89030605582b11a7612d40608d3f018e34e40848d33017e009c26680cd099e350c6a58d490bfa071446e40ab818234fc00180f31a8e03c464380ed01d634f40558d3481e303d469a80f11f910ed68858d3d050a43a464342b1896a031c69c81091a6602fc15881c50372352469a84dd09b2133c07a8d4b1a86351c64385fd12b60732158c4b5018234fc0638d3900c604246998091017e006c84d8fff0ee61b947d08f750f6e3f3c3c580cb1a960ac426984d50996350c6a48d470bfa))) (q (q (ReplayFast.packedGroup 6 0x469c800d1a92024469980631a6202fc07b857f1a8a025404780bb1a960c4469f81c720d502ee04780911a6600346a4857f1a8a15a403880011a7203f46a180631a6202fc2fe800f12d634fc31583091a75023e06f8071001a35240318d3101ee02f407981471a8e34f40ee830505fe05346a58d3b0de61e0c05d4071800234e40068d4901fa350c001853d00e203cc0a380c71a8e34f406f85d303ba0c1417f85c11a9634ec2fe886911ea02ea038c0fd1a86018c698853d000234e40068d49012234cc05f8021004e01c40dd81c71a6a34fc07a86a5190e352c04783751a8e256c1428dfa811f175406f8f1907ca06240ff407180c634c40008d3906e601c469f800d1a92023c7b7407181fa350c0318d31000234e403080bf01ee0ddc062808f1a96032c3b9901d0fb63fa47f680ed089a114c0388dbd0302440a038c0011a72018c698806101ee006c13c824f0d6a01c44ab40ed80c634c405f80f70fb601843b98fed1f9e000469c80fd02e6350a047c0c5000234e40068d49012234cc07e8d4300c634c403080bf004217f404787731e7e3f3c7f6910b04c234f40098207215a116469b8d4708e20bba047c0fd1a86000469c85fd0caa00346a480911a6600bc0498095011e34ec6a284d50afe126c31a8618818b000469c800d1a92024469980fd1a8600bc06f80c50126025469d8d45061615fc24d8d4b0c6a17f430c808e818b031469e80011a72018c6988061017e006c3b98fed01da352c1858d3b01e23be2076c0fd1a8602fc2fe910b04bd03160008d3901fa350c0318d3100c202fc18282ff1a9634ec2fe8093049621a205dc0911a6603f46a185690afe1fa46a2400180020c3403ec30f0d5100060068d49012234cc088810f00c634c405f80f7005a031c000807d1a960314065827706da3f9c0e38bde80fb000405d800d1a92031c07e8d4300c634c407b802d01da321c238807d0bf2116c3ba87791e5e1b3c084826f06da05a40a4410981fa350c23880631a6209e40b4808280fb03b464380fd1a8600b40844001817600346a480911a6603f46a180631a6202fc016853d000205040bf8d4b01da321c0b28d350baa01f46a286bf05a217e4138417f80c600346a480911a660444087802d018a0b5c13b40018002321c076c0911a660444017801b0042009c016829904de09c43048f66800303f46a180631a6214f405d800d1a92031c05f80f7005a000407681c71a7e1a946a580bb012234cc088810f01fa350c016869d0c120426166827080fb1354859400181fa350c238800d1a920244699802f000602540008d4500fa13542bf84930d9e170424e87930b8613da076c0610fb61b9436f836d0ef2001c13b85f90fad02ee0068d490042009c00180ba818f0084013800301e602ee07084cf1a8d00360488d330b360034063836d005a02ec69c830d04ee044408780c50d4d031e05d8d39001a0c340318d31039203f46a18545012234cc088810f017e03dc0638fe70126025469d8d450776384c31a869c818f00b40a380c7021234f2006c0bb1a7200b469f80ed001a051c69e8301018e04262fc82ae801b34fc07e8d4301ee018c69880ed12061bec3bc8fb5017634e40e48545012234cc0878061017e00b47f39119001a34ec22e83070bf20e0c13b40bb834a02ec69e80fd1a8605fc6a585fd0212018c69881c90a8a02fc07b80c710723f9a084c0fd1a86018c69880f705fe0c0c69d8d3f06ee0424481417f817634f40318d31039203f46a18545012234cc05f80f700060c140f580cb1fce05fc1b683771a6a34fc20183f5030e07ea065c0911a6600bc0168093012a34ec0658d4482ff02ec69e830503d6018c69881c901fa350c2a280bf01ee070a05dc0631a62072407e8d430a8a02fc07b81470176321c07a8d350316352c0bf81c382ce1c0a0bfc02d0126025469d8d4502fe18cc715418b828e018c69881c901fa350c2a280bf030b17f488580aa82ff024469980fd1a86018c69880f7074e0eec69f83771206432418c40bb828e02ea065c4d70c660b140c5849a8177018c69880bf03922452055c4af1cb61172048c0ab0386352c05d8d3900c634c40e080bf004e000c18281eb0122447448a8c868123070c6a580631a62070404880fd1a86018405f84b509ae137426886e51a8a35246a38779082615144ad84568157018c69880bb1a720dcc69e80ab0042009c001828f1a7a032c69f81470386352c0318d310382024407e8d43017e03dc42b8fe6819702ac0a381c31a9602ec69c80631a62070404880fd1a86018405f802d00060a5480e8fff0fce0ab40bf8f970f061d8c29e85451a760e9c6a480cb058a18943198d450826121c2b485c10baa0f5c1fe8d348157051c0e18d4b017634e40318d31038203f46a180bf01ee00bc06f8311061634fc69d8377075602ac1568185097e15a46a2867b0935070e05d8d3900c634c40e0809101fa350c05f85fd098e0c741288d3d028e070c17a8c8706ee0a4469f4251863a037c07e8d43017634e42fe80631a62070407b800305fe0c0c69d8d3f041645141d5837704a214f43f282f51a921c9c0798f971a8e35940c2431d81fa350c05d8d390bfa018c698831d06e6031a18ec0631a6202ec69c837305e90c5682e8d4485eb03f46a184c700c634c40e080bf0122018437287791ffe) (ReplayFast.packedGroup 6 0x3dc6a185fd0bfe17ec23880811a9639540848d4909ae1b143638d450ede1dac38e809508260b0411680a70a7e15141ad869501fe190c2b5848681ef351c0798009190e136426d8d491a960bec0a680f7122a34c20bfc0f30012321c00080030d12352c17d85fd1a8613646a4814d122a03b60768d3082f704440398d390bf2000c0bd86890656352c03b85fd1a8505ee0a48d470012321c088829d1a6e00ec13c80731a7217e4001817b1a8601b4782907d1a820b94239833b1caa0c0c0ea417b8292351c0048c8702220a7469b803b04f201cc69c85f9000617f423880811a9639546a4817b0d8a0b943b7907d20aa01a46a28d310a8a0b020a4c68d015504460398d39022204946a585fd1a8605246a3868d02e713340554149822204946a580731a7217f46a185f9088a3514261809500da0bec0048c8700be000400180f302920bfc83e833709b20b646a48d3704fe081c01d814d0ee63db47f68259079a0db48998d34829b06fc69a85db113105260798111024a352c0398d390bfa350c2fc84451a8a130c04a82fb0012321c69d820b028a350420b8f0508ce3dfc7db8d49058e0224810888b0451051626184730822449c3c741258d120c1419e411180e634e42fc81110d061a24346832d0666352c6a382fb0bfa350c079800304420fdc0048c8700be01dc22284d91a8a352404a814f1a7e072c84d86e50ec21d941ea86610e360e9c3128fbb1a7504462fc8622821309fc103803b1caa08bc39186cc80ef01b403b80e081eb17e400180bb1a9617f46a184cd0fba01de015846480e717e414b80732122351a039c5f9052e345c69d800300ee352c180883b00e6350c0048c871b2611c40d48d4909aa18f46a2862b0012321c66a8d37052e0a2c5704077852e435479a40738602018a032d0b100763dea030cf5f04e1013e2018d3480230b2418f400981ea34d40328d3100c206ec0088d4701e6022c13c82a105320a7c69e8d391a6e059c3c683ff06e631e43958fed1eea3cbc38b8741028a0444190800909da3ffa008c0111a7a0a847cf806701764162008c0bb1a96019469880f51a6a059c03b8d4909923efc69b81bb00c2019c00181470f1a013c00882991a720dcc63c87431fda34fc8868772802302ec6a580651a6203d469a81671e02007c39491210021013e3c681470176352c0328d3101ea34d40b380771a9213240dd8d431dfa151400e804f0cfe3504831840f1a72117414c85f90d920db41394065821214f40328d471f7e02ec69b8d4b0aae01cc045909f1a8634f414c8d4120b634e2088c1471fd5019608480f51a6a00040018065037e06f40dc8d491a7e34cc2ad8d4309c6351426a89290afe124c0ca83b91111019608480650aaa3522078c5571a85019608485570976019469e81251a8203c4084853d1a8611b4207845703e61dd2084c0010006055a032c06501fb350c07bc001000603b62ab815680cb03d469a84e31a8a00040768d4100ce013c7c884b900ca03cc00183ff1f7e3d8c0ab8d3704f215447d18cb11a7503c607a8d350002171480f8d4881db12e4032878d01ea34d40798001000611b42078fbf02ae055469b853d06da115c3bb8fcf1eea1dcc1ff828718f2238c4328dab1a7103166a18d39018a34dc10380ed1a9643ec46d8c871fda03d43a08d3507fe1b5a062c2ed00ca03cc25a8001000644046a584d709ba35146a480950826256c0628fff0f861dcc7ba86c51f9e115c837836d030243fa062c001000606fc0e48d351a6203d40388c8705821ddc3bc8f750d9e03140c040ed8626037c001827b225d032e6a584d71a8a13746a4895b08260254102806501e612d40008003049a083410a8d371a760bac16480cb1ffe1dcc6a790211f9e1bac22b84590c5a41bc2a1853f0a8a113c69883a9226d032e0f480c78392072c89c40c586da0552008c0111a71030601d82f1028e37ec03f8d390d8a01ac7f8800305e21bac6fd8d3b12aa34e205fc30f0c1a20ea05ec911190d02ee34384d1015714142c7850881230db40478d39050a097a047c36d0d1a0a5c1bf833d20e234fa038c00100063442031c297042e09c2026c1951a65003618783111a721f6469f4001805e03f46a180911a66043c0888001096a131c26284bf1a9635246a2857f04ce126a000c021004e000c0068d49009a000478f8d4a800300346a4804d018e01c40488d3301fa350c0318d31003600848568d47015609e40008d35034e255a000c0ab04f201340068d4900420244699808f1a7a42b46a3807100c634c40008d39018e02fc07e8d430bfa003c69f802701ea202c201895b190e13547db833d12b209fc6a286830eee34dc3db82d904ae197a055c04d001a352401080911a6642b46a380fd1a86000469c85fd018e01c40318d31017e02ac0dd8d3501ea0302047c0fd1a86000469c85fd001a352402680c700e2018c69880bf0042009c88580ab037634d407a8375190e43ec6a3404d80e2000469c80fd1a86018c69880bf011e013405d8d4b0bfa003c69f8303061234f469d910b112a25346a3872f0ef225748318d451df63502026c0df00e2000469c800d1a9203f46a180631a6203dc05e80f3028e351c69e81dd060a0bfc0a68d4b1a761be42fe804c817701c40008d3900c634c405f80f706220c2c69f8d3b038e0ddc845408f80e2)) (q (ReplayFast.packedGroup 6 0x1dc6a280891a8200f4207846f009e1052044c0651cf239c203bcd4b098e34ec04983130012321c23e862b0c7e013c55b8ae108de350403b8d3705be0b245424077828e0024643805f0002016c37f8247048a0d2c1638ac307f20f3c7b8404f80120a34643404180d6011c0048c870006013c6a38fb91a8a01dc6a1828d008101de0278d4700d6000c26680e10056183c0904041809e351c0358047000611f403b8d49099e25540708d3b0176352c31580410176352c26780470012321c284911b0182030c4334041817634ec0a38683008218ec69b8293110101de0278d47008e000400180bb1a9601dc06381c9226101de1788413097e02540a38009190e017c00080030ee63ffc7e7876300ee1f8c22e8d3120de0dfc1b686e91a7d01de1788147012a0024643805f0dca1e2c256873d0d8a000c2fc89ab1a6e4094546806385e2177c7f083f706421a0c32b850b093a120a027c04706260024643804f1a86018c2fc860d1a9643e4178868500e20a34039c1470012321c07a8035000e00ec3eb8d370eee08343a28245058e0c7a038c685097200246438471028e1b14367876f0f2613f2031c04f1a86011c1898009190e000c4d58d3700760a2407a86cd0e8a429c0318271019620ea031c04f1a86011c18989ab1a6e00246438289007603d43668745214e352c0a3829b0d0600440318d3a80230bac008406380d6011c1898009190e000c2d28954809f011c0048c870002000c30786d31a9212ec0278d4b042e0bc413b836d018e11146a280951f8603b2027c60f0006136c03b40479a7a013c0238d390602183c03140478012321c14280711a8e34f4027806d00e600246438003011e34dc0488d3b129a1c9c7e98089014e351404e80e1060a0c0c6a58d3f097a011a053c08f1a6e024469d8d3d00e625343938fd30112029c0388d47009e01b40048c87000611f425b80471a7e0c0c070887f0c0e182c31f8d4b0c562202044c20b05e6024c05380711a8e34f40278009190e017c06f84b509b2134c26d80471a9235146a58d3f0112053c8134091814e01c46a38d3d009e01b40048c87000641f4048820f09a61a0c6a08d45007a11cc452408f80e2351c69e804f00da01cc0048c870006023a053c0711a8e34f4027806d00e60024643800304f20a7414b8d371a72023e04786c51f3244d447e8d3b1a96136c83e408f8012321c0798001000641040b480ec80e334f43468173009f01c40a4804e80cb129c282404f80e2350c0398009190e000c6a380f308e212e40478d4520ba3f3c3c880a71a76026c83e90751a72013c03286830d1213e46a5875905f60424107827f1a6d013e0348d310012321c82e87790d9e11c4079804f0d7e0be469f840301524362027c1bb038e013a053c2a5011e35146a18009190e351c23880710006029c69c82971b2602fc83a863f121e352a053c0730012321c82e87771eea0a144a6408f9a86351c25c8009190e11c4079807100e6000c04e90751a72023c0568065014e34ea032c0730012321c00182ff20fa0cec19e806905b209e46988d3706e60192056c0710006027483a8d391a8603cc0398009190e052c6a5830501c2008c0668d3b0c660b141ee80ad1a7d033625c8009190e11c407980a785e60732048c2ff1b85023e0388003013a41d469c8d471a860024643868901d6352a038cd4300e6037c0538071011e0494821833d1a96351c34180911a72186c86a4091858e12d40048c8705f6042413f8d3705b234ec0d4820b0199023e0398009190e0fdc0478d39022234d40488d470296352c26e80ff1a9203dc3ba414b8012321c075c2fb050a0422048c009190e044469a80eb096a037c06c80d300be000400180bb2126132c12e8d4b1a9235140df80950ee63ffc7e78fed0ec625743f1906f012234c2088c3f701be03640698009190e000c2018d3f050a0be41b7904f0e561cbc3b0877901fe352c0848d47212635240e583d68213002464380f31d9503fe0048c870176135c18a8d46811f01c403980a7011e435207cc58d0875023e3068d4b00e20ccc1638073014e0024643808f1a8e03e4353408f896a037c06c80d30006424c2658d49011e3512038c073014e12d406f8009190e3cd419c8d4b0d1a351c079847102121acc27988db1a7203fc69b803b074203d4362876f20ba351426a80711a9104260048c87076a34e435880ff9cda371a066c65d1a9218ac06640f78e2e0f4a047c4130012321c038845d0ee21dd47e98f2f0ec203dc1b680c7011e44b207bc73f1f3a052a047c0c7011e0dfc17e8d3e80e3151403840a781be03640698009190e000c13c829d052e34dc69c803b014e352c47e872f1f321de436280f51a8e424c2658d491a8a1f8c4ae807180e234c207ac4711ca9029e0048c870076000400180bb09ba351c6a480f3074211c4837836d00c902062708473094622942088e550cae1b143b5848280e7044414e8d3704f201cc69c85f90006029c19480f51a8e02046a1807701e60024643805f096a136426984db1a9235146a5809505f6053c69f88f11fda151a040c0731a72044419480f51a8e0cd41fb8009190e0a7469b803b04f211c40408e551a921b143658f990e2e151c1e9804f809e34fa053c009190e044414e8d37007609e40398d3902f6037c25a80f51a8e03cc0bf833b058e) (q (ReplayFast.packedGroup 6 0x34c40e491408083001c078400b801e351c00680071a8601b402380111a720bb40048c870506051c00180411a7601346a0803d08e600ec5d386c5012a002c7cc8d4504b2134c38c836f1a7d01360038d43082e010469d809b001e351c0038d4300da011c001804d08ca1c6407084631a7e0c2c79c404d801e351c00680071a8600246438047002234e4141814709b6134c6a58d450d0a025402684670bf2013c3568d3e809b011c0088d3905da051c0048c8700be00340038d4309a6351404a86e50eca0a0c0078d4709b6352c3428fd9058e037c0208d3b0cc218942a790868083003c6a3800d000e350c02380111a720bb40048c870506051c02f809311ba28dc3b985f90f6e3fa401d8d41082e11142288d451a9618ac3428660807700f42398e54801f02ec0038d43099a01b40048c87008e004469c8283028e000c03180410e3234ec02685f91e0e350401e800f0f0a3fa47f6807b00763be2007c0071a86133402685f908ca10346d9800f1a8a352c001806d00c6010438c8d3b0c560034241849d223e01946a481bf0bba34d2032c55b0bae2302026c00f1a8a352c0038d43099a000c036806300821c6469d862b002234e4105800d008e0bb40048c87050600044a687270e5e3f4c3c18765056a197c1d386830a0a1274242856902fa0132031c00f1a8a02540038d43099a00340368047002234e41768009190e0a0c0a3800300c6237402781f080c7011c0088d3905da051c0078d45012a0024643805f001a1b943c58d4b095a1cf40038d43099a0a0c00185f91e0e11946d98d41081a00f42ab8f6d1a6205940318d34809f003402380111a720bb40048c870506051c00080031e7e0db41bb9130808334fc0e381cb037a34c46a48d35210a3d84788400f800e350c22285f90022001c6a18047008234fc0068d3905da051c370853d001e08a2020c0071a86107c266800d00da011c0088d39028e000c38c8d3b0e5211142fc89170aae422469881c91a9100360208d31096a001c6a1806d008e0024643800311a2352c0278d49097613046a38d451f7211140068671014d013e4688d4b000e350c2a9860b0fe9010607e80078002000c00380c9009d001e0008003000e0db489880070022043201dc36d0002000c09f9130800f01cc01d8d470012321c0238147002234e4176828300e202ec6a5891308de350412f872f0eca001c02085011a8a132c73880650c4a1c82020c001000614f40a08040800f004469c803b1a8e01c40048c87008e0a0c176825f1f321b1439787650ef201cc0a380bb1a96244c2378d410002000c159807b1a6e001c108845d1a6a14f40ab8d310392352478886830cc501ce0008003009f013c688807280e317f4038407380ee12fc2628d4500e6352203bc03b1a8e011c0088d3905da051c0c2807080e700ec6a384cf0012321c039846f2236380c28140738076351c02380111a720bb40048c870506051c6fd80718176352a027c047002234e400480bc8077111c02380111a720bb40048c870506051c00190fb018a11c425c8d4b007634ec04d830b01c201a469880710fe2017c3e18773174e44443628fed000a020c0a182588077004469c8009190e011c14190fb1a96111c062803b1a7e0c4402780711a620eb404c8d33038a1e92038c001000607040e481bb1a66352469a81ab0af2063a027c0111a72082c04984b90012321c238804705da0a0c0a3805f0002000c3e1877322221b147f6853d010609640a180408077004469c820b012612e40048c8708e2011c1768283028e017c000800300761dcc8888fed0a7a09641bb804182ae34c201dc4b90012321c2388047002234e417682830002000c0e38d31007609643978f990d8a06dc00381570a7a021a01dc01106de34e2008c0470012321c02082e9061e352c0278d4700e6350c00885f9051a00ea008c009190e011c0a3804105d20c3c6a583071a760c3469f804f1a8e01cc6a18471002234dc18990f90122350401e828d001201c46434073809e351c020830d1a7e0c1c69d830f1a960ba406f8047028e002464389670c1e3504222803d08e63514047814480e303d436683f90e8a1b5a01dc3130012321c87c868500e201ca008c09300be00ec14482c9041201fc36286cd1fe21d14375901700220c6c1e586590f85013e02083071a76024c1868d3f061e352c17480470012321c0278d430c1e1d4c090844508463514261862b00ee0a4c6ee836d1d560df469881c71f8501de69d81470012321c69b828907f2157a027c041060e34ec049830d1a7e0c3c6a582e9008e051c0048c8700be131c044804f1a8a39c420c84a71df6189421f8bb500b63ffc69b90210dd5013e020830d1a7e0c1c69d830f1a96011c0a383130c56013c13c829307f23fe2027c041060e34ec1878d4b0c56022403b84c7061a34fc06f8047028e0c4c02780911a6e3fe439d83fd0d06029e8658d348123083402d8a531bb90226020830d1a7e0c1c69d82e9008e00246438d41007a11bc044808f828e00246438279052601fc69b86cd07f20b2481c40898012321c6a0846f00ee01041838d3b008e0c4c0448ddd227e34da044c009190e35042378041061e0c3469f8047051a0fe46f18ac680ef01041878d4b098e0c1c1868d3f05d2037c068806b008e051c0048c870bf21824132826d04d2) (ReplayFast.packedGroup 6 0x35e400b8021026e03643fb82cb05aa0ad414a80aa85df204c451839910c50bb62378ea485d7059c66642e9815214ec133c26700da019c4af829908da11cc66e42d78b5e1a9a16ac0d505a3177c0fe42cf8b263ec2148c2910c9e248a14cc06d00d2019c4b48eeb05323862166c59b05110b2e0368067068e374c6e6846f19650b2614582851ced0b0603680690a250ad600b8023048d0ace2378e62856306bc1d942af80ba166c4558621055b0a2442942a78c42095400b8023048a0a6e2ed83b2851f09540358067065e0a3a14cc47319890a562b98254816720cc49c825501aa01a401080170b9a415c2c8858f1042213c09980b311aa046c0a18d88852319243258918851f08e4151428980da01ac0348dd70ab909fe44886511285097e7ae817919d21c2212ac25f04aa25b444f862111620e5c4a9425584fe188430f8289117e233c40382550ac61594462844d051d095640388bf01b2035428482550402257a147c8bf119601b40348067004a005c22088c3086e346c0b48e0c851309fc310825f072220cc12f839112a10a0e2b28561115509fe12f827f0722205a13fc883100d09ee010801704e71644099426d850233aa134ccb908de379a133c06900ce09968708cc304c7059c66d425f91d6097c32488f284bf097c2b188e711c201b40338025002e159430d8621101e239422088eb11de217403c8437089a346a12fc06d00d601a402e859b0c42217412f88bd12da375c2ae88aa84bf0e4c407425d80da01ac2f586770c3109661ee83c11d09095e59c865318ed09461278768808b016c022424f8c6e18f4185903c83530c240d4424d8ca22c32125cd171bd108ee0768daf0d5508ce1f99072819b03347ee86a8833f0fac03f41999ad232540cf81991ab902960528000837b21d408f81bc845f15ec26a8424845b3aac78a40c1854e03046ac84a51c3503ae113874701d50156258805484532e6c7608c368377418466781bb196d088611c836a8433026c6fc421783ae0ee458c4215988a31b421b8c7281f7178c11385f681cf017c4bd811f137d00fe01f80e7059603ea0cec1db02a903ee07d819d0db508463548fdf0d55083e7a388bb08e9082e28a859d0ed908266c38f54840f079c38642058cd21a9a0ffc7550f323d520f9c417034e11920f8ce9d0f763f6a0f5c019208907a652c811913d107760e880ac83ab025c16f40e3846608ec019403781c600da0e6c3c92025072e58c8f4d031907263248b7a838f2ba43248aea8373071432481b7837206da0e2c1c515a62d9c1cc89fa838b07144cc8397154107161ca839b137d070e0e18a230c86289a0e1c6490c8228820e0c2971c260b7a0dfca070c922822088c52f1b0e04420decd8706c106e60dc8a9b072e264a0dcc39b072a26ea0dbcb6313ea0e6456741ab8cd2430a0d4c69b02e9069e2de87328327042c398410f821e064a079c38b01e5069621382188343039c81a41958c063a120c5c02b0f8906261aa8f50830b0bec28041818036382a023c57f008d05fe02b876682fb0c3413a417b8d062e7a0a7cb9f137a053c5b2839b02f5053e0a78b9882f7188454f414f829e22dc45c8e84821b20841f18555056204320a7cb7916aa164c5c089bd029e2e4c0bd8a4903ce1c342c48b8c82f7165c72641738b7209020aec1ef0b9105466f9835107d638da0a7c58f1c9905362f18600829710e4287811b0a59052607e86dd0779051e08f81a0828b134413141418b761a9a09fc0e10b722132092c67705b9048e836869c813f027c1678d528243016429d8f45026d04461a18360801f0d441ed800f18e9043631088211bc60f8c30d901f07060e1c1a98f0a8213407c355410587060e14186806081ff0a8c07ec30d04ed03de3218b1e81eb080c45a407187c601c2064c0c90d5503ce1c78ebc81e32664324899281db155480840eb8bc61a7c34a40cd9fba41cc2cf40cb8b6619f435340c98812101c7ef86a8818f347c2508d1c81830a9c70740bd817a0304574409f813e0b3c6f782d51c01031608b84628187007401681328183331c05e843315b902fe02c84e8817b36fc66340bb8cd2378a056d0f50d55029e0838e3c812b040c0c74093822e119a048c3c91dee1b0c200408f80620af4161830b1b2d02262469028810f00b400d824480cb04ac03240838476399a040c3dd1d7501fe33486a880ef39a4169407386920d941c1823f02a200ca038c34905a63d6c203838100ae33c2032c23f0be5018e2df8efe80bf017c08d811d1495017e53581191705013e04e84d5101501360268da102de3322026c16302d232ca023c1d91d7101060208ded02d2338a020c17102ce332a01dc69b0705004606d8270801f0e041c184071b263c84786400d852e101a005c32f0815002611f812f06d1001e1b2836b020a01440d980b30b2604ca002c3111095000e2b58c6e8003000400180071a86002c00284d91a920724698804102ad00160038d430012321c0088d390016001469881c71a7e000c03687191a7600ec3628f9902450016020800f1a8e00340038d4300da011c0088d3905da002464382830002000c0ae836d00761b147cc8ef904b2097c69d80050bf2026c74d910501c235146a0830b0102352a01dc041001e351c0038d430012321c02380111a720a0c01d87ee8083002c0038d430082))))) (q (q (q (ReplayFast.packedGroup 6 0x378c3448406849b188430d824d16da2eec1c58ad8849b165c156825d0a220934187838b16e509763108a8f071a261a126c38b148907363108b7115ba0e6450040718b2e163c12e81cd07c6385403841cd802e186c310847f01920f1c0e6865105822c6a0e6c61b0b1e165c0e68c5f14c6081c50141cd8a22178c1268179039a0ab616082e8849b165c32882c1147507361a286a1055904f6096806b02722ff4160824c80d704b40358c0f0c4204f456b406b825a0bf4183806b039a18841578c1305df2db41ca8ad8855f0bbc31082af05ea081c4d7839506010bd617c8b6e855f1884148ca45072a28c2147c2f516e107365f98b510c4204561ca8abc80d70bf41838139025a0a3c035811518ae0abc00b89010c360d243108f5b05a6015c11b8643039a316208ac291022a0bbe60a8a59040e27a208ac2ef02f2144413f8f5b0f2a1e7c08a87a70e1e190c2b88e25061a3182177c2ef002e20f430d83490c423d6c1698057046e190c53281cd8cd2365c03f80331f0a3f442b3406b8c42186c0e6806b182507362888291039a30645d58ac714b20c3e2f183450d42094c2f38ead089d07360e68bc1071e2b7a0e6c5110bc60c3c0bc81cd177a081c4e241cd868a1a8488481cc861f28c41c78a4c851f2ff45fc8bf317f6295c288828f174209fc3cb87bd0c863f6c5ff830d8b360812147c621051d0c1e2c78138860328c45f8898685fb165c09c42f9872a2b6a179c39705e50bd61ca8adc85e70e544c342f18d320d3403f873910f10bbe3288a3a85d3194458342cb802e35ec19986690d1e13fc164cfdd00fd0b0600b8d7b066638541f38fdd0b3e3e3a157c651163503de32880f6855b1f343aa9012854f05e46d885a9202509761488c56825b0a0c09c812d04b90a663248651164104b6096858f0b2e0a443248a6718c6081c502429194c231741038a0084bb09745fe428f871e2af2141c283189d0a263218c4c8507192462542738c92307212ec649180104e606c813904e609746238643188509ee1c989fe84bb036409c82730c9e0972139c669119a01fc353806902ba13ac267822e8273036409c8c0d0c422b541cd89fc82db005c86e90931c750576184821d02da40ca09cc1390c9e312a09ec39b13fd04e606c864f027209cc12e413984ba31945fe8c1718ae19a403f86a70c420f1c2cd8069054a345c09c86910d3e0ebc62887570de21f04500815d18b904e633486a70b3601fc0ef83c717fa144413d813d02720ebc2f087570c6e1eac2b7413d8b36144419f834316e20e1409e855518a215243d1879704ff3a9c2954069a05201a443c427b878e2ff45df83f5068a0c2409c85e110f109ce7b0866f0bd6199c784816d0c3a423a133c643188d04e63e681390eaa11f41d782a5205109763228c6684ab05b434e422f802e3fca0fcc01720fd07d6016852482db1094117884c81b3035406c412d98ae192462d40d99892192462140d58c96193c63440c782aa1572059c397029d02a600b81f48147005c771406d9eae3f6a035cad9071e2eea034c5f11795019e00b812b1e79017666d816d02ce32b466180258202055a011cf4902ad00860638c96802f005c011836b00ba159413d401780ba158c02e8021002e00942b282ef0ba604dc6bc82cb0b221fda012c05d004601ac0338021002e159409b82ef004a02a4401881f103635e4034806d0ff60b2465a835f19e901b6011825500da01ac03382a30c3e0cbc49e882b0ffe08ac74640699006008c12a806d00d601a4033889f05460cbc41587ff04562cea012c01700ba00842b2813704aa00940fc85df0fee1104165405d8146008c1b2805d0b360354353892d05820dac2a08567025a161c059826705d2167447d40d58146008c1b2805d0b360b0406a89490acd02ce02e8541103e167441140a380ba166c01180d900d601a40128021002e028c310850911561584144813708820a0c165829902c6206c4018807105610dc1af8828814701742cd82ad1155008e05180b304e6008c2b1881f118a0e4c437828f04fd008e13980b3014601b40348021002e150402e859b04ba0a9c6bc85670aba0b042868367022a04cc157829900460bc417982f90a560bd40b3829110550be640d88c312620e4c30f886a85eb1e5c3de82911e062462179c2730042028c059825d054e005c02e859b0ace0b046a642f18046008405180b304e60974153801704aa01742cd856705820d9c09985f90c460b3e14e82cd835e102a011c021014602cc139825d054e005c12a805d0b36159c16083670266008c31082b104890abe2cb8fb0854f150406a806900ce1584167881f118a0e4c174886f03fa18840968947052b13d4026425d80ba166c13980b3014609540368069117e23ec2b0855d058223e42868367022a14ac3ca8e3511b20d1412e890b0d421af42f1890684bb09744838643121909ce0598273050735844094273814602cc13985630ac2005c01081371af20364157850905320b2c0b1895284e7207c49f88a88167028c4b682830166158c2c8829511f502ce4b6805d059a22aa051c0a30aca150402e859d059e02cc2ca826781aa07f4174858711fd02ce05185650a8201742ce85871045028e0108017014602cc40985db04e602a2059c2a71af2036405585db04ce254405942d5853a0ad62ed840a852b) (ReplayFast.packedGroup 6 0x72c16c8fe2860f2c2c6af8c931c4d04ee10b81d702760d9a180c2fd047a08d417c42fd86ca0dac095825485f30954033836685eb20dc4e342f386ca0d9c177c087186903361a680cc85d3095416fc18906cd0b261068270855b3bc409942918d320412147c3f11dbd09ee66a840684cf13fc070425d9e963bc2091c3f3024507c60bc81f0843b00c400f8244816b006c05a403b8076018210cc21d0c7507b61f880e08317007c0c541e9870a0d240ab810106cd06260978188839f208426e8de2831304a4019414183123e2209cc51f055d03661a58365047a3d0c7ac8069820604ca023c04700d20734034825901b204e43108140827304e406c80470b261da4178853906cd04e602380d900d20ccc3ef83b281ab39441f580d521d6374208ac1171e5901a609c806881d70e644f440c787360e544d7406981b2011c0e785870c3616342ca80690c4215840f68115018e30446098b5918322b1c0f48515068603aa063c2ef05ea0bcc5b580c70f76232208acbf3022a2d42034c59300d207ee29c8f5a80d30974334807f0d4e077c1fa830900d105b6334807f0d4e077c0b641ed852229620b6c58f0cd2233403f8069061205b20e7c2ad01b104e606c80470b26161c0e78267027209720e7c0d9008e161c2c98c430ca6191458e813918cd057603f86a702ba01a20e6c82102ee07e20c6c32301c10366023859301b1056e0e7815a82a303740fd4017802e1aa20a0c151027a05020b9c403042105465478987071a2a9a0a0c9af07162712054c0a90c7d04fe0608169004300844a0849f094a326a09ec39907262cfa096c3e31e6e09fa091c5b50d5503de19e82de818b076c2ae406b86ae0312023c06b04b2011a066c0c306d1022684a80cc80cb09cc3544047808e303c625808900d6188456b827b0b2e16240a8838f1771011e0328c17011201ac0238b590c422b1c3218c1b00fe0fac1c58baa808f04f40328c17011201ac07b8643183616240a5862106963b84023807f212a073207bc12300cb019404480f7212a01ac09686430c4204fc718814e827f3b84466807f07de0382096cb71072e280207bc06b011204f407b80650c420a3c2c486210b2e011c3218c53029e29946308c59023e07b40c68f52818f2dac5b6813f1489011e7708669119a011c03f86a707de031a07bc08900ca1884147812d0c9e05ca032c08900ca4254035814b0c063b8407040c784321702032c13d0112188403580650b12052c74083eb018e180c770814104321704353866901ed08667db828882831884035858902963a041f580c7008e190c5e1838f15c1031e1648adc80cb04f4044806b043205040328267212a052c301834b0396186c2cc85b70356147486186ab1ca21a747a5884321a20eec17082370bea045c06340658c42162c0328ec50cd21a9c15d806880cb019412e42c9871e2efa10cc13d011201ac10c8267008e097210cc13d011201ac62186530c8a2c740238c66802f005c10c4259802e0962116c017045905fe00b817e8423005c10840e3802e038a15cc0171d09032600b80c8809f005c0274073802e01ca053c017014d0ade00b8db4855f005c76e40cd802e033214cc0171f71001600b80048513005c8724283802e35ba0cac017032909fe00b8fdc84e7005c2cf4255802e3c9a126c0171dad079600b88008317005c0c541cd802e1eb20e5c0170b4d069600b846a8347005c1ba40e1802e0382019c0170065067600b8518827319a409c40478cd2141c15c869920520f0c02386a6831b3d5c5f6413f83da2fb209ec58f027e01ac044813d182d04fe2c7806b011204f409f41879b92373c2a28d9a827f0504044413d84ba099c334824d02730ae403486a6825b193c5b4408981120a0a06ac34b1ce5022609e806b01aa04b46348b750532022415c8c85178904b63248a0101aa0e5c5b840d5827e0354035812d18d2299c6318a05069604e414c80890b120ae462d81a30f3e36c2096c6490259052e1a583ef1f7a1aaa096c13f01aa01ac62e8a61025a28041a5811b204619042c48c6718ae0ae47aa81a30f3d035609f806b01aa052c5ba83971409052e2c78a0514ce31a4624814b0ac631520a5c1e50696052c590900d1d7d035632480d50b1e310a09fc597027204fa0b9c39515a90196032860306960ae42e7858b030e02a412a863c827f165c096413d84e6305a091c13d182d0226321864918d501ae091806b0b120734044825d002e05cc46682c88247005c04481cd00d605cc4848ff28113048c62581cd00d60a24044827a824704fc0e6806b02e616240e5851d0b6e06ac86186ab104a06342c181a51c961254091855d005e0dec0ce41cb80d6073409f82af0b12097400b85890b0a05cc33488cd00fe1a9c2cd85bb0aea15dc15b902920660c242d383f50d1e1384174813d0a1e171c32787bd14be1e5c6b6827f16d106360eb818d0a46072a174c64f187d0ade3278c40855f0734156cc170283188475b413f8b1601aa044c0170cd2233404482ad02820adc09f42ad8cd21234044821d061201fa13dc64f1879099e328893484bb193c133424d8cd20b5a0e6c0d90b1201aa09cc649027104f63278c0c82730354624412d81aa310a038c28d19f501ae096806b0c4209740388ad704f62ee2038c13d027204b4035825d00e209340e6425d87c6)) (q (ReplayFast.packedGroup 6 0xad630f80fe81531414268829901a602a2153c2c305de033415a80030766102c1b28f290d123ea415342ef85860bba18fc40703a20b4469642ef856a000c1d9840b0d120bbc7ac83670fda0a9e34c863883271864847873f080d008606c819305b2008413e8abf15522b9c5198ae5054e2622183c31f179100f601e83731aad0b5631e848b04a90ad600185670c46173483b427f80b20ab2001c2c30006159c20586890b9a1a9a10ac365069a03fa0f4c3730771070602b911281d30a14876839d0e9e1b2c01b8d7d08e63602051c3e50511010e25987688007000c021829f0145010e0018043206e000a06cc21501b1000e00181c10c8d000e31181e900060dac74c801f06ca1a6416980e9080e0de413f41e980060dac74c80511e5203347ea40e985aa000e00180e9079a0bcc311869906960d340468245003e07a4203827f86723cd406f8e1e83d31a6434d8567056a19f413f40e99eb601dc06182448007000c71f856703d20f1407441e98886159a074c23f0ace03a41a58f590266040c1d440e98ace176c09d80030c4603a41e6823f074e102c80381e9116a25e45068997144227541838437050a10ba0f4c5670266009c065822e81d30e9c1a481e901d20e0a1e7ced908810f366e38f69080d0f26017801f02650efe74c836a877b036c0fe43b9873a43b43a48cbd20be33421d3c32b06920dfa0f4c34907020f841a481e880873fdc1b5400380060edc00180430c450e86146828b050a39ba16cccef19e611b467640438086159c16a844281b30364680419384c602f40c9807a85ab0dac74c80190ace032c13f42b59126032c70f40438ace010c15a41bb8c86246a0c9c1691dd5010e1da800305aa010c18285670672100c302823f03760d8c0c9858f116a0b1e1908819105906ee15683668087159c22183030672011c201856700860d9c0c9858f116a1904504805d8c9e288a021c2d9047e0b1c0748403200e0d8c099837f005e040c22080430c0e3bc2021c5670bb2163c2c284990086098c02e40e99ed218247ad8ef10689036667d846d19f9017632083a0808741940fb81bb00ba03641df802108da010c64680e91a4d0dc61d28d6707710cfe25882e285db034c19086a709b2423a16ac0030c450b0e2ed856684c70a1410ac21508e611c4750421585da3aa20fbcc97193a11b464c40e59a1a11b468740d999ee33fa051c36b00963a62001c0470ace1764001408582ce0dcc66c405d9a0e34843158d1c80070b547e2856707ee070406c82d501860b0c1e4861f04f20d641e680190036007c01a807700a2015c051846706560cfc07f829701ca3fa43a683a5073e000c204808500ba060e0b483bb1dd501761d3805d08da22b4662405d9dd60dc468a40038656187c23381c101b209e409d84030b1e16142e68499000636640b490e108e637aa001c13f0082000c02e822e81df098c775405d837604fc2f280410306037426f805d03ee195423682150f62348c66986a108921e0c208856d0901000e6928d2919ae000c66440e58ace0394221407b874a1d3c365807b006e03bc6c7846f1b150e9e6ff8cd71a02419c68c40e587ee187c2b382d501860f3403b805701fe0a5c00d8019003e028c19f832b08ce014401a81c101b20f2413c83590276100c07283a721c205a41ddc47308de38621d3c3a50e9e1b2c6cc8037077903963d987150b860fdc0dd80e503ef170c11783e7096a16cc748805d0d4e0104259813f042a19542d585ad0bca1a7c28a83a681cb06ec1d287491f4a0eec1e080e503ed03fe07f8406879b04cc1a781071e990b562b382d506d500e601c86cb0e9e0e941e6804c8793159c1e2c58f087506861e283c902c632f40d08cbe879b05bc0b490148797016402d836a807310b41dc803902d2405402643c99952068465543c59912058c000403f9a26335c685803f19650f066448c912252322a1dfcd2f1a5218ac68543bd9aea11c46b843bb997233648948cce877310b401b8039000104be7df8efd025e0daa1dbcff7206e0daa1bccdc70e7e0d94443836a85bf180c1a58f5905be0de21dac4090ba21aaa1d7c6a7075e05dc16f43af8d4e186426c893685bf1a642f682de87571b443fa86a68753370415a43a7889a11221d1c6a5211d0e863218afc86ff0d941b380571e250df6182868086eb13c41ba407580b201d4017813286f73ccc28443798a6a1a72196c32d06d5070619782211fea08e40e08e98841f13c41074377852618247c243758866046c23d88bb0a5d083e219844d041d0dbe04d809701a20cf4171436d8c9230ea0d4ce2b03521aa21aec3c31fc6025212ec2e51c8e0b9a112ce61148e089458040e784ba04ca02fc0e700be283a1adc4f518e10cc619882e185c20b9c36e8e38866f0cdc7248e1718610d5e0d38610825b0f7409641f383e63b9a0d4c3b70351064e1bd8192868f14e409a43458692438a19bca5b12ee07bc536433583020e12196c0591d310cae703900302b10ca6110812f1fea0cbc19441c180a2012c0e082a2863b1a6418e8254865308e41708e1304723bf415143218cfa08ba18fc437178d0b7e2f782de863b118430c431b8a1212ca18cc34b09d202fc11e85f283bb0774355431583ce172a188c4cf09a21a9a187c34117510c261a5830883631a5c34c81b102250c362df86a68613) (ReplayFast.packedGroup 6 0xd240018007005e145c01f86fd0c4500be00280770692000c7ad82d3005e07048518697015f3c841c2402f800a001c7ad82cf05a500160038591000600140178d7b011100be01786030556369423f4035813a025c40a813f11ed00be00380030b2a00142cb843b007e00d4018802f003e147c31182b708c2064c73e84d7045d00fe17e8237047e0be201ac007060208e419780310569008627a8bcc800b001401a8002800b001c002836700420b32002c34b0d321a6c01082d1007e188c205840720660bb400286390c8d00fe168800700060c0405c86990d3608bc74881a70851008616880210112000a010c2d10042371c0038003007e0d9c093812b053a09141098d510c463cd40f44053858e036400a837313ae011632489d0807f008434d869906960d341b1829d048a045c0228053007e12cc128403f8042371c34c834b053a00fc10e87ed000e369c2c58712807f0c943114021800e000c16882fd0042117c11740378966286c09f8c708043001c1b2800305a20dac34d80210806196a010c2f50811001e0018563000d00560c180ee800f000c2b0800705a63d6c03b834901860ab41bf8fcd06ee0e12003c015000e1f841278002800f000c2b080210c46001c01b83cb065a08d401e8646800f08e40038e40806f000c010862304f200540ca83b507ca0f9c01f840b042a0a641bd81a5052612cc2228036807f0aac14e80e106d60d942de81a71f06144a010c0030ac2005401f8589015e0d9c1b280bf018608fc0b7813902c205ac2f68f230042174420540af802a000c01f834b069a066c00c823f079602bc7ea82e505ce0bfc0a984b3091208ba0d0cc7d0c9231ea0cdc0030c3e1a6c16f8561063a04be015844102dd00fe30f856105e61a6c34c834f076a0f9c0aa803f025d05862d1816082df025c04e80d30635045e0cd85088043401c78784b2802b000c00a82d31eb601dc1a48561055a0dfc1c282930c1209ea00ac02103f600543118003007f154c30586a6802b00840fd830b0006154c2ab85610a160fdc1ac82790c3e0a7411c823d052610ec222840b080e2c9479983bd08ca00bc206811702660d2c10b87d50d4e011c3408625002a00fc026813f096e120c3c48745034211cc0b781691b3500fe1b8803e8617000c2a9856106d63a6400f8da70d4d0bbe177828b050a39d20fdc00300420c2c18f83210816101c0e881fb079a1584285843b008e0364163826f06e60cae55c83298c922aca190c3cd00061584194823f0c46166428e88271a560dfc18ec32106390ca60018623079a15841798699064b3cd430c431f8616000c2b080210a1609e414e8239052610ec2058407164a065401bc1d103f60ef4001853d07ee0d643ea813b008e0364163803706e60e7c3a48fa51f32223477c8cd08617000c2b0836b1d3200641b2869b076a0bd611783e70b7a3e0c2ae42ef99e609f468042c388de3a2a010c0030ac2186c310802106920d141bf8521020900860018021049f0ccc01ac2d10111008600182c30c42186c20584071e6607440fd802106d60d9c34d803508ca07f410e4035905e1572010c61b0006188420583bd04ea101c0e88f33034a0b0c2b080350d32008486f82ac806b07f41794021880e07440fd83c70876000c1fb83590d361a641a583630aba0ab418f85b7092e00d4010804683d30adc30c40e981b20b1c1b980e903d107ee84c900302a907de5118437141d066e06f833882d704cc05382ad0202181c2ae405b80b60f3a0afc15f058d05862f5813882bf05844ce815f0399000643e80d708de358c000816b033636a209cce2f027200ca0b2c4311b9a11bc6e9416182c205940b541e388e611c476441cd83c632ca0cec4a31baa372a0b5cdb708de36e20b2c16b02ca366c2378d9c825f0e8c2ae40b98b2a165c21d4003800616542c885668073164c21f4003800604bc1278621007102a680c80a8807300e429b8002807f0e943a587490f063e941e0803f096e1284241403980060bbc00181cd0b26093c30f827907ee08e411e823505260a740fd82d101720674205840706560ba42f883590aca142c799869d08d20d2c1b18739008e0b1c0fb803902c6078c026424f849e000c177c53906d5093e00181cd05de164c2c682c305ea08742c385930a6214e47ac83670d3219b4127903d0cd6124a17ac66909d507de16380d9006e0dcc17a81f685df0bbc0e686230bd60f3433b8be485df07ec00142df86f2224c20342dd86e60b1e77583bb058d03a60c180e885a3180c046427b9eca09ea0e6c0030b2607343b440ef933a03bc0b382c792ca3312161c68d1d620b44205403781b2060c1318036857b034419c426f81b20a041318d0f1da211b468641cd839a09ba153c26305b109be1b2834d1e52001c7ea41cd800616340e681fd876638540e881fc839b073400183290c4507360e6826f00050a66799840a84df161c2c98e92839b000c2c681cd046e000c2058407077a3ccc0e881a505c60b7c7c641cd800614dc0018333200e0ca42b2807b064a08dc25981cd076a08ec1f3826f080614e445a82c7075d01ee2c9850a807b10ec22084191b2e00bc2f8863d06160a62001c0030586102a01bc3a50e9e1b2c074807b006e00f214cc2bd02663d62001c2a700060cbc2b383b5025a19e42d986a682a7054c0a2829905b9))) (q (q (ReplayFast.packedGroup 6 0x2e72125c6491739092621b814d889a1a7c7a38f4f0f36166c3e5814d0d4d091e21b8046847b3a0c743847105b108e61a883eb09f508d61158ec28443122410c421b8c86265a108c64313f104061c281011f1107fe28d87970a5214bc34988a0829b19540a641ed95c610dc579407386920d9411b8f5b07920dfc0398f65070907960148019048d078e3f9847a825f006409741dd8c860db20eac6691a5a01fc35381df04cd07261f58de8838f026c0ea41c1806239120b7c16f076106ee3288a76835313d418a41a58c92194458240b19eb202c41a5835c833f190c0a7418f86860c3a0a9d083049101de0a9822e807f01dc0c7803e832b19a4378418f833e01da0c6c64f1691061610d81a882e3180c184416f823e07fa0b5c029012e09720b0c64f16f5057632781c882b30d041a18aa281df10d402340e981de03a20a4d0c7032a26820a2c3eb04963212089c6970521043e77786d5070d03de3288b0881df193c3288a7a81d32a043298ae881cf025c77640e583ea3d7a06ac0070381033604d809701a203da062c029005617d205cc3f303d902c600382ba815719ec33c80e081230f94805408f8c922b3a00bc017156501a60348afd0c962ba203ac19317d6192c5e4400980120d9411b82e880d3193c0e3404b8c9e2b2200bc64f1551001e30f80170b2e001a01bc05300e9001e00380d5000e03341a586031e5208d47ac823d014e1a74055900d0c42158c29e8017000609e40a4814b008e0a7414f831906ae3e0c01b80690aba02e41e1859b0d4a18d4025821680eb00540cd89c28097080c02984e1005e05c401e81ef0b8e06fc3df839102d21df466f8479030a336201ec0ef049d001e0668561007a001c28b8349009608f414983350265012e1698007819a15843108563009608e4003405381ca0ffc0fd404b819a158401e80c300fa05441e480750006158c10180470c42012c1708091054205146d38052809703342b0803d01861884001804b02b2039a025c0cd0ac200f406180b100fa05441e480750006158c10180470c42005c13c83590b1205ac0c883bf0096043c0b080ad1e1e00540cd81fb146a03a201ecf5b04421884323836b047a08d411080cd0ac218842b180170006023c2c4803d032205bc12680c50a42044c34e41178c9227ea072ced103c60392066c0170b1e02562c98566806f0d2c00b8037046a162408b4037869617cc06683c9006e025205cc5891ba2040c839818e8157164c00b40918186000c03e830d0d520efc1fa830300960a8a01bc51d0841005e05c8037002e024411c900d04420d340d481a4812300dc3108646806f06ec01b80ab02b900de0dd81dd002e000c03b85170472403411084e70d3235cc18081e502a2142c00282e1034a162c18982db031a0a9418688d30876017409f80370c9230841c88bcc806f04fc01b8c031792024460f40ab8a2e02aa0ddc1dd0376159a0eec591002d06ee2ca8016827713c41ad4017802e02e61a581dc802f000c00b81bb0a2e40341a68211017206a46aa8846817316dc34d81530d5602b409d84650171084600b85610ac616620ddc01700ee05743b44159809601f40b082a3015a16f41be871f0d51054687781010211043e36e81ba81070e0c36a86aa802f005c028c621108d005e0ee8349021e0d8c1a782550266012c028821105ce0a5c19182e5010600641e4869904fe05640018151002e037486680470a0a014a108c1dd05e201da087c255021e16142b3410f84aa159c0ee810f044209541a7834902b20d34001807d06d62c941d5829f0876011c0eb85d90421095629c8621044201da108c8b50002066c4b941dda01a07663108076812b030c04a4117822e3b147a1818f036314847a641138362044c07ec0ed015901f613b80fd00f9075e2ea81dc802f0fd400b80ac832306440eb81d90d5504ee248813a83cb123c33c863682a305440f28210827716ec355813b0b05094600087f8849f320c3268b3282bb19a40d5815c807f19a40ae402f805e00fa10bc2170c9a194461b4217962e192458a42158c9e194458940959cd6045c04a41fb933a24ac23982b2822f036c15f8fe280eb14ec03a40ef8ca2192459a400780ee1624003811701dd07a62b28074805f00bc32489a4837f09a46f24171837e05c417541bf9cbe39942378ce483773ea415140ab8c3a02aa048c1ef012102ae11c8330811f17c404780aa834b06cc172419b85ba03620cac6511be1058606d8160830306040aa405d837e192c02e41938c9e19245e6409f991e05a404f40c58696095404780c482d71194228844501be08620b0c33b2139054e33c8ed4822f193432489a5161e2ca45968b33040e28f2003c007005d03be4d38a3f16222cac59a82071661031634c82d481731a6c0ef80c48157122c31e407780ee19343258649164501de12b864f0ca22c9a01fc9a7005f19343288a22800f19343288a711906302c63f8207190100167df8efd00960daa001c00500063f147ad4003800a000c1db82ab0602007c77e8004800700140019037000a0a7c001c00500060dac1b2804b0d3215841564005800e00147ad803f056200ba01fc0050006001c5e9834900ee00bc28b84e9007e034c2cb80ab0c46168c1a4809d012e02e43048f2101de04fc0dd892081df20b4321883081730f8c1c0403f800a) (ReplayFast.packedGroup 6 0x20c3068de2814f20741cc88a680c7158400680090b0e010401a800103ca006478080d301a2033c01485c100c6186c13880830d121a9a031c1e501a2027404b809b019a071419e81bb1b22361418b8d770ad639fa020c001001a00240f280191e02034401480410c3609c408b8082808300240068da50c450006004800d00323c0406980cf012e00ac01380990082158c0ab85910aca21c441a8135100a219c231844110da000421b85d5030d0106004800d10aa1ff41cb8861001e216c43b804110da0474433843703fe04443bd87bd1b22078c4288d7b1109010643b87fd00323c0406980d1019e161c0bb856110e621c4420859d12920102012c6050c1a0502004c0090b0a00242b28563001a018c30d80110166009408380a701f610dc3218529053605b43cd814f0f8e02ea07dc29b018502ee1cc839501f627da053c563001a159430d80110176073a012c00d0012158c2b280630c36004405980a70536009205dc61b0ac6048c14783e30176008c01d402596060e6432889a280230d240128f5b002208dc16940b38012018c30d85650ac600340238643025605b40fc821b01662b42083c5110a1e2e141cc8a10814f04bc1cc839513d9018e004800d0c46018c7ad8591069215941a2837f020e40ac1c24063801a07e40dc4035806a018c1cc839513e1018e5af839b136d00d64c78acb072e2a5a018c64315e100260068035001200c4025c2d3046e08fc7ad83490ace029c116835700c6012c03981050c46049c80f82730d4d012e15786091fa100c60fc80310c3600d40048567001a03ac0258149025e05341cd864f16b6067c0a28b4e833f16242cb8b5f040e290a0a6c1f9006200d40048567001a03ac0258149051e08cc84a81cb0c86053c32781d51361052630d8399072a27a44f689f7086e03ec3e4879d0a5e35fc711858b13e1012e30d800d00962a4c4bf864f152205142cb8a8b145616241038a96809700341478233212a072c3218149072e2b440ea804a8293265c0ea8130828f193c5484031801a00c40dc412f96ba0e6c4d94031801200340078031025e19240a4412f801a003c018812f001e19245c189bf16ae05742c48597171e081c525412f8732089c3248a0f140a279c21b811100be01a62cb805c806307740188649154100c6097864915e607b4562811d0a5e01a43cf85970b121c3c51c8af503ce05e40a34009806a00340a683491eb60024018819f0692158430d8010833f05345e98035069200247ad800d0316188a0a6c00d03f205340cf81c7073607320e3c64f0b2626c20cfc399072a071a0a6c14d0c9e164c548414d829a0e5c3278593159105362c98130829328741cc8b948257194453f8a83049229f2012c34900ce00941b4808701d33e247b282c90706036c0ab406786920b4c7ad812b024e428c7c44035833e003401a856706920bcc1a482d31eb6087409580672146084c0574035806a053407481f70736164c0a441f783f2164c10a40e98c3600340fb865101d229e453e897d150610dc2f185f70b2e1f24514879d17b107de006859301d107763248afa829b07e4006814d042e0e6c017419f83f2067c0e7c65103750736327859316b5071e327859313d506ee0dd839b072a266a0ddc99f1601067e00681bb0ca23b3c53940eb81d6067c1cd83951371067e5b0839913e503ae4c88a99072e2b32063c0c707360e544b840c792ea0e6452140c3818e03ac5ac4035843e0b4c0fc800d044a00d41cb839b21810096061801180223e14080401187060e040088024829b19243288a868263193c4c4412f8c92266201dc03b070d045e3448de282130e640cf40a19cf60a34676408381060e841368ce681070a1c13e828b19f100d611a8034807f154481f403592fa089c4cd402d805a0d4c041400d8142006401f8621001a001c014861f0056009c44e8565022e00640158441004e04dc06880cf01a6158c42080350b22201201fc6210142258405080cf001a080404e8621004e026c003803f0dde18f434c80a91f1215840a6812f0b3102a61498297038d00fe30f80a1001a001c74780070142009c00c81310c42034c0158029113a3bf42848047007e11044028164807f161c2c9803e806b006477e80d1004e026c2c780a902ca00d2006c0a1004e0f8c084800c83870d547e8416582ca0732011c0231e96055a050c1f9014106960e785c1104106467778e94801b00341c341178322070a050c1170c420284003819183ba0e5c5cf41178c42070c050c621000e02842b18561022e0534324824f04aa0644617864f04ce085c11c859717ee081c12e4191872e2e3c0ae81a50472165c5ab8bf104b9053600381170c421624324864f04cd045e2b08563008e18840a68117000e192450e8a0f03ee28646bf802f00ba1e7c11c85970e1e279c02f8e2512f505362c4805c814319240a680470c3e1884003824d04d202842c6824904a902860038621008e187c1d5814d049a09a40508007049e1134327826704ee2d9c0d28b8f03de08e42cb8b57040606446b5825c84ef178c1cb8217185e08e4105834317ed09a65c483971855099e610839716f50976525839714b90536023861f0c4209743248437144a053450a425d8c921884507862104af164c02e41e389ea078a12acc27072e2e0a127cb95072e30ca126cc39072e)) (q (ReplayFast.packedGroup 6 0x25d44f881790f5103ee00085cd0b36001c7b180ed0a6e10ec85585670b2e16dc02c8f59009a03c403f838f1392273c4b981f11399004e30d8047000e000400780530b361b4c0098ee50a7a113407d823b0baa21147088e5d02ce274a07dcee5089a3d1c3cd87970efe1ef423d82630b8e2be2029c0010c36011c00180070d561a9c3448ecd07fe397404581d1015a0d2c7ac8053035e080a009c61b0da61a0c0038ee50002003c75280131dd21a943448edb07f23b32009c4c705f617f433187cf1f9e3fb422e801304c20e3c12d409397d20c9c33a88c70d1d01fe03f80d90126279c07d858d13b903ee03f80d9008e278432189e50c3606544f1824913bd024e03f80d90c96163c4ed407f93c203ec081807f0126279203fc5c30b1219a403f86210d4e077c078810701f20b2c1f282210b81041e4ec8001071e2702081c9db0c9e278207dc64913cd024e32189e080a7158c2ec85db0126014a078c0f100da03ec036809b0ffa165c4b781f90b12164c4c0898f13160d04036809b0ffa09640648983078e05e40b7406d81e2165c03640f18262264a036c0f10c3626540238003130a03c4081898b12de264c03689910ac609244c6406d9326190c1248997131a06ac334898f0d4e14442cd806c820700044c981011302000c02385610c3626344ca844d0b1a003c11d83ab040628bc6f383731c9d040632480e681fb186c00840e7933200040738ab881f7000477940f9919a0222031c41b00c503ce000813c81d70004744406f80de060a042c1690109039e1c8838d15a6000c55040db81ce2e5445780eb0c422a640fc80db168d03ae70e862101d5039e3248b9081b70e4c04d404f809e049206cc0d901b62d4c00080e681b7001c56080030002036a074c7af06d1039e5d1838917e9036e5fa838f1745036606c862101b5036600080d881b730243248c0681b32b040018b5307162e8a062ce891de603141c98b3c81af1364399409b9376192404d90b4819b32d42a28c9e818f088c5448a7504562aca062c39b1de5030e55c8007169903060008bad07362aaa05dc001027a2a9a010c4ef004102ce32489d6815f10dc4e840579e523d647a1810300ad029657f8b41164a0292054cbef0c922f9a053c00114ea0e6457f40a1823604645a1404b8002012a04fc163195d01ae03589d680db01b472c409d82aa042c0d8409b937e00044d4809b01e618844bf409b9376026c19990be813718842c7897f0c36000404d817d080d026e04580830486165c0fe404b9d12012a01cc0391c4102660d08621013200045e7409995da026c04c80031845026e1c58b7c813300045e78389071e2df40038aec812f12ac07c850280af04d409980571e51016602c8a68810f153c08a40738d4e3f5c35440678002272c4c68067071e000c4f7406b937e0e244fd406780ce0e2c1c989b480cf2a541c6898c80c714cc220404b935225fc1c789ac80872b3c0f78af6807f06740b180c0805703b401586aa806701ac231402b83b603f2013c1d103a61aaa012c0db0679006618186a8801f05f46dd86a88003003c000882d004a00644764025872e0e6c459800710f500660018001001e20b4069809d012e00ac013801911660e6443d8621004a158c2b08509125e04dc22084b3023a067448d4025801e0064000882d073221ec77e80d301a2033c420802507c60642012c097013602a41498297013e225a007c025001e0d2402586fd008600fc02b8063046e00cc09c86090385018e0078007009600941a4803f0086015c04390a3056e02ba025c025001e001c01f85630ac2018c0258025001e0d241c285510386001c021821d02fd018e0078025000e00fc2b08d1700c601cc16981b319aa0b8a031c00f000e3b4c0214025801e001c0128bd300ce1644025403b817a0992012c00f00760d24012803f0202018c0c586090ace1a7416b8f1c80c700ec0078349020209ac0c5818880870b4c007403f9eb6003a01dc00f00230d2400380111eb604a407482d280533e1478586a8801b0034153400f80c61884014856303f202640fc80290ac200042cb800f008608a419b883f008e162427a803f0b963d5c7aa40298c4200040fc803b0051026600080298452192c014403b8b1e0aa404a81f904060004114803b066e187c2858047143e0eac09d844d1cc5018e0fc8001036d010e5058c25072e2dfa020c11f1ea900fe6168b8a80772e1c6148397142500a65038b77072e307a007cb9118620e5c50d400d84fa0362004c1e11ca50006004802700320034000803b1eb604cc2c8801900520b4c1228f5b00060d2404e809701360dbc6ca82e30c36003c3448cd50c763dcc1c280c5007d00ee2b285870ac2003e014834901a6034406780271f12170481d86a68003002400680191e02034c06880cf012e00ac013802901320794000800f0ac6055c2b28463088204dc0538041018610dc021861b04e2044c01d80831a061d7408481b504a1010e0f280191e020344066833d03763644050400f8002003400481e500323c040678097004e02640318137001e080407380c703320a2c06b400f801200640318001001a079478080d1013a025c015809b005211040078d7b0c3609c404186890d1a18ec021400f80120034311800f03ca02cc2d1816a8167002400c800d0c4600040f28f01057a) (q (ReplayFast.packedGroup 6 0x3bf4024801b205e00fc07b8bc8806300040b2835f02c6010c0c082c6805718840008fa702423f140a88019827e00c200ac001081600641508015116a14ec21d4011801e000454486212176030a007c27901160e6413c800f072600040c685971681003e1c98399008a00045208347001e22d40798079002215842b1802b01b6079c65140119b5e1022007c39301760d1c1c98399000201e402c8f3301b6003c2b0802b002214245a684f5196500460008393008a0d1c1cc807900b23ccc007856100560ef430d827500ae329c19982811955003e03c839307320114000815b168a014c026861b066600445a58469001e113404f40599482158c2b285d502b62d145a1802b087a03343cd877f1c5a11da02bc079072600041cc8a41068e015c2b185650baa177c0ad8b45168600ac21e8ca7019a1e7c13e8caf0e1e32943708009014a016c259405780f20d1c00083931e66014c2b0802b194e09f41218ca480a701e41c983990002056c5a2804d0c362d2c0638243089a11a4677404d8732036c1c980010a120a545a6404580020312021c23d05b211cc161403b8d3e1a8c55a40398c96193c5f5403183262f22015d0b90142293c08e8a4080333e6c7c18155016a06d2008c17d0021004e1c580e6802337842034007860a0062002c001000600140038011002603c4047800707220ca2009c0050002000c003801100260e4c1cd801f8c922ec2009c0010006001c0028011002619244fa4013871e0112008c0e700220e4c1cd8bb68023275c1c789fa801f003c1408285197d003e65d828d1bed00365168aa31556081c5574005800a186c003800d0052003c10682d2801b00040018039212a0044006868900ae1a9c7ac8f2902e2153406a4011805605447ac400d801a165c00180390022138469690950062165421d861b008e001c02180370ebe00ec0418363116a03ec009838f003d00ee21d803b01e1010e0138200807300342ca856700631644006c61b000e010c07e800f001a00e400180570a6e00442708d2d001a014c0038073010600c45774043801a00e430d8003000e158c2b0807100e6003c02b808300b1003630d8043069600341d581a70ebd00360218ee10c363ca44d581c902963d64029801109c2011c001800d21fa066c02680070b1a03044e440438022138430d80470006001c0308001001e015c015803703ae00040158203006d0036003861b002213840238001001e000c2b1856100860032030c0530c36000c00383ab06ae069c2ab84650a9e158c2b08f6b0792080c45a806d13da0e3c4e440538c36011c00180070a4e014c1d581f306ae1b4c0d3855708ca153c3af85631ed61a9c5f483c900c20d2c10180570cd222d403680fb00260e3c05740538a4e186c001800700a600e4038805700e6003c041806f0ac608ec0f481d7116a03c2039c01109c2000c01c807100ae34b421d800700b61ebc0c2833e80e30d2405f87af0bd101668558059087501be2938053087642ac01c800300b3001c0008059005603d407840578d121aa4181807280a7014c003861b002213840238001001e149c001800d0086158c11d819b00ae0e6c03389d30492274202bc00715662ad41248aac801b00040038f29001a00ac078801503ae080a029c0070c36004427080470002003c293800300a6080c02181fb001a28ba029c0010ac608ec0cd8bb1176609245d74043800e186c00884e1008e000400780030406159c0fd9095145e09bc34486a921860c3438f834b016205c402b401f860e03bc2198bd08027004c68682851d2d004e14080708023004c34386a7099e186c0088097003d00460038349002215342aa8104803f004c003808b00061a1c35386a903be3f842e9861b0da6011c00780ed003e014c1328393008602140df4043808e000c0038043145e10dc21a85950b2e2b92029c0070116000c30d868d008e01b4029806f00fe10dc1c789ec80ff0e3c4fa406f871e27dc129894e803f004c34386a70ba6166c023801f13a2273c0298567139216dc2e38437166e2732029c6870d4e1aa40ef85610b0e0bda00fc6870d4e03b4003808b00061aa40ef8fe1008e22d400f8265086e14e4060401f97620e6c55940138c36011c001800700fe007c3698001001e03b402985b10ac200140cd801300de00540608d1f040610cc2cb83068027186c00f86d3008e01fc00080ed000e003c002819b00a61584001801280a70014023807f0c36007c369800101da001c0078003033601342c685d5002a004e4e489d1138610dc009404d8ace165410180151f2607ea00fc0010d4e1a24120807f0c36011c0018007001e007c1a58f5902961d7c7c18005006e06bc2ed8202803f001c30d800f0d4e1a24355807f008e000c056802703b6007c2b0808b075600da00fc003008e186c03f86a70d12001c00786ab015a009c0ed80e90482022c2b3803706ae369c043801f00a6013413282ad06c6165c17780bc80a7001c353866900fe011c00180f101f60e3c02980af139103ee10889f481d3001c2b1808b0756005413780f080ff000c03f86ab0072000405681db01d216341e2403986963ca41e5841d007103a603f861b03e614dc21d90ab0ace016428980e880ff17342cd842b0006001c0008f6301da03ec29b843b2156159c2cb85b700b23d64026807f13da) (ReplayFast.packedGroup 6 0xa008431080030022001404d80010c9200b2000c0030002008a001c009000e00dc0018259004a003c0028001001a063c4d38a23141e091c11581bc8013001c0128009093a006400e4009800e00dc0018259004a003c00480cf01a2034c49d892511be005c0198343006100260038025001e07e4004801700322f3400580128013009c003800f004a09640fc818f003e00dc7aa801b0f3e087c387801501ce3904004800a804f007c0038037000609640128c05006a00aa00fc0070006009400f800500bd0076005802a800f003c01b8007000600740138011005e002c0f080190b96005c3de87970c920104014402f804a00ba01bc01f000a003401b864912ed00de012897a800f003c003800304b2036400f8099004a007401b811f006a00f201bc007004a29ba01ac00b09ca0f1c00781e10032097c00b401f804a001400680688007007c3108003001a095a019cda301c100c610f801a805b0004006806a804f13d40234025800a18840104007800a00842c7800703b1008e4e8838913e9001e0038fbf0bb2001c2b180230756032c00284630c3e0702011c5db000a008c30f80208047001c2c285630aca011c00283c5000200840058027053a08ec01b4007800a008401a85cd0d4e16142b285630b1e16442ed85d90d56001c26d884d019603740118038800f001409a8da3008e001c14180e101720eb41f7803300760b940168205004a10ec15080308077011c7fe8055006100e615085650876011c0028001001a0a5c0cd80b70c86274201ac2e7003a158c2c8858f046216342c280010c3e009c151403182be010c0b2835f0135005e2c48016803f000c0104017802e007a015c01501cd00a6002800d1415009e072807c80330064028801d800a008200cc01920ee0244027401980321884002800d00b9006600c80290cd20074013802908fe02aa014cde30d521f4c23f86a707ca068c69686228043005400680f08037047c1048360802b0054007c005001d00561c583990002274413c80eb008e09e41c583990002006c00a864f0b26271a00ac001002a0f7430d89d3216e2724124808900cd006e1c58399000202ca00bc0050036008400d8017004e0f9c35486890809005e00d8029002e00ac01a808101be19cc7488219165d005e018801b0c4200a486e8563002e00d60968d0500c900c630d801a805704340d24029803600ac16080288057006c0158027076600a2015c02b005100b60ba81f5058900ae00d83331af6024c144402980360014010c6210069007e0088a16802f0f8c00b401b8c92006a00ed0810c45006e002800d143100661ee8014802f1aac0168029021d0056002800d00960004002800d01e2026c1c5880901910046002800c801f026c006c00d0c42003a006c00d071a0e4400a800d071a005c5cd8161001a0e3400b825916ae00442cb8a4b00322e242b085891706081c5c740198022170c29e8094802f00341c6800f0c3e19245cb80110b86000402384f5002e159c1d5823b170e050c226807b1c31005e006838d0c9222cc03b817a801f00341c6800f002e2a6c006838d001e051c006838d008a00442e185930ace190c07c814e802f003c006838d1536003c0804011801a0e340078011002e2a7430d80e70c922a6a00bc00d071a036c2b1800f00222a542b28a930a1e011c3518143089a152c3d18797087a1644515401596ce19245b14011802200341c6858f01b50046006838d01b615940088621008e158c00a8b9b170e2dfc1078b76802b00341c6862102b90046006838d0c3e2e5c310824a801b003400080110c42187c0544011801e00340008ab50c360caa006c0470022188400a80310b260032008c0150bc6004400685650032003c000815915621584556864f0416007200ac00d001e000455986210072164c5e4400d803200542fc8011001e0004023800d0ac6005c5518aab155a00ec21e850f0f2a1b9c2f18ab2802f188400f8563000219245d28bd717a21a7c226843d0a1e1e543d0854b02d2059c1ba870d179216245ee400d808e00540cb813500320044000800d0c422f8c08c81e7002e162400d81a90f7a19243858ba51eba2f7200dcba917aa081c5f040178042142c21d8dcd00720c1a006c019002a065c00780011562005c006401980220e5c000825901d6188400c40178b12005a00ac0150036003c022800110b20ae200dc0010c4200ac2cb801a8057188401540318002064a015c00100e900560078001002a00ac2c88a2c80570004015859114a100ae31080470c92007e2b1800117d62f6c2b2824917a900765548589155d00560078001002a011442c8a2d019200742cb8aa9003e192c073401f87ce0ccc051401d801e00040538651156500560008621002a006e528864914a900563108011072e000400a8019803e2eda00ac621000200542cb850b11ae006414f8ffd1c8100662fc8597003613941f3800b008e000411780d7003205940b182c702b601dc04e40198c42002c2fc859700363a440008151035a006200dc32f00023f2c84f8faf003607ac07140158b2e005200dc001054603fc00e80631ebd0056000808d019208bc18880d71d220f9c02385f9002200540b9802b0036054c841909f01fd006e02380010062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34536 : (runProg 6 (evenMask 217) (s34536,get4 s34536 0) p34536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h72 h76 h94 h100 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s34536 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3984 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z809 u72 72) u76 76),(R (R (R Z4843 u76 76) u100 100) u114 114),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5529 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z7227,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z165,Z4176,Z165,Z165⟩,⟨(R u28 Z975 28),(R Z5067 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1893,(R Z5825 u114 114),Z1893,Z1893⟩,⟨Z2874,Z7533,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z415 65),(R Z4484 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z5195,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,Z6813,Z2070,Z2070⟩,Z3445⟩,⟨⟨Z621,(R Z4753 u76 76),Z621,Z621⟩,⟨(R (R Z1389 u92 92) u123 123),Z5378,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2339,Z6977,Z2339,Z2339⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4016 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,(R (R Z4890 u76 76) u114 114),Z869,Z869⟩,⟨(R u65 Z1700 65),Z5605,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z7284,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨Z261,Z4262,Z261,Z261⟩,⟨(R u116 Z1015 116),Z5085,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1928,Z6732,Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z7605,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z461,Z4540,Z461,Z461⟩,⟨Z1207,(R Z5255 u100 100),Z1207,Z1207⟩,⟨(R u121 Z2125 121),Z6862,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3493⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4773 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z5419 u100 100),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2405,Z7048,Z2405,Z2405⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z911,Z4937,Z911,Z911⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5656 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7371,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4326,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1073,Z5108,Z1073,Z1073⟩,⟨(R u7 Z1992 7),Z6755,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3328,Z7673,Z3328,Z3328⟩⟩,⟨⟨Z500,Z4596,Z500,Z500⟩,⟨(R u57 Z1239 57),Z5316,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,Z6893,Z2202,Z2202⟩,Z3547⟩,⟨⟨(R u7 Z716 7),(R Z4799 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5449 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2449,Z7101,Z2449,Z2449⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4140,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R Z4996 u100 100) u114 114),Z943,Z943⟩,⟨Z1805,(R Z5689 u100 100),Z1805,Z1805⟩,⟨(R Z2849 u63 63),Z7468,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4422 u100 100),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5134 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2030,Z6788,Z2030,Z2030⟩,⟨Z3386,Z7784,Z3386,Z3386⟩⟩,⟨⟨Z548,(R Z4680 u114 114),Z548,Z548⟩,⟨(R (R Z1313 u30 30) u58 58),Z5345,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6920,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3610⟩,⟨⟨Z758,(R (R Z4820 u76 76) u114 114),Z758,Z758⟩,⟨Z1585,Z5485,Z1585,Z1585⟩,⟨Z2507,Z7185,Z2507,Z2507⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3992 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z4856 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5569,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2643 116),Z7259,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z4200,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z982,Z5073,Z982,Z982⟩,⟨Z1900,Z6714,Z1900,Z1900⟩,⟨(R u116 Z2911 116),Z7546,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4492 u100 100) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5211,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2081 u72 72) u100 100),Z6823,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,Z3451⟩,⟨⟨Z632,(R Z4757 u76 76),Z632,Z632⟩,⟨(R u28 Z1395 28),Z5387,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7010,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4024 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z881,Z4904,Z881,Z881⟩,⟨Z1706,(R Z5619 u114 114),Z1706,Z1706⟩,⟨(R u54 Z2729 54),Z7295,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z269,Z4278,Z269,Z269⟩,⟨Z1028,Z5091,Z1028,Z1028⟩,⟨(R u110 Z1955 110),Z6736,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7613,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z476,Z4560,Z476,Z476⟩,⟨Z1213,(R Z5271 u114 114),Z1213,Z1213⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6869,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3501⟩,⟨⟨Z679,(R Z4784 u76 76),Z679,Z679⟩,⟨Z1458,Z5428,Z1458,Z1458⟩,⟨Z2423,Z7060,Z2423,Z2423⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4100 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u114 114),Z4948,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1768,(R Z5660 u100 100),Z1768,Z1768⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7385,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4342,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z5116,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6759,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,Z7705,Z3353,Z3353⟩⟩,⟨⟨Z517,Z4624,Z517,Z517⟩,⟨(R u121 Z1265 121),(R Z5321 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2212 u44 44),Z6898,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3581⟩,⟨⟨(R u7 Z723 7),(R Z4803 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,(R Z5458 u114 114),Z1554,Z1554⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7145,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z956,(R Z5015 u114 114),Z956,Z956⟩,⟨(R Z1816 u100 100),(R (R Z5695 u100 100) u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u127 Z2853 127),Z7476,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4442,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R Z5142 u114 114),Z1129,Z1129⟩,⟨Z2035,Z6794,Z2035,Z2035⟩,⟨Z3412,Z7811,Z3412,Z3412⟩⟩,⟨⟨(R u28 Z554 28),Z4698,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5352 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2295,Z6932,Z2295,Z2295⟩,Z3619⟩,⟨⟨Z772,(R (R Z4826 u76 76) u100 100),Z772,Z772⟩,⟨Z1591,(R Z5495 u114 114),Z1591,Z1591⟩,⟨(R u57 Z2521 57),Z7196,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3999 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4868 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),(R Z5589 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z7267,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4218,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z999,Z5077,Z999,Z999⟩,⟨Z1914,Z6718,Z1914,Z1914⟩,⟨(R u57 Z2941 57),Z7554,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4502 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),Z5232,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469⟩,⟨⟨Z649,(R Z4761 u76 76),Z649,Z649⟩,⟨(R u28 Z1400 28),(R Z5397 u114 114),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7022,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4036 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z888,(R Z4909 u100 100),Z888,Z888⟩,⟨Z1720,(R Z5632 u114 114),Z1720,Z1720⟩,⟨Z2758,Z7308,Z2758,Z2758⟩⟩,⟨⟨(R Z294 u72 72),(R Z4290 u114 114),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1047,Z5095,Z1047,Z1047⟩,⟨(R u110 Z1968 110),Z6742,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3317,Z7624,Z3317,Z3317⟩⟩,⟨⟨(R Z487 u76 76),Z4570,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1221,Z5289,Z1221,Z1221⟩,⟨(R u110 (R u108 Z2163 108) 110),Z6884,(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,Z3517⟩,⟨⟨(R u110 Z693 110),(R Z4788 u76 76),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5437 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 Z2433 127),Z7068,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4124,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,(R Z4960 u114 114),Z924,Z924⟩,⟨Z1777,(R (R Z5674 u100 100) u114 114),Z1777,Z1777⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7417,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4354,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u54 Z1083 54),Z5123,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2013 71),Z6767,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3372,Z7713,Z3372,Z3372⟩⟩,⟨⟨Z535,Z4636,Z535,Z535⟩,⟨(R u121 Z1274 121),(R Z5328 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2219 108),Z6903,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3586⟩,⟨⟨(R u71 Z739 71),(R (R Z4807 u76 76) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1574,(R Z5467 u114 114),Z1574,Z1574⟩,⟨(R u110 Z2484 110),Z7152,(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3822⟩⟩,⟨⟨⟨Z155,Z4156,Z155,Z155⟩,⟨Z966,(R Z5044 u114 114),Z966,Z966⟩,⟨Z1825,(R Z5732 u114 114),Z1825,Z1825⟩,⟨Z2858,Z7493,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z342 7),Z4451,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),Z5153,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,Z6800,Z2042,Z2042⟩,⟨Z3422,Z7826,Z3422,Z3422⟩⟩,⟨⟨(R u28 Z563 28),(R Z4735 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1347 28),(R (R Z5357 u100 100) u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6939,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3644⟩,⟨⟨Z779,(R Z4830 u76 76),Z779,Z779⟩,⟨(R u127 Z1597 127),Z5503,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2550 121),Z7204,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4008 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z4880 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R Z5593 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u123 123),Z7273,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4236,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 Z1006 116),Z5081,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1922,Z6724,Z1922,Z1922⟩,⟨(R u121 Z2962 121),Z7582,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z452,(R Z4530 u114 114),Z452,Z452⟩,⟨Z1197,(R Z5247 u100 100),Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z6851,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3473⟩,⟨⟨Z653,(R Z4765 u76 76),Z653,Z653⟩,⟨(R u28 Z1408 28),(R Z5404 u114 114),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u110 Z2396 110),Z7038,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,Z4918,Z901,Z901⟩,⟨Z1729,Z5644,Z1729,Z1729⟩,⟨(R (R Z2767 u118 118) u125 125),Z7329,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z298,Z4300,Z298,Z298⟩,⟨Z1058,Z5099,Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z6749,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3321,Z7662,Z3321,Z3321⟩⟩,⟨⟨Z491,Z4578,Z491,Z491⟩,⟨(R Z1231 u72 72),(R Z5300 u114 114),(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨(R u110 (R u108 Z2175 108) 110),Z6888,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,Z3524⟩,⟨⟨(R u7 Z707 7),(R Z4792 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,(R Z5444 u100 100),Z1485,Z1485⟩,⟨(R u127 Z2441 127),Z7075,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4132,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z938,(R Z4979 u100 100),Z938,Z938⟩,⟨Z1788,(R Z5683 u100 100),Z1788,Z1788⟩,⟨Z2828,Z7461,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z329 71),(R Z4374 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,(R Z5130 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z6780,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3378,Z7770,Z3378,Z3378⟩⟩,⟨⟨(R Z543 u76 76),Z4655,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1288,(R Z5340 u100 100),Z1288,Z1288⟩,⟨Z2226,Z6911,Z2226,Z2226⟩,Z3596⟩,⟨⟨(R u71 Z746 71),(R Z4813 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1579 u63 63),Z5477,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u110 (R u108 Z2491 108) 110),Z7162,(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,Z3830⟩⟩,⟨⟨⟨Z161,(R Z4166 u114 114),Z161,Z161⟩,⟨Z970,(R Z5061 u100 100),Z970,Z970⟩,⟨(R (R Z1843 u44 44) u52 52),Z5747,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u127 Z2865 127),Z7506,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4474 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),Z5173,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,Z6807,Z2053,Z2053⟩,Z3428⟩,⟨⟨Z609,(R Z4747 u76 76),Z609,Z609⟩,⟨Z1378,Z5369,Z1378,Z1378⟩,⟨(R u110 Z2325 110),Z6963,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3651⟩,⟨⟨Z800,(R Z4834 u76 76),Z800,Z800⟩,⟨(R u28 Z1611 28),(R Z5524 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2613,Z7219,Z2613,Z2613⟩,(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3986 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z810 u72 72) u76 76),(R (R Z4844 u76 76) u100 100),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1640,(R Z5536 u114 114),Z1640,Z1640⟩,⟨(R Z2635 u52 52),Z7232,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z166,Z4178,Z166,Z166⟩,⟨Z976,Z5068,Z976,Z976⟩,⟨Z1894,(R Z5840 u114 114),Z1894,Z1894⟩,⟨Z2878,Z7539,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R Z4486 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z5198,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2078 u72 72) u100 100),Z6817,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,Z3446⟩,⟨⟨Z623,(R Z4754 u76 76),Z623,Z623⟩,⟨(R (R Z1390 u92 92) u123 123),Z5379,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R Z2347 u125 125),Z6986,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4018 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,(R (R Z4891 u76 76) u114 114),Z875,Z875⟩,⟨(R u65 Z1701 65),Z5610,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R (R Z2715 u100 100) u114 114) 116),Z7286,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R u116 (R (R Z2715 u100 100) u114 114) 116)⟩⟩,⟨⟨Z264,(R Z4266 u100 100),Z264,Z264⟩,⟨(R Z1017 u92 92),Z5088,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1931,Z6733,Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z7606,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z462,Z4542,Z462,Z462⟩,⟨Z1209,(R Z5262 u114 114),Z1209,Z1209⟩,⟨(R u121 Z2128 121),Z6863,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3495⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4774 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u28 Z1419 28) u60 60),Z5424,(R (R u28 Z1419 28) u60 60),(R (R u28 Z1419 28) u60 60)⟩,⟨Z2406,Z7054,Z2406,Z2406⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z912 u114 114),Z4939,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1763 u114 114),(R (R Z5657 u100 100) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7372,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4330,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1074,Z5111,Z1074,Z1074⟩,⟨(R u7 Z1993 7),Z6756,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3341,Z7675,Z3341,Z3341⟩⟩,⟨⟨Z503,(R Z4598 u114 114),Z503,Z503⟩,⟨(R u57 Z1242 57),Z5317,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,Z6894,Z2206,Z2206⟩,Z3548⟩,⟨⟨(R u7 Z719 7),(R Z4800 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5450 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2454,Z7112,Z2454,Z2454⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4142 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,(R Z4997 u100 100),Z947,Z947⟩,⟨(R Z1813 u100 100),(R Z5690 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2850 u63 63),Z7469,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4423 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5135 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2031,Z6790,Z2031,Z2031⟩,⟨Z3388,Z7786,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z549 28),(R Z4682 u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1322,(R Z5346 u114 114),Z1322,Z1322⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6924,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3611⟩,⟨⟨Z765,(R Z4821 u76 76),Z765,Z765⟩,⟨(R u127 Z1586 127),(R Z5488 u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2509 57),Z7190,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3996 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R Z4862 u76 76) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5574 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2645 116),Z7260,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4208 u100 100),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u28 Z984 28),Z5074,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1903,Z6715,Z1903,Z1903⟩,⟨Z2914,Z7547,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z427 65),(R Z4494 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R Z5216 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6824,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,Z3452⟩,⟨⟨Z644,(R Z4758 u76 76),Z644,Z644⟩,⟨(R u28 Z1396 28),(R Z5391 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7011,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4026 u76 76) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,Z4905,Z882,Z882⟩,⟨Z1712,Z5622,Z1712,Z1712⟩,⟨Z2735,Z7299,Z2735,Z2735⟩⟩,⟨⟨Z270,Z4282,Z270,Z270⟩,⟨Z1032,Z5092,Z1032,Z1032⟩,⟨(R u110 Z1961 110),Z6737,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7618,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z483,Z4562,Z483,Z483⟩,⟨Z1215,Z5274,Z1215,Z1215⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6871,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3503⟩,⟨⟨(R u110 Z682 110),(R Z4785 u76 76),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1461,(R Z5431 u100 100),Z1461,Z1461⟩,⟨(R Z2425 u63 63),Z7061,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z916 u114 114),Z4949,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1771,(R (R Z5666 u100 100) u114 114),Z1771,Z1771⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7387,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4346 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z5119,Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6761,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3355,Z7706,Z3355,Z3355⟩⟩,⟨⟨Z518,(R Z4628 u114 114),Z518,Z518⟩,⟨(R u121 Z1268 121),Z5322,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2213 u44 44),Z6900,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3582⟩,⟨⟨(R u7 Z725 7),(R Z4804 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1556,Z5460,Z1556,Z1556⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7146,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4150,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z5018,Z958,Z958⟩,⟨Z1817,(R Z5702 u100 100),Z1817,Z1817⟩,⟨Z2854,Z7478,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z339 7),(R Z4446 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z5145,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,Z6795,Z2036,Z2036⟩,⟨Z3413,Z7818,Z3413,Z3413⟩⟩,⟨⟨Z557,Z4699,Z557,Z557⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5354 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2310,Z6933,Z2310,Z2310⟩,Z3620⟩,⟨⟨Z773,(R Z4827 u76 76),Z773,Z773⟩,⟨(R u127 Z1592 127),(R Z5496 u114 114),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2544 121),Z7197,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4002 u76 76) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R Z4870 u76 76) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R Z5590 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z7269,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4220,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 Z1000 116),Z5078,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1919,Z6719,Z1919,Z1919⟩,⟨(R u57 Z2945 57),Z7556,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,Z4520,Z436,Z436⟩,⟨Z1182,Z5236,Z1182,Z1182⟩,⟨(R u57 Z2093 57),Z6834,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3470⟩,⟨⟨Z650,(R (R Z4762 u76 76) u114 114),Z650,Z650⟩,⟨(R u28 Z1402 28),Z5399,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7024,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4038 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z891,Z4910,Z891,Z891⟩,⟨Z1723,Z5635,Z1723,Z1723⟩,⟨Z2761,Z7309,Z2761,Z2761⟩⟩,⟨⟨(R Z295 u72 72),(R Z4292 u114 114),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1048,(R Z5096 u114 114),Z1048,Z1048⟩,⟨(R Z1973 u118 118),Z6743,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3318,Z7637,Z3318,Z3318⟩⟩,⟨⟨(R Z488 u76 76),Z4571,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1223,(R Z5292 u114 114),Z1223,Z1223⟩,⟨(R u108 Z2164 108),Z6885,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3519⟩,⟨⟨(R u110 Z696 110),(R Z4789 u76 76),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5438,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 Z2435 127),Z7069,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4126,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,Z4962,Z926,Z926⟩,⟨Z1779,(R Z5676 u100 100),Z1779,Z1779⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7428,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4356,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u54 Z1086 54),Z5124,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2016 71),Z6772,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3373,Z7718,Z3373,Z3373⟩⟩,⟨⟨Z538,Z4640,Z538,Z538⟩,⟨(R u121 Z1276 121),Z5333,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2220 108),Z6905,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3589⟩,⟨⟨(R u71 Z740 71),(R Z4808 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1575 u63 63),Z5469,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u108 Z2485 108),Z7153,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3823⟩⟩,⟨⟨⟨Z158,Z4160,Z158,Z158⟩,⟨Z967,Z5057,Z967,Z967⟩,⟨Z1831,(R Z5738 u114 114),Z1831,Z1831⟩,⟨(R u127 Z2859 127),Z7495,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4458,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z5154,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,Z6801,Z2044,Z2044⟩,⟨Z3424,Z7834,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4736 u76 76),Z599,Z599⟩,⟨(R u28 Z1349 28),(R Z5358 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6940,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3645⟩,⟨⟨Z780,(R Z4831 u76 76),Z780,Z780⟩,⟨(R u127 Z1598 127),(R Z5509 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2551 121),Z7207,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4010 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z4883 u76 76) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z5594 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7278,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4240,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1008,(R Z5082 u114 114),Z1008,Z1008⟩,⟨Z1923,Z6725,Z1923,Z1923⟩,⟨(R u121 Z2963 121),Z7598,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,(R Z4532 u114 114),Z453,Z453⟩,⟨Z1203,(R Z5250 u100 100),Z1203,Z1203⟩,⟨(R u121 Z2119 121),Z6856,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3488⟩,⟨⟨Z654,(R Z4768 u76 76),Z654,Z654⟩,⟨(R u28 Z1411 28),(R Z5405 u114 114),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2401,Z7045,Z2401,Z2401⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4060,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z902,(R Z4925 u100 100),Z902,Z902⟩,⟨(R (R Z1759 u100 100) u114 114),Z5647,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7337,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4302,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1067,Z5102,Z1067,Z1067⟩,⟨(R u7 Z1986 7),Z6751,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3322,Z7667,Z3322,Z3322⟩⟩,⟨⟨(R Z492 u76 76),Z4580,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1232 u72 72),Z5307,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u108 Z2177 108),Z6889,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3525⟩,⟨⟨(R u7 Z710 7),(R (R Z4793 u76 76) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,(R Z5446 u100 100),Z1487,Z1487⟩,⟨(R u127 Z2443 127),Z7076,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z940,(R Z4985 u114 114),Z940,Z940⟩,⟨Z1790,(R Z5684 u100 100),Z1790,Z1790⟩,⟨Z2831,Z7462,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z330 71),(R Z4400 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R Z5131 u100 100),Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z6785,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3382,Z7771,Z3382,Z3382⟩⟩,⟨⟨(R Z544 u76 76),(R Z4674 u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1290 28),Z5341,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2233,Z6912,Z2233,Z2233⟩,Z3606⟩,⟨⟨(R u71 Z748 71),(R Z4815 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1580,Z5478,Z1580,Z1580⟩,⟨(R u110 (R u108 Z2493 108) 110),Z7173,(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,Z3833⟩⟩,⟨⟨⟨Z162,(R Z4168 u114 114),Z162,Z162⟩,⟨Z971,Z5062,Z971,Z971⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5768 u114 114),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u127 Z2866 127),Z7514,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4478 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z5175,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,Z6810,Z2054,Z2054⟩,Z3430⟩,⟨⟨Z611,(R Z4748 u76 76),Z611,Z611⟩,⟨Z1379,Z5370,Z1379,Z1379⟩,⟨Z2332,Z6965,Z2332,Z2332⟩,Z3653⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z4835 u76 76),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R u28 Z1612 28),(R Z5525 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2629,Z7220,Z2629,Z2629⟩,(R Z3978 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3988 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R Z4846 u76 76) u100 100),Z811,Z811⟩,⟨(R (R Z1653 u92 92) u94 94),Z5548,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u116 Z2640 116),Z7242,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4180,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u28 Z978 28),Z5069,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1895,(R Z5857 u114 114),Z1895,Z1895⟩,⟨Z2888,Z7540,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),(R Z4488 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z5205,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2079 u72 72) u100 100),Z6818,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,Z3447⟩,⟨⟨Z625,(R Z4755 u76 76),Z625,Z625⟩,⟨(R (R Z1391 u92 92) u123 123),Z5382,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6987,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4020 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,(R Z4895 u76 76),Z877,Z877⟩,⟨(R u65 Z1703 65),(R Z5611 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,Z7293,Z2719,Z2719⟩⟩,⟨⟨Z267,Z4274,Z267,Z267⟩,⟨Z1023,Z5089,Z1023,Z1023⟩,⟨Z1937,Z6734,Z1937,Z1937⟩,⟨(R u127 Z3257 127),Z7607,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z464,Z4544,Z464,Z464⟩,⟨Z1210,Z5264,Z1210,Z1210⟩,⟨Z2131,Z6864,Z2131,Z2131⟩,Z3498⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4778 u76 76) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u28 Z1420 28) u60 60),(R Z5425 u114 114),(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨Z2408,Z7055,Z2408,Z2408⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z913 u114 114),(R Z4940 u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5658 u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7377,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z312 7),Z4334,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1075,Z5112,Z1075,Z1075⟩,⟨(R u7 Z1995 7),Z6757,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,Z7677,Z3351,Z3351⟩⟩,⟨⟨Z514,Z4602,Z514,Z514⟩,⟨(R u57 Z1248 57),Z5318,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6895,Z2207,Z2207⟩,Z3550⟩,⟨⟨(R u7 Z720 7),(R (R Z4801 u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1499 u125 125),(R Z5451 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2463,Z7122,Z2463,Z2463⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4143 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,(R Z4998 u100 100),Z950,Z950⟩,⟨(R Z1814 u100 100),(R (R Z5693 u100 100) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2851 u63 63),Z7473,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4430,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5138,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2032,Z6792,Z2032,Z2032⟩,⟨Z3390,Z7798,Z3390,Z3390⟩⟩,⟨⟨Z551,(R Z4684 u114 114),Z551,Z551⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5348,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6925,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3613⟩,⟨⟨Z770,(R Z4822 u76 76),Z770,Z770⟩,⟨(R u127 Z1588 127),Z5491,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2512 57),Z7194,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3997 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z4864 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5587 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2646 116),Z7265,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z194,Z4212,Z194,Z194⟩,⟨(R u28 Z987 28),Z5075,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1905,Z6716,Z1905,Z1905⟩,⟨(R u116 Z2923 116),Z7549,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4498 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z5223 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6831,Z2083,Z2083⟩,Z3454⟩,⟨⟨Z646,(R Z4759 u76 76),Z646,Z646⟩,⟨(R u28 Z1397 28),Z5393,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7016,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4028 u76 76) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,Z4906,Z885,Z885⟩,⟨Z1715,(R Z5626 u114 114),Z1715,Z1715⟩,⟨Z2738,Z7300,Z2738,Z2738⟩⟩,⟨⟨Z272,Z4286,Z272,Z272⟩,⟨Z1044,Z5093,Z1044,Z1044⟩,⟨Z1963,Z6740,Z1963,Z1963⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7620,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z485,Z4564,Z485,Z485⟩,⟨Z1217,(R Z5286 u114 114),Z1217,Z1217⟩,⟨(R (R Z2161 u46 46) u58 58),Z6873,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3505⟩,⟨⟨Z689,(R Z4786 u76 76),Z689,Z689⟩,⟨Z1464,Z5433,Z1464,Z1464⟩,⟨(R Z2426 u63 63),Z7062,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4108,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R Z4954 u100 100),Z917,Z917⟩,⟨Z1773,(R Z5668 u100 100),Z1773,Z1773⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7405,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4348 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u54 Z1080 54),Z5120,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2010 71),Z6763,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3357,Z7707,Z3357,Z3357⟩⟩,⟨⟨Z519,Z4631,Z519,Z519⟩,⟨(R u121 Z1270 121),Z5324,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2216 108),Z6901,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3583⟩,⟨⟨(R u71 Z733 71),(R Z4805 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1559,Z5461,Z1559,Z1559⟩,⟨(R u110 (R u108 Z2481 108) 110),Z7147,(R u110 (R u108 Z2481 108) 110),(R u110 (R u108 Z2481 108) 110)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4152,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R Z5036 u114 114),Z961,Z961⟩,⟨Z1819,Z5712,Z1819,Z1819⟩,⟨Z2855,Z7480,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z340 7),(R Z4448 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5150,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2038,Z6798,Z2038,Z2038⟩,⟨Z3415,Z7820,Z3415,Z3415⟩⟩,⟨⟨(R u28 Z558 28),Z4712,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1341,(R Z5355 u100 100),Z1341,Z1341⟩,⟨Z2313,Z6934,Z2313,Z2313⟩,Z3627⟩,⟨⟨Z774,(R Z4828 u76 76),Z774,Z774⟩,⟨(R u127 Z1594 127),Z5499,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2547 121),Z7199,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4004 u76 76) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4873 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1680,(R Z5591 u100 100),Z1680,Z1680⟩,⟨Z2655,Z7271,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4224,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1002,Z5079,Z1002,Z1002⟩,⟨Z1920,Z6720,Z1920,Z1920⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7572,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,Z4524,Z440,Z440⟩,⟨Z1193,(R Z5241 u114 114),Z1193,Z1193⟩,⟨(R u57 Z2095 57),Z6848,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3471⟩,⟨⟨Z651,(R Z4763 u76 76),Z651,Z651⟩,⟨(R u28 Z1405 28),Z5400,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7026,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3707⟩⟩,⟨⟨⟨Z35,Z4052,Z35,Z35⟩,⟨Z892,Z4914,Z892,Z892⟩,⟨Z1724,(R Z5638 u114 114),Z1724,Z1724⟩,⟨Z2764,Z7314,Z2764,Z2764⟩⟩,⟨⟨(R Z296 u72 72),Z4294,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1049,Z5097,Z1049,Z1049⟩,⟨Z1977,Z6745,Z1977,Z1977⟩,⟨Z3319,Z7654,Z3319,Z3319⟩⟩,⟨⟨(R Z489 u76 76),Z4572,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1226,Z5295,Z1226,Z1226⟩,⟨(R u108 Z2166 108),Z6886,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3521⟩,⟨⟨(R Z699 u94 94),(R Z4790 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5439,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 Z2437 127),Z7070,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4128,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,Z4963,Z932,Z932⟩,⟨Z1782,(R Z5677 u100 100),Z1782,Z1782⟩,⟨Z2825,Z7438,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),Z4358,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,(R Z5127 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6773,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3375,Z7720,Z3375,Z3375⟩⟩,⟨⟨(R Z540 u76 76),(R Z4650 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1277 121),Z5336,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2222 108),Z6906,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3593⟩,⟨⟨(R u71 Z742 71),(R Z4809 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1577 u63 63),Z5470,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u108 Z2487 108),Z7158,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3824⟩⟩,⟨⟨⟨Z159,Z4162,Z159,Z159⟩,⟨Z968,Z5058,Z968,Z968⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5739 u114 114),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u127 Z2860 127),Z7496,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4470 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),Z5169,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,Z6803,Z2047,Z2047⟩,Z3425⟩,⟨⟨Z602,(R Z4738 u76 76),Z602,Z602⟩,⟨(R u28 Z1350 28),(R Z5360 u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u110 Z2322 110),Z6941,(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3647⟩,⟨⟨Z782,(R (R Z4832 u76 76) u114 114),Z782,Z782⟩,⟨Z1600,Z5514,Z1600,Z1600⟩,⟨(R Z2556 u114 114),Z7209,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4886 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5595 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2699 116),Z7280,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4244,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 Z1009 116),Z5083,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1924,Z6726,Z1924,Z1924⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7599,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z456,Z4535,Z456,Z456⟩,⟨Z1204,(R (R Z5252 u100 100) u114 114),Z1204,Z1204⟩,⟨(R u121 Z2121 121),Z6857,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3489⟩,⟨⟨Z657,(R Z4769 u76 76),Z657,Z657⟩,⟨(R u28 Z1415 28),Z5409,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2402,Z7046,Z2402,Z2402⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4076 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z904,(R Z4931 u114 114),Z904,Z904⟩,⟨(R Z1760 u100 100),(R Z5653 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7347,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4318,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1070,(R Z5103 u100 100),Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z6752,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3325,Z7668,Z3325,Z3325⟩⟩,⟨⟨Z493,Z4592,Z493,Z493⟩,⟨(R Z1233 u72 72),Z5314,(R Z1233 u72 72),(R Z1233 u72 72)⟩,⟨Z2189,Z6890,Z2189,Z2189⟩,Z3545⟩,⟨⟨(R u7 Z713 7),(R Z4795 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5447 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z2444 127),Z7077,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3759⟩⟩,⟨⟨⟨Z88,Z4138,Z88,Z88⟩,⟨Z941,Z4988,Z941,Z941⟩,⟨Z1791,(R (R Z5687 u100 100) u114 114),Z1791,Z1791⟩,⟨(R Z2846 u63 63),Z7463,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4403,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R (R Z5132 u100 100) u114 114),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z6786,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3384,Z7776,Z3384,Z3384⟩⟩,⟨⟨Z545,(R Z4675 u114 114),Z545,Z545⟩,⟨(R u28 Z1291 28),Z5342,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2241 u123 123),Z6918,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3608⟩,⟨⟨(R u71 Z749 71),(R Z4816 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1583 127),(R Z5482 u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u110 Z2495 110),Z7174,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3837⟩⟩,⟨⟨⟨Z163,Z4170,Z163,Z163⟩,⟨(R u28 Z972 28),Z5063,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1871,Z5771,Z1871,Z1871⟩,⟨(R u127 Z2868 127),Z7516,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4480 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5180 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,Z6811,Z2055,Z2055⟩,Z3441⟩,⟨⟨Z615,(R Z4751 u76 76),Z615,Z615⟩,⟨Z1381,Z5375,Z1381,Z1381⟩,⟨Z2334,Z6974,Z2334,Z2334⟩,Z3654⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R (R Z4838 u76 76) u100 100),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1614,(R (R Z5526 u100 100) u114 114),Z1614,Z1614⟩,⟨Z2632,Z7221,Z2632,Z2632⟩,(R Z3980 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3990 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z4853 u76 76) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5566 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2642 116),Z7257,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4196,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u28 Z981 28),Z5070,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1897,Z6713,Z1897,Z1897⟩,⟨(R u116 Z2910 116),Z7541,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4490 u100 100) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R Z5210 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u72 72),Z6821,(R Z2080 u72 72),(R Z2080 u72 72)⟩,Z3449⟩,⟨⟨Z631,(R (R Z4756 u76 76) u100 100),Z631,Z631⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5384 u114 114),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7003,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4022 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z879,(R Z4898 u76 76),Z879,Z879⟩,⟨(R u65 Z1704 65),Z5614,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2722 54),Z7294,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z268,Z4276,Z268,Z268⟩,⟨Z1025,(R Z5090 u100 100),Z1025,Z1025⟩,⟨Z1951,Z6735,Z1951,Z1951⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7612,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z472,Z4556,Z472,Z472⟩,⟨Z1212,Z5265,Z1212,Z1212⟩,⟨Z2136,Z6868,Z2136,Z2136⟩,Z3500⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4781 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1447,Z5427,Z1447,Z1447⟩,⟨Z2412,Z7056,Z2412,Z2412⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4096,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z914 u114 114),(R Z4946 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1765,(R Z5659 u100 100),Z1765,Z1765⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7383,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4338,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z5115 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6758,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,Z7699,Z3352,Z3352⟩⟩,⟨⟨Z515,Z4610,Z515,Z515⟩,⟨(R u57 Z1251 57),Z5320,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2210 u44 44),Z6896,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3570⟩,⟨⟨(R u7 Z722 7),(R Z4802 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7139,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4144 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,(R Z4999 u100 100),Z952,Z952⟩,⟨(R Z1815 u100 100),(R (R Z5694 u100 100) u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2852,Z7474,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z337 7),Z4434,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5140,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2033,Z6793,Z2033,Z2033⟩,⟨Z3410,Z7803,Z3410,Z3410⟩⟩,⟨⟨(R u28 Z552 28),Z4695,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5349,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6926,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3614⟩,⟨⟨Z771,(R Z4823 u76 76),Z771,Z771⟩,⟨(R u127 Z1589 127),(R Z5494 u114 114),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2518 57),Z7195,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3998 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4865 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5588 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2649 116),Z7266,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4216,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z997,(R Z5076 u100 100),Z997,Z997⟩,⟨Z1909,Z6717,Z1909,Z1909⟩,⟨(R (R Z2928 u118 118) u128 128),Z7552,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4500 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R Z5229 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6832,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3458⟩,⟨⟨Z647,(R Z4760 u76 76),Z647,Z647⟩,⟨(R u28 Z1399 28),Z5394,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7017,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,Z4908,Z887,Z887⟩,⟨Z1717,Z5629,Z1717,Z1717⟩,⟨Z2757,Z7301,Z2757,Z2757⟩⟩,⟨⟨Z292,Z4288,Z292,Z292⟩,⟨Z1046,Z5094,Z1046,Z1046⟩,⟨(R u110 Z1965 110),Z6741,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7622,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z486,(R Z4568 u114 114),Z486,Z486⟩,⟨Z1219,Z5288,Z1219,Z1219⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6877,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3506⟩,⟨⟨(R u110 Z691 110),(R (R Z4787 u76 76) u100 100),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5434,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 Z2430 127),Z7063,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4110,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z921,Z4956,Z921,Z921⟩,⟨Z1776,(R Z5669 u100 100),Z1776,Z1776⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7416,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4350,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R Z5121 u114 114),Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6764,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3359,Z7712,Z3359,Z3359⟩⟩,⟨⟨Z531,Z4632,Z531,Z531⟩,⟨(R u121 Z1271 121),Z5327,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2217 108),Z6902,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3585⟩,⟨⟨(R u71 Z736 71),(R Z4806 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1565,Z5466,Z1565,Z1565⟩,⟨(R u110 Z2482 110),Z7149,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3821⟩⟩,⟨⟨⟨Z141,Z4154,Z141,Z141⟩,⟨Z964,Z5039,Z964,Z964⟩,⟨Z1822,Z5717,Z1822,Z1822⟩,⟨(R u127 Z2856 127),Z7490,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4450,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5151 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,Z6799,Z2041,Z2041⟩,⟨Z3418,Z7824,Z3418,Z3418⟩⟩,⟨⟨(R u28 Z560 28),(R Z4733 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1346 28),(R Z5356 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6938,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3642⟩,⟨⟨Z777,(R Z4829 u76 76),Z777,Z777⟩,⟨(R u127 Z1595 127),Z5500,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2548 121),Z7203,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4006 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z4877 u76 76) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R (R Z5592 u100 100) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z7272,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4232 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 Z1003 116),Z5080,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1921,Z6723,Z1921,Z1921⟩,⟨(R u121 Z2961 121),Z7580,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z441,Z4528,Z441,Z441⟩,⟨Z1195,Z5244,Z1195,Z1195⟩,⟨(R u57 Z2100 57),Z6850,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3472⟩,⟨⟨Z652,(R Z4764 u76 76),Z652,Z652⟩,⟨(R u28 Z1406 28),(R Z5403 u114 114),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7037,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4056,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,Z4917,Z895,Z895⟩,⟨Z1726,(R Z5640 u114 114),Z1726,Z1726⟩,⟨(R (R Z2766 u118 118) u125 125),Z7326,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z297 u72 72),Z4298,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1053,Z5098,Z1053,Z1053⟩,⟨(R u7 Z1981 7),Z6748,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3320,Z7661,Z3320,Z3320⟩⟩,⟨⟨(R Z490 u76 76),Z4576,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1229 u72 72),(R Z5299 u114 114),(R Z1229 u72 72),(R Z1229 u72 72)⟩,⟨(R u110 (R u108 Z2173 108) 110),Z6887,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,Z3522⟩,⟨⟨Z705,(R Z4791 u76 76),Z705,Z705⟩,⟨Z1484,Z5440,Z1484,Z1484⟩,⟨(R u127 Z2439 127),Z7074,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4130,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,(R Z4967 u100 100),Z935,Z935⟩,⟨Z1787,(R (R Z5681 u100 100) u114 114),Z1787,Z1787⟩,⟨Z2826,Z7455,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),Z4360,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u54 Z1092 54),(R Z5128 u100 100),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2019 71),Z6774,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3376,Z7722,Z3376,Z3376⟩⟩,⟨⟨(R Z541 u76 76),Z4654,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1282,Z5337,Z1282,Z1282⟩,⟨(R u108 Z2224 108),Z6909,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3595⟩,⟨⟨(R u71 Z745 71),(R Z4810 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1578 u63 63),(R Z5475 u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2489,Z7160,Z2489,Z2489⟩,Z3825⟩⟩,⟨⟨⟨Z160,Z4164,Z160,Z160⟩,⟨Z969,Z5060,Z969,Z969⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5740 u114 114),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u127 Z2862 127),Z7498,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z387,(R Z4472 u100 100),Z387,Z387⟩,⟨(R u7 Z1145 7),(R Z5172 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z6806,Z2052,Z2052⟩,Z3427⟩,⟨⟨Z605,(R (R Z4745 u76 76) u114 114),Z605,Z605⟩,⟨Z1358,(R Z5367 u114 114),Z1358,Z1358⟩,⟨(R u110 Z2323 110),Z6953,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3649⟩,⟨⟨Z783,(R Z4833 u76 76),Z783,Z783⟩,⟨Z1606,Z5518,Z1606,Z1606⟩,⟨(R (R Z2584 u52 52) u58 58),Z7216,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R Z4889 u76 76) u114 114),Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z5602 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z7282,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨Z247,Z4254,Z247,Z247⟩,⟨(R u116 Z1012 116),Z5084,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1925,Z6731,Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z7600,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z459,Z4536,Z459,Z459⟩,⟨Z1205,(R Z5254 u100 100),Z1205,Z1205⟩,⟨(R u121 Z2123 121),Z6858,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3491⟩,⟨⟨Z663,(R Z4771 u76 76),Z663,Z663⟩,⟨(R (R u28 Z1416 28) u60 60),Z5412,(R (R u28 Z1416 28) u60 60),(R (R u28 Z1416 28) u60 60)⟩,⟨Z2403,Z7047,Z2403,Z2403⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,Z4934,Z907,Z907⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5654 u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2771 u125 125),Z7364,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4322 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1072,Z5104,Z1072,Z1072⟩,⟨(R u7 Z1990 7),Z6753,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,Z7672,Z3326,Z3326⟩⟩,⟨⟨Z499,Z4594,Z499,Z499⟩,⟨Z1235,(R Z5315 u100 100),Z1235,Z1235⟩,⟨Z2200,Z6892,Z2200,Z2200⟩,Z3546⟩,⟨⟨(R u7 Z714 7),(R Z4796 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5448 u100 100) u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z2446 127),Z7089,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R Z4991 u100 100),Z942,Z942⟩,⟨Z1802,(R Z5688 u100 100),Z1802,Z1802⟩,⟨Z2848,Z7467,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z332 71),Z4412,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),(R Z5133 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2024,Z6787,Z2024,Z2024⟩,⟨Z3385,Z7782,Z3385,Z3385⟩⟩,⟨⟨Z547,(R Z4676 u114 114),Z547,Z547⟩,⟨(R u28 Z1302 28),Z5344,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u108 Z2269 108),Z6919,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3609⟩,⟨⟨(R u71 Z751 71),(R Z4817 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1584,Z5484,Z1584,Z1584⟩,⟨(R u108 Z2498 108),Z7182,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3839⟩⟩,⟨⟨⟨Z164,Z4172,Z164,Z164⟩,⟨Z973,Z5064,Z973,Z973⟩,⟨Z1879,(R Z5776 u114 114),Z1879,Z1879⟩,⟨(R u127 Z2869 127),Z7519,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z410,(R Z4482 u100 100),Z410,Z410⟩,⟨(R u71 Z1158 71),Z5193,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,Z6812,Z2059,Z2059⟩,Z3443⟩,⟨⟨Z620,(R Z4752 u76 76),Z620,Z620⟩,⟨Z1384,(R Z5376 u114 114),Z1384,Z1384⟩,⟨Z2336,Z6976,Z2336,Z2336⟩,Z3656⟩,⟨⟨(R Z808 u72 72),(R (R Z4839 u76 76) u100 100),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u28 Z1623 28),(R Z5528 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2633,Z7222,Z2633,Z2633⟩,(R Z3982 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34536 ok34536)
