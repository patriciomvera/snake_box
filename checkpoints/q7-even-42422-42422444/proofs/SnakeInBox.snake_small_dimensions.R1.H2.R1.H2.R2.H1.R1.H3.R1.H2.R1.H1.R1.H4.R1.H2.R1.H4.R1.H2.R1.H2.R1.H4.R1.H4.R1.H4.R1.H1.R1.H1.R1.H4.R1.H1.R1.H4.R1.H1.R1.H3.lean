import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s29836 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 8412724187497681911832) (lf 11476967587) (lf 11476967587)) (node (lf 125358554259650) (lf 8634103163766457532500) (lf 125358554259650) (lf 125358554259650)) (lf 9076870068535266164902)) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 1044936280432230536) (lf 9371927868729675431980) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12396716473473078771728) (lf 8559919828922833928200) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 132507192058063)) (node (node (lf 1812127763) (lf 100060658843655) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 8412724202890844700724) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 828753600833699860) (lf 15101272277) (lf 15101272277)) (lf 8121147495)) (node (node (lf 1269787) (lf 1117012562409111563) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 16643981388) (lf 1515673) (lf 1515673)) (node (lf 1585320401457250336) (lf 1044946176573243466) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244303))) (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 810742496027377708) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (lf 16712081641)) (node (node (lf 253969) (lf 810742499986800684) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 8855491092258906521644) (lf 3020251173) (lf 3020251173)) (node (lf 14698586323) (lf 999900281473581064) (lf 14698586323) (lf 14698586323)) (lf 9372022478413690945710)) (node (node (lf 10268876933) (lf 14227767307) (lf 10268876933) (lf 10268876933)) (node (lf 12282405043) (lf 9371999930721760002100) (lf 12282405043) (lf 12282405043)) (node (lf 122610379350171) (lf 936849887629803542) (lf 122610379350171) (lf 122610379350171)) (lf 1693419988264484952)) (node (node (lf 14832279693) (lf 1144042956669141003) (lf 14832279693) (lf 14832279693)) (node (lf 1432179319744348190) (lf 125359358771296) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 7181492323) (lf 8781695132953935151192) (lf 7181492323) (lf 7181492323)) (lf 3244321))) (node (node (node (lf 2483134469) (lf 3391851) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 9150404810258172526636) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920104516) (lf 8855473106447699329120) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407411962027)) (node (node (lf 1433739) (lf 1053936877918584843) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907620) (lf 12080218164) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 7010429357724455305228) (lf 119311307530389) (lf 119311307530389)) (lf 132507057856721)) (node (node (lf 12282175639) (lf 15704612970) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 1144014369366573110) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 936849888300892192) (lf 1826911) (lf 1826911)) (lf 1720444884563509310)) (node (node (lf 6375858207) (lf 98966247473176) (lf 6375858207) (lf 6375858207)) (node (lf 12819308721) (lf 136355146301546) (lf 12819308721) (lf 12819308721)) (lf 1603336999258325028) (lf 3244337))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 15637815463) (lf 1080958476085723180) (lf 15637815463) (lf 15637815463)) (node (lf 14027448519) (lf 9372063008604333998182) (lf 14027448519) (lf 14027448519)) (lf 69826572574827)) (node (node (lf 3288604689) (lf 954862086109429812) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 1144013269854945332) (lf 11879702695) (lf 11879702695)) (node (lf 14161600663) (lf 8560054939110678544396) (lf 14161600663) (lf 14161600663)) (lf 2007267)) (node (node (lf 88520954929289) (lf 1008922873824018516) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 9371954895824997842998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862863) (lf 8781695105466144456742) (lf 140202833862863) (lf 140202833862863)) (lf 3350935)) (node (node (lf 1297089471455674384) (lf 126454038577176) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15235326147) (lf 1144037459110920268) (lf 15235326147) (lf 15235326147)) (lf 128108608643271) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 9371954879332323426328) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276495052932) (lf 8855473099850629562452) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 66527500755045)) (node (node (lf 614411) (lf 123154362793995) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8855446056262632734764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329751184) (lf 828744803935240200) (lf 123159329751184) (lf 123159329751184)) (lf 140203773485287)) (node (node (lf 14161191059) (lf 1053942375476805639) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 9150593965840568942644) (lf 11879686289) (lf 11879686289)) (node (lf 15101272217) (lf 936849887495585812) (lf 15101272217) (lf 15101272217)) (lf 7986798647)) (node (node (lf 14698143899) (lf 1053965465221333003) (lf 14698143899) (lf 14698143899)) (node (lf 12819259547) (lf 126458065109076) (lf 12819259547) (lf 12819259547)) (node (lf 123710025113761) (lf 1044949475108126800) (lf 123710025113761) (lf 123710025113761)) (lf 3195157))) (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 8855247897879028072492) (lf 12148121765) (lf 12148121765)) (node (lf 99740291233317385788735498) (lf 8855464095949909688410) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 61030076604459)) (node (node (lf 647179) (lf 11543085067) (lf 647179) (lf 647179)) (node (lf 26941055082509) (lf 9372026947921477763116) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 8560226073697495678984) (lf 1728707) (lf 1728707)) (lf 62129856716849)) (node (node (lf 12147925125) (lf 15033491552) (lf 12147925125) (lf 12147925125)) (node (lf 1499315) (lf 12214435894) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 1071957876451164182) (lf 122610245001371) (lf 122610245001371)) (lf 136904835801273)) (node (node (lf 120956615032972) (lf 1144050653250650123) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564847) (lf 136354475212896) (lf 1564847) (lf 1564847)) (lf 15369789635) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3260783) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 119858310889516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 9150639026026098540640) (lf 1695823) (lf 1695823)) (lf 1071986469458690218)) (node (node (lf 1695879) (lf 1116987273641295883) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 7674512144379207122956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1085498367919587504)) (node (node (lf 18143619768341) (lf 16643981319) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 8486457137089800208438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451407) (lf 1071957877122252832) (lf 69825364451407) (lf 69825364451407)) (lf 140203773386943)) (node (node (lf 14966595743) (lf 8264952076524132401176) (lf 14966595743) (lf 14966595743)) (node (lf 104465954111648) (lf 139654620758136) (lf 104465954111648) (lf 104465954111648)) (lf 130307497435301) (lf 3473717))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 8265096202707324796972) (lf 12416589989) (lf 12416589989)) (node (lf 14966972619) (lf 1103463281961631756) (lf 14966972619) (lf 14966972619)) (lf 69826572574767)) (node (node (lf 10805715085) (lf 1053941275965161483) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 8486457135990288580660) (lf 12819226795) (lf 12819226795)) (node (lf 16577519767) (lf 909828289194442764) (lf 16577519767) (lf 16577519767)) (lf 2023635)) (node (node (lf 119309428007063) (lf 1035944471588290644) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416639157) (lf 9371981917422762115126) (lf 12416639157) (lf 12416639157)) (node (lf 14967070879) (lf 936849889374634032) (lf 14967070879) (lf 14967070879)) (lf 3383707)) (node (node (lf 15100813471) (lf 139648178307096) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 1117024657037197388) (lf 14161633475) (lf 14161633475)) (lf 128108608413863) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 9371972893730832941080) (lf 55528357404707) (lf 55528357404707)) (node (lf 12027736546106338197510) (lf 9371999948313946046548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132506789404901)) (node (node (lf 1663115) (lf 10201686040) (lf 1663115) (lf 1663115)) (node (lf 15772000427) (lf 8634103141776224976940) (lf 15772000427) (lf 15772000427)) (node (lf 131956429430928) (lf 7969714090555602108424) (lf 131956429430928) (lf 131956429430928)) (lf 140203773485231)) (node (node (lf 12013756563) (lf 1116992772475125814) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 8855464075059188760628) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 8781623037976501747732) (lf 1794139) (lf 1794139)) (lf 16712130743)) (node (node (lf 10805797013) (lf 1144037459110920203) (lf 10805797013) (lf 10805797013)) (node (lf 12752076954) (lf 139652204838996) (lf 12752076954) (lf 12752076954)) (node (lf 1013431976714764496) (lf 8560262132181328658494) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 819749695282135084) (lf 15369412773) (lf 15369412773)) (node (lf 1053955576127045770) (lf 8855491117547673960538) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1630363545428901930)) (node (node (lf 647215) (lf 954857688062918700) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 7822239241346715402292) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 5534689831825006821388) (lf 1744981) (lf 1744981)) (lf 1657386792661942320)) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 125356540198966) (lf 1466515) (lf 1466515)) (node (lf 990912328639266970) (lf 8560262110191096102934) (lf 990912328639266970) (lf 990912328639266970)) (lf 2007277)) (node (node (lf 2214846487) (lf 94568200896536) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 131956697071716) (lf 12819292319) (lf 12819292319)) (lf 15504007331) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 128654404042796) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 8855491123045232099428) (lf 7449747535) (lf 7449747535)) (lf 15906726117)) (node (node (lf 7600842271574581133446) (lf 1144008871808172043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 136351522422836) (lf 7449485359) (lf 7449485359)) (node (lf 14564352151) (lf 8781316788803793485836) (lf 14564352151) (lf 14564352151)) (lf 974947)) (node (node (lf 48930482233367) (lf 17046683659) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091735) (lf 9371900852629469298742) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357382577569822) (lf 8560054952304818077732) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 140203706269886)) (node (node (lf 12819095703) (lf 9371756720948718764056) (lf 12819095703) (lf 12819095703)) (node (lf 12349472928) (lf 1080980466318344268) (lf 12349472928) (lf 12349472928)) (lf 9003074083391570215076) (lf 3178813))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880997) (lf 8855392013067104190508) (lf 15637880997) (lf 15637880997)) (node (lf 16040845519) (lf 134702926594110) (lf 16040845519) (lf 16040845519)) (lf 110620845065368920025317422)) (node (node (lf 11879456905) (lf 1116991672695062580) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 9371900851529957670964) (lf 16040583343) (lf 16040583343)) (node (lf 1108004269683425430) (lf 8560199054298754662412) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1728691)) (node (node (lf 119307817394313) (lf 1080980466318344203) (lf 119307817394313) (lf 119307817394313)) (node (lf 1515703) (lf 9372026953419035902006) (lf 1515703) (lf 1515703)) (node (lf 9371954918371161129118) (lf 8781695110963702595632) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260681)) (node (node (lf 15100813457) (lf 8412670144302153367576) (lf 15100813457) (lf 15100813457)) (node (lf 55531042021443) (lf 8634058127770183745620) (lf 55531042021443) (lf 55531042021443)) (lf 135805726941383) (lf 3342667)))) (node (node (node (node (lf 1138821) (lf 3244383) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 9372026936926361485336) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893165251) (lf 8412724223781565628506) (lf 13893165251) (lf 13893165251)) (lf 16712016103)) (node (node (lf 81000834017446539126980612) (lf 1080947482513244184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8634112148975479734316) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 882806691161735176) (lf 5704933395) (lf 5704933395)) (lf 9372026984762366017710)) (node (node (lf 46732801155093) (lf 1105996) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686353) (lf 9150620987438333214772) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224275482) (lf 828753600967917590) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 2023655)) (node (node (lf 14832328845) (lf 1144040758250029158) (lf 14832328845) (lf 14832328845)) (node (lf 21206827052) (lf 128657491050586) (lf 21206827052) (lf 21206827052)) (node (lf 1013430876934635680) (lf 8781695123058330501190) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3244315))) (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 8412535047308448284716) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 9372026973210245202010) (lf 44535388921925) (lf 44535388921925)) (lf 131407546245323)) (node (node (lf 1302673) (lf 981879282806915083) (lf 1302673) (lf 1302673)) (node (lf 130304007577765) (lf 8633895980591412068404) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522515988) (lf 6124985642184786214924) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 132507192107185)) (node (node (lf 10256524826167014998022) (lf 15435874315) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098979476296319140) (lf 136351656640566) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810651) (lf 828753601639006240) (lf 1810651) (lf 1810651)) (lf 2089087)) (node (node (lf 4228112411) (lf 8486276976612030644248) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 131956831289446) (lf 12819292335) (lf 12819292335)) (lf 1876069) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 954857684640301100) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 9372063007504822370404) (lf 6375989319) (lf 6375989319)) (lf 15906676909)) (node (node (lf 5435957261) (lf 12080021515) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 1008905279020564532) (lf 4228243495) (lf 4228243495)) (node (lf 14564253847) (lf 7231862344203410636812) (lf 14564253847) (lf 14564253847)) (lf 811059)) (node (node (lf 48930482233353) (lf 126450682920967) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841239) (lf 9371927874227233570870) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195679) (lf 882806693175001126) (lf 123710025195679) (lf 123710025195679)) (lf 3195139)) (node (node (lf 53328528793625) (lf 10201169944) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033746499) (lf 1117012562409111628) (lf 5033746499) (lf 5033746499)) (lf 61029942616103) (lf 3326271))) (node (node (node (lf 9731907717) (lf 3416479) (lf 9731907717) (lf 9731907717)) (node (lf 15637880969) (lf 8412697176895033917484) (lf 15637880969) (lf 15637880969)) (node (lf 62128917192781) (lf 134705745166440) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735787)) (node (node (lf 14027202705) (lf 1144013269854748683) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 8634058110177997701172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769429) (lf 7969669061156398088212) (lf 66526963769429) (lf 66526963769429)) (lf 2007253)) (node (node (lf 7969714099905612644488) (lf 1026940568519524363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515701) (lf 15301640268) (lf 1515701) (lf 1515701)) (node (lf 53332689952801) (lf 972885284000301124) (lf 53332689952801) (lf 53332689952801)) (lf 3195149)) (node (node (lf 2617548835) (lf 8412697165899917639704) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512599404548) (lf 8634085149367948017748) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9076870068535266394310) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 8486511163792654336024) (lf 12013838499) (lf 12013838499)) (node (lf 116561454579844) (lf 8855464092651374805076) (lf 116561454579844) (lf 116561454579844)) (lf 9076870067985174806694)) (node (node (lf 106507) (lf 3473791) (lf 106507) (lf 106507)) (node (lf 1044936280432214152) (lf 8412724198492798189612) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 132506252353743) (lf 828743704423596040) (lf 132506252353743) (lf 132506252353743)) (lf 132507192058031)) (node (node (lf 5570224147) (lf 981884780365135879) (lf 5570224147) (lf 5570224147)) (node (lf 1450159) (lf 8486511179185817124916) (lf 1450159) (lf 1450159)) (node (lf 16711885013) (lf 8560054943508725055508) (lf 16711885013) (lf 16711885013)) (lf 8121147447)) (node (node (lf 1270031589404983306) (lf 1144034160575987723) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 2039993) (lf 17046683724) (lf 2039993) (lf 2039993)) (node (lf 1585320401054597152) (lf 1071967774337515594) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260687))) (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 7822230229749414133804) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979623499) (lf 9371954915616207143002) (lf 58829979623499) (lf 58829979623499)) (lf 1117024664621465828)) (node (node (lf 385041) (lf 819749693805658123) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 9150638997438796218412) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1071957875511640072) (lf 14295916739) (lf 14295916739)) (lf 1974385)) (node (node (lf 12147957909) (lf 14228217940) (lf 12147957909) (lf 12147957909)) (node (lf 1482931) (lf 9150666023434607001652) (lf 1482931) (lf 1482931)) (node (lf 121510733373595) (lf 972878684648833046) (lf 121510733373595) (lf 121510733373595)) (lf 206716307161192)) (node (node (lf 87971266199692) (lf 1117024657037197323) (lf 87971266199692) (lf 87971266199692)) (node (lf 11732696719070564040734) (lf 126458870415456) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181459491) (lf 8781695136252470034526) (lf 7181459491) (lf 7181459491)) (lf 3277089))) (node (node (node (lf 4630618117) (lf 3441003) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 9371765739143089799212) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104460) (lf 9150621011627589025888) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 131407411765419)) (node (node (lf 1695883) (lf 1080958476085460999) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907596) (lf 116560312827956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 7231790286609372577804) (lf 119311307415701) (lf 119311307415701)) (lf 132507057856689)) (node (node (lf 12282159251) (lf 16107233392) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 8043735279319965663286) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 972878685319921696) (lf 69825498701915) (lf 69825498701915)) (lf 1720444884026638398)) (node (node (lf 10805829787) (lf 810731500911099928) (lf 10805829787) (lf 10805829787)) (node (lf 12819308705) (lf 139653681234026) (lf 12819308705) (lf 12819308705)) (lf 1603338648727093284) (lf 3309873))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 1116987273641558060) (lf 12416508041) (lf 12416508041)) (node (lf 14966989007) (lf 9150666053121420951658) (lf 14966989007) (lf 14966989007)) (lf 62129856929871)) (node (node (lf 5436088337) (lf 981883683873701940) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 8043735278220454035508) (lf 12819243183) (lf 12819243183)) (node (lf 16577716423) (lf 7674638245168773726220) (lf 16577716423) (lf 16577716423)) (lf 2007251)) (node (node (lf 101715631349911) (lf 1008922871206674443) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 8486529194683838267446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862815) (lf 8560081977201117233194) (lf 140202833862815) (lf 140202833862815)) (lf 3482023)) (node (node (lf 10625756950164884619280) (lf 128653061865496) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624729795) (lf 1080989262411497548) (lf 13624729795) (lf 13624729795)) (lf 131407277777095) (lf 3162439)))) (node (node (node (node (lf 286731) (lf 3473749) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 8634103130781108699160) (lf 15235080355) (lf 15235080355)) (node (lf 125358554259588) (lf 9371981933915436531796) (lf 125358554259588) (lf 125358554259588)) (lf 66528037642343)) (node (node (lf 1155211) (lf 774702707851493400) (lf 1155211) (lf 1155211)) (node (lf 10994736874783047434250) (lf 9150593961442522431532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131955422773392) (lf 7969669054559328321544) (lf 131955422773392) (lf 131955422773392)) (lf 131407411994831)) (node (node (lf 10403111059) (lf 1053942375476805643) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 9371954894725486215220) (lf 16174686381) (lf 16174686381)) (node (lf 16711884953) (lf 972878684514615316) (lf 16711884953) (lf 16711884953)) (lf 17114800375)) (node (node (lf 1269907) (lf 1080987063388209163) (lf 1269907) (lf 1269907)) (node (lf 12819194011) (lf 128657088397396) (lf 12819194011) (lf 12819194011)) (node (lf 123709890961617) (lf 1071971072872398928) (lf 123709890961617) (lf 123709890961617)) (lf 3162391))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 9150395803058917769260) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 9150612001129799385178) (lf 120410416439491) (lf 120410416439491)) (lf 58830516477995)) (node (node (lf 385031) (lf 11543863340) (lf 385031) (lf 385031)) (node (lf 3288702989) (lf 9372062976718496792620) (lf 3288702989) (lf 3288702989)) (node (lf 1728659) (lf 8781587002582412951560) (lf 1728659) (lf 1728659)) (lf 62129454063665)) (node (node (lf 14295408773) (lf 15033171979) (lf 14295408773) (lf 14295408773)) (node (lf 12282388643) (lf 116560447045686) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 8560181045397803286550) (lf 999920078253867210) (lf 999920078253867210)) (lf 1121531563521933528)) (node (node (lf 120957017686156) (lf 1144050654123114616) (lf 120957017686156) (lf 120957017686156)) (node (lf 1564831) (lf 139653010145376) (lf 1564831) (lf 1564831)) (lf 15369789603) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 123156845821996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 9371999954911015813216) (lf 5436465227) (lf 5436465227)) (lf 1062978719843958954)) (node (node (lf 1433759) (lf 1116987274916986924) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 7969660049559096819724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1085498367919390896)) (node (node (lf 13745439023113) (lf 16644104312) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 8634031089679745056822) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913153249393756454942) (lf 8560199065293870940192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 140204243271902)) (node (node (lf 10671579287) (lf 8412526029114077249560) (lf 10671579287) (lf 10671579287)) (node (lf 12752191664) (lf 1026937269984591948) (lf 12752191664) (lf 12752191664)) (lf 9003074085041039229124) (lf 3359031))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 8412670155297269645356) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 1103466580496564236) (lf 16040714443) (lf 16040714443)) (lf 69826438324327)) (node (node (lf 11879456909) (lf 1080962874132037639) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 8634031088580233429044) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060294) (lf 936849886958714892) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 2023603)) (node (node (lf 88520954912905) (lf 1053958868151468039) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639157) (lf 8855491097756464660534) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612319) (lf 1044936280431722544) (lf 140202699612319) (lf 140202699612319)) (lf 3178761)) (node (node (lf 1319065) (lf 1116976278525280280) (lf 1319065) (lf 1319065)) (node (lf 15235375299) (lf 1144050653250650188) (lf 15235375299) (lf 15235375299)) (lf 131407143526599) (lf 3293511)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 8855473066865280729112) (lf 55528894275619) (lf 55528894275619)) (node (lf 1468229558381068294) (lf 9150666041026793046100) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 15638257893)) (node (node (lf 1155085) (lf 954846692946640920) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 8855464070661142249516) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 8560009900915381501960) (lf 1728595) (lf 1728595)) (lf 140203773452495)) (node (node (lf 14161240211) (lf 1144014369366392839) (lf 14161240211) (lf 14161240211)) (node (lf 1450129) (lf 9150611980239078457396) (lf 1450129) (lf 1450129)) (node (lf 52232909905995) (lf 828750302432985110) (lf 52232909905995) (lf 52232909905995)) (lf 17114783975)) (node (node (lf 10805797005) (lf 1053967664244621323) (lf 10805797005) (lf 10805797005)) (node (lf 11946770586) (lf 123159932829786) (lf 11946770586) (lf 11946770586)) (node (lf 1013431976714764448) (lf 8781695118660283990078) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326231))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 7822239236948668891180) (lf 15369281669) (lf 15369281669)) (node (lf 1053962173398212746) (lf 9150639022727563657306) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1630361895557480490)) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 8264961099116549947444) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369429) (lf 5682263784414951669772) (lf 48933972369429) (lf 48933972369429)) (lf 1657386792259289136)) (node (node (lf 30238247673875) (lf 15301640203) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 126456051843126) (lf 1482805) (lf 1482805)) (node (lf 999919527894007962) (lf 8781695096670051434518) (lf 999919527894007962) (lf 999919527894007962)) (lf 2007261)) (node (node (lf 4228128799) (lf 7822194189957278826520) (lf 4228128799) (lf 4228128799)) (node (lf 17114325175) (lf 136354743648356) (lf 17114325175) (lf 17114325175)) (lf 15772442819) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 131952938975276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 9150639028225121796196) (lf 5302214727) (lf 5302214727)) (lf 15906726061)) (node (node (lf 1187857) (lf 1144008872681259052) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 139650057355316) (lf 3154468903) (lf 3154468903)) (node (lf 14967054535) (lf 8559964867118130970636) (lf 14967054535) (lf 14967054535)) (lf 974931)) (node (node (lf 48929945346057) (lf 17046790270) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 8412697182392592056374) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321435) (lf 8560081973902582349860) (lf 15101321435) (lf 15101321435)) (lf 1148553160883421374)) (node (node (lf 14966579351) (lf 100065759117336) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 1117009263874179148) (lf 1597507) (lf 1597507)) (lf 9003074085041038983332) (lf 3244351))) (node (node (node (lf 1188959098322862084) (lf 3539321) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589961) (lf 9150539918246993887276) (lf 12416589961) (lf 12416589961)) (node (lf 8781650092566125297862) (lf 134704134553680) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 110621361578709332567638062)) (node (node (lf 14026940553) (lf 1116991671687872523) (lf 14026940553) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 8265123228703135580212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568620961942) (lf 8560262104693537964044) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1108019663920054450)) (node (node (lf 119309428072601) (lf 1117009264881107028) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416639129) (lf 14227767372) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 936853188446388286) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 1843361) (lf 8634031073187070640152) (lf 1843361) (lf 1843361)) (node (lf 55531042086981) (lf 9150566961834990714964) (lf 55531042086981) (lf 55531042086981)) (lf 135805726941351) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 9372062965723380514840) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777987) (lf 8486511200076538052698) (lf 15503777987) (lf 15503777987)) (lf 136905372803301)) (node (node (lf 11611021453) (lf 1116976279532273688) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131685) (lf 8855473077860397006892) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 891813890416492552) (lf 6107586627) (lf 6107586627)) (lf 8855513644349823500462)) (node (node (lf 10182981044251920580612) (lf 622603) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466419) (lf 9371981916323250487348) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 855785094336987158) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 16577781943)) (node (node (lf 10805747853) (lf 1080992560946429963) (lf 10805747853) (lf 10805747853)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 8781695125257353756746) (lf 1859683) (lf 1859683)) (lf 3277083))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 8486322023603420708908) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921869) (lf 9372063002007264231514) (lf 44535388921869) (lf 44535388921869)) (lf 131407546245291)) (node (node (lf 1433745) (lf 1008900880973791243) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 8855256909476329340980) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544182333624451366932) (lf 6272559594774731063308) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 132507192074449)) (node (node (lf 10256632915856673923078) (lf 15436177510) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1098979476296319124) (lf 139650191573046) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101305045) (lf 828755800662294560) (lf 15101305045) (lf 15101305045)) (lf 69826438225983)) (node (node (lf 6375596059) (lf 8633850929201975492632) (lf 6375596059) (lf 6375596059)) (node (lf 17114325175) (lf 136354877866086) (lf 17114325175) (lf 17114325175)) (lf 57731139018789) (lf 3391789))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 15637733541) (lf 981879282807177260) (lf 15637733541) (lf 15637733541)) (node (lf 7449731143) (lf 9150639029324633423974) (lf 7449731143) (lf 7449731143)) (lf 1080994218402152620)) (node (node (lf 2214731785) (lf 12080734260) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 1053941275965358132) (lf 7449468967) (lf 7449468967)) (node (lf 16577667223) (lf 8560027917512914272268) (lf 16577667223) (lf 16577667223)) (lf 679987)) (node (node (lf 10330573015638421454868) (lf 128649974611979) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015642742935) (lf 8412724203990356328502) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321423) (lf 891813892429758502) (lf 15101321423) (lf 15101321423)) (lf 3227907)) (node (node (lf 53328528744465) (lf 116558433779736) (lf 53328528744465) (lf 53328528744465)) (node (lf 13356277955) (lf 1144034160575987788) (lf 13356277955) (lf 13356277955)) (lf 57731273252903) (lf 3350935))) (node (node (node (lf 10268778629) (lf 3359103) (lf 10268778629) (lf 10268778629)) (node (lf 828759099600830600) (lf 8634058105779951190060) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 62128917192721) (lf 134706147819630) (lf 62128917192721) (lf 62128917192721)) (lf 132507192090831)) (node (node (lf 7674638256168252833928) (lf 12214255623) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369155862660497424) (lf 8855419039062914973748) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 53332287332377) (lf 8559964871516177481748) (lf 53332287332377) (lf 53332287332377)) (lf 2007221)) (node (node (lf 7969822190145161576596) (lf 1053962168632688730) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 15435874380) (lf 12416622745) (lf 12416622745)) (node (lf 53332287299617) (lf 1044942878038360132) (lf 53332287299617) (lf 53332287299617)) (lf 3260685)) (node (node (lf 2885984291) (lf 8634058094784834912280) (lf 2885984291) (lf 2885984291)) (node (lf 11953940565910645915652) (lf 8855446078252865290324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9076870068535266394278) (lf 3490125))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 8634085116382599184408) (lf 15235063971) (lf 15235063971)) (node (lf 125357547602052) (lf 9150611997831264501844) (lf 125357547602052) (lf 125357547602052)) (lf 1908841)) (node (node (lf 221195) (lf 3506559) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 8486511174787770613804) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 7969660047360073564168) (lf 132506252353681) (lf 132506252353681)) (lf 140203907735759)) (node (node (lf 10134659219) (lf 981884780365135883) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 8634085131775761973300) (lf 16174686383) (lf 16174686383)) (node (lf 14564368537) (lf 8560081965106489327636) (lf 14564368537) (lf 14564368537)) (lf 8523800679)) (node (node (lf 10404368998033136959498) (lf 1026943867054456843) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622809) (lf 123159530176596) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212113) (lf 972891881070067792) (lf 123710025212113) (lf 123710025212113)) (lf 3293455))) (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 8043591158634331406380) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 8486529214475047567450) (lf 58829979639883) (lf 58829979639883)) (lf 1925227)) (node (node (lf 647185) (lf 11543085063) (lf 647185) (lf 647185)) (node (lf 3020251149) (lf 9371999926323713490988) (lf 3020251149) (lf 3020251149)) (node (lf 14295916691) (lf 8560181037701221892104) (lf 14295916691) (lf 14295916691)) (lf 62129856913489)) (node (node (lf 14295441557) (lf 14630838362) (lf 14295441557) (lf 14295441557)) (node (lf 12148170915) (lf 9372026952319524274228) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066955) (lf 999900282413105174) (lf 122610245066955) (lf 122610245066955)) (lf 206716307161176)) (node (node (lf 120957017735316) (lf 1117024658312331376) (lf 120957017735316) (lf 120957017735316)) (node (lf 11732696719070564040734) (lf 128657893703776) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15504023779) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3457387) (lf 4630814725) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 11543347244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495237412451287052) (lf 9371981940512506298464) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 129207851638955)) (node (node (lf 1302663) (lf 1080958476085461003) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 119858847760436) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 7305577262904345001996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507057660081)) (node (node (lf 6715326495144419672198) (lf 16107044875) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544503578662) (lf 8265096208204882935862) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 999900283084193824) (lf 69825498701903) (lf 69825498701903)) (lf 14093884494345342271550)) (node (node (lf 10805829783) (lf 7822230218754297856024) (lf 10805829783) (lf 10805829783)) (node (lf 12819243169) (lf 136355548954736) (lf 12819243169) (lf 12819243169)) (lf 130307766132933) (lf 3326257))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 15637880999) (lf 1144008871808434220) (lf 15637880999) (lf 15637880999)) (node (lf 16040730831) (lf 9372063010803357253738) (lf 16040730831) (lf 16040730831)) (lf 69826572574823)) (node (node (lf 5436219409) (lf 1008905281637974068) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 8265096207105371308084) (lf 16040468655) (lf 16040468655)) (node (lf 14966907031) (lf 8560081960708442816524) (lf 14966907031) (lf 14966907031)) (lf 2007219)) (node (node (lf 101715094462601) (lf 1008922874092453972) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 9150611981338590085174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070927) (lf 936849888971980842) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 1319071) (lf 131951596797976) (lf 1319071) (lf 1319071)) (node (lf 14161600707) (lf 1117018059967332428) (lf 14161600707) (lf 14161600707)) (lf 131407277777063) (lf 3211591)))) (node (node (node (node (lf 548875) (lf 3490133) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 8855464059666025971736) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 8855491114249139077204) (lf 1630279) (lf 1630279)) (lf 66528037642341)) (node (node (lf 1269899) (lf 774702701744422923) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 9371954890327439704108) (lf 11745468587) (lf 11745468587)) (node (lf 1080987069898670224) (lf 8559964864919107715080) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 131407411994799)) (node (node (lf 12013723795) (lf 1080963973643681803) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 8486529193584326639668) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930389) (lf 1044936278552674324) (lf 136904298930389) (lf 136904298930389)) (lf 16712130791)) (node (node (lf 14698111123) (lf 1117015861950873696) (lf 14698111123) (lf 14698111123)) (node (lf 12752142506) (lf 131955623329876) (lf 12752142506) (lf 12752142506)) (node (lf 123709890896033) (lf 1044953873154637912) (lf 123709890896033) (lf 123709890896033)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 9371756731943835041836) (lf 15369347237) (lf 15369347237)) (node (lf 129207314768067) (lf 9371972930014716657754) (lf 129207314768067) (lf 129207314768067)) (lf 1630363545429098570)) (node (node (lf 385055) (lf 94563100622859) (lf 385055) (lf 385055)) (node (lf 3020201997) (lf 100067638165556) (lf 3020201997) (lf 3020201997)) (node (lf 14698569923) (lf 8560262102494514708488) (lf 14698569923) (lf 14698569923)) (lf 1657386792662138960)) (node (node (lf 14295670933) (lf 15033524320) (lf 14295670933) (lf 14295670933)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 8560199059796312801302) (lf 999920078253867162) (lf 999920078253867162)) (lf 1121531563521933496)) (node (node (lf 1302559) (lf 6641602569237720039448) (lf 1302559) (lf 1302559)) (node (lf 2089151) (lf 126459138850916) (lf 2089151) (lf 2089151)) (lf 15772475619) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 125355869110316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 9372026976508780085344) (lf 5436465223) (lf 5436465223)) (lf 1071985919098699946)) (node (node (lf 1695903) (lf 1144008871808172039) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 128654940913716) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 8191020978444014092300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1085498367650955440)) (node (node (lf 48929945346069) (lf 16644137080) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957911) (lf 8855392018564662329398) (lf 101717107957911) (lf 101717107957911)) (node (lf 105785658228184424664121374) (lf 8560262115688654241824) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 140204243271870)) (node (node (lf 12819095707) (lf 8633886957998994522136) (lf 12819095707) (lf 12819095707)) (node (lf 12752191648) (lf 1035944469373550668) (lf 12752191648) (lf 12752191648)) (lf 9003074085041039229092) (lf 3424567))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 15637815461) (lf 8486457131592242069548) (lf 15637815461) (lf 15637815461)) (node (lf 14966972615) (lf 1103475377529241626) (lf 14966972615) (lf 14966972615)) (lf 69826438324303)) (node (node (lf 14026940557) (lf 1080962875676033076) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 8855392017465150701620) (lf 12819226791) (lf 12819226791)) (node (lf 999917878626533526) (lf 1044936278015803404) (lf 999917878626533526) (lf 999917878626533526)) (lf 1859795)) (node (node (lf 119309428007061) (lf 1053958868151468043) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974297) (lf 9150639002936354357302) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114587343) (lf 7969930285327948841008) (lf 17114587343) (lf 17114587343)) (lf 3211529)) (node (node (lf 15100813465) (lf 1143997876692156440) (lf 15100813465) (lf 15100813465)) (node (lf 8338874188302428700867) (lf 8412697198885266473044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143526567) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 9150638986443679940632) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229558850871302) (lf 9372026969911710318676) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 136905372803303)) (node (node (lf 9887652990688889487364) (lf 1008889888475185176) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15771984035) (lf 9150611975841031946284) (lf 15771984035) (lf 15771984035)) (node (lf 6107603027) (lf 828753600028393480) (lf 6107603027) (lf 6107603027)) (lf 140203773452463)) (node (node (lf 7748434236364146507923) (lf 1144014369366392843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1974449) (lf 9371972909123995729972) (lf 1974449) (lf 1974449)) (node (lf 52232909840411) (lf 7969714098252183502870) (lf 52232909840411) (lf 52232909840411)) (lf 2089207)) (node (node (lf 14832378011) (lf 1080989262411497483) (lf 14832378011) (lf 14832378011)) (node (lf 104465551409306) (lf 125358956118106) (lf 104465551409306) (lf 104465551409306)) (node (lf 1013431976714698912) (lf 7969930296323065118788) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 8043600165833586163756) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053962173196812426) (lf 9371999951612480929882) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 13355938164155175485482)) (node (node (lf 1187979) (lf 981879282806915079) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 8412535051706494795828) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 5903624713299868942348) (lf 46734814781461) (lf 46734814781461)) (lf 132507192107241)) (node (node (lf 30238650343447) (lf 15301959780) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557072917) (lf 128655075131446) (lf 3557072917) (lf 3557072917)) (node (lf 15101305051) (lf 936849887898239002) (lf 15101305051) (lf 15101305051)) (lf 1941725)) (node (node (lf 6375612447) (lf 8264916047727113371672) (lf 6375612447) (lf 6375612447)) (node (lf 17114325167) (lf 139653278580836) (lf 17114325167) (lf 17114325167)) (lf 15772442787) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 136350985551916) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 9371999957110039068772) (lf 6375989323) (lf 6375989323)) (lf 16175177957)) (node (node (lf 1140957193) (lf 819754097288069172) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 954862082686812212) (lf 4228243499) (lf 4228243499)) (node (lf 16577716441) (lf 6272586616372495335436) (lf 16577716441) (lf 16577716441)) (lf 974899)) (node (node (lf 18143619751945) (lf 125351037075467) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 8634058111277509328950) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195727) (lf 936849888569327652) (lf 123710025195727) (lf 123710025195727)) (lf 3162371)) (node (node (lf 14966841503) (lf 7822239225953552613400) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 1053962166686400588) (lf 4765294659) (lf 4765294659)) (lf 1892455) (lf 3277119))) (node (node (node (lf 1188963496369373188) (lf 3187075) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637881009) (lf 9371900847131911159852) (lf 15637881009) (lf 15637881009)) (node (lf 1712209) (lf 134704671424600) (lf 1712209) (lf 1712209)) (lf 110621361578709332299202606)) (node (node (lf 11879587985) (lf 1144013269854748679) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 8412697181293080428596) (lf 1450033) (lf 1450033)) (node (lf 1108007568218308758) (lf 8781695091172493295628) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 2040053)) (node (node (lf 119309428007049) (lf 1117009263874179083) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622839) (lf 14630469708) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018385) (lf 909834889216999492) (lf 53332690018385) (lf 53332690018385)) (lf 3326217)) (node (node (lf 15100813457) (lf 8855392002071987912728) (lf 15100813457) (lf 15100813457)) (node (lf 55531042021381) (lf 8412724220483030745172) (lf 55531042021381) (lf 55531042021381)) (lf 131407143297191) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 6715425585324827770924) (lf 11611185315) (lf 11611185315)) (node (lf 15503843527) (lf 8634085152666482901082) (lf 15503843527) (lf 15503843527)) (lf 16175145189)) (node (node (lf 11610988677) (lf 1116976278524854283) (lf 11610988677) (lf 11610988677)) (node (lf 3288703019) (lf 9150620983040286703660) (lf 3288703019) (lf 3288703019)) (node (lf 6107586579) (lf 936849886690279432) (lf 6107586579) (lf 6107586579)) (lf 9372026984762365821102)) (node (node (lf 12147925139) (lf 1138764) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 8855491096656953032756) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 882806692101259286) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 2023607)) (node (node (lf 14832378005) (lf 1117021358502264843) (lf 14832378005) (lf 14832378005)) (node (lf 69823216672815) (lf 136354072559706) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913040483) (lf 8781623070961850581072) (lf 6913040483) (lf 6913040483)) (lf 3326235))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 8633895976193365557292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (lf 130307900137643)) (node (node (lf 1695889) (lf 1026915279751708683) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 9150404814656219037748) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531270608053633044) (lf 6493920523659648335884) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 132507192074417)) (node (node (lf 10256632915856606773254) (lf 15704342535) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098977826827436180) (lf 1053942375476985910) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843421) (lf 7969786161343779700768) (lf 1843421) (lf 1843421)) (lf 1720444884563640414)) (node (node (lf 4228112407) (lf 9150359763266782461976) (lf 4228112407) (lf 4228112407)) (node (lf 17114325167) (lf 139653412798566) (lf 17114325167) (lf 17114325167)) (lf 1603338648727339076) (lf 3178801))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (node (lf 12416589991) (lf 1008900880974053420) (lf 12416589991) (lf 12416589991)) (node (lf 7449862223) (lf 9150666050922397696102) (lf 7449862223) (lf 7449862223)) (lf 1957999)) (node (node (lf 3288473609) (lf 98961147199499) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 1080962874132234292) (lf 7449600047) (lf 7449600047)) (node (lf 14967005383) (lf 828753600296828940) (lf 14967005383) (lf 14967005383)) (lf 1666396739890462770)) (node (node (lf 88520954929301) (lf 136347495530507) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 8634085132875273601078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114603743) (lf 936849888703545382) (lf 17114603743) (lf 17114603743)) (lf 3252619)) (node (node (lf 1297054836638023696) (lf 123155503644696) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 13624713411) (lf 1035951066443415628) (lf 13624713411) (lf 13624713411)) (lf 61029808136231) (lf 3178821))) (node (node (node (lf 10268844169) (lf 3383707) (lf 10268844169) (lf 10268844169)) (node (lf 1044936280432230564) (lf 8855419034664868462636) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12396644407632502292496) (lf 1103512766159634536) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 132507192090799)) (node (node (lf 1204243) (lf 12214919222) (lf 1204243) (lf 1204243)) (node (lf 1369155862660481040) (lf 9150566944242804670516) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 66526426865689) (lf 828750302298767380) (lf 66526426865689) (lf 66526426865689)) (lf 2023543)) (node (node (lf 7969822190145161576584) (lf 1053962166686400523) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622837) (lf 15704342604) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457315920) (lf 1044943977549987910) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162383)) (node (node (lf 2886000675) (lf 9150566928849641881624) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 9150593983432754987092) (lf 125908377182403) (lf 125908377182403)) (lf 8781695141208057757862) (lf 3178833))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 8855446045267516456984) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 9371972926716181774420) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129454243941)) (node (node (lf 352267) (lf 1105931) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 8634085127377715462188) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 131956429430990) (lf 8559955857719852957704) (lf 131956429430990) (lf 131956429430990)) (lf 140203907735727)) (node (node (lf 10403094675) (lf 1026920777309929483) (lf 10403094675) (lf 10403094675)) (node (lf 1450157) (lf 8855446060660679245876) (lf 1450157) (lf 1450157)) (node (lf 16711950553) (lf 855785094202769428) (lf 16711950553) (lf 16711950553)) (lf 8523800631)) (node (node (lf 1302683) (lf 1053965467167572064) (lf 1302683) (lf 1302683)) (node (lf 12819259563) (lf 125358553464916) (lf 12819259563) (lf 12819259563)) (node (lf 123710025179345) (lf 999913478834339920) (lf 123710025179345) (lf 123710025179345)) (lf 3326223))) (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 8264952087519248678956) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291179273090748661770) (lf 8634103167064992415834) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 61030076801099)) (node (node (lf 385035) (lf 11543830572) (lf 385035) (lf 385035)) (node (lf 3288703013) (lf 9150666019036560490540) (lf 3288703013) (lf 3288703013)) (node (lf 1794259) (lf 8560199052099731406856) (lf 1794259) (lf 1794259)) (lf 62129856913457)) (node (node (lf 117110136316053) (lf 14630469643) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 9372062981116543303732) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 1044936278686892054) (lf 122610245066907) (lf 122610245066907)) (lf 206716307046488)) (node (node (lf 120957017735308) (lf 1144046255204073483) (lf 120957017735308) (lf 120957017735308)) (node (lf 1564855) (lf 131956428636256) (lf 1564855) (lf 1564855)) (lf 15772459235) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3506539) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 116559775957036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920055308) (lf 8855491120846208843872) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1071986469458690250)) (node (node (lf 1433735) (lf 1116987274648551468) (lf 1433735) (lf 1433735)) (node (lf 1062946280693858444) (lf 123157382692916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 7453151215494289850380) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1085498367919587536)) (node (node (lf 1253401) (lf 16107266160) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 8412670160794827784246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701855) (lf 1044936279357980704) (lf 69825498701855) (lf 69825498701855)) (lf 140204310388927)) (node (node (lf 12819112095) (lf 8043591147639215128600) (lf 12819112095) (lf 12819112095)) (node (lf 12416589985) (lf 139654083887216) (lf 12416589985) (lf 12416589985)) (lf 128108474179749) (lf 3391797))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 15637733513) (lf 8043735273822407524396) (lf 15637733513) (lf 15637733513)) (node (lf 13893198023) (lf 9372063014101892137072) (lf 13893198023) (lf 13893198023)) (lf 69826572574799)) (node (node (lf 9731940489) (lf 1053941275965161479) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 8412670159695316156468) (lf 11745452199) (lf 11745452199)) (node (lf 16577716375) (lf 882806691430170636) (lf 16577716375) (lf 16577716375)) (lf 2023651)) (node (node (lf 119307280507017) (lf 1026937269984591883) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 9371972910223507357750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587355) (lf 8560262121186212380714) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 15100813471) (lf 136349643374616) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 1144040757645852748) (lf 15235342531) (lf 15235342531)) (lf 135805324288199) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 9150611964845915668504) (lf 1351717) (lf 1351717)) (node (lf 1468216364241534982) (lf 9150639019429028773972) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 1621357445551800420)) (node (node (lf 1400971) (lf 10201653272) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 8486529189186280128556) (lf 11611234467) (lf 11611234467)) (node (lf 1080987069898670224) (lf 828750301493461000) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 140203773485263)) (node (node (lf 14161207443) (lf 1116992771199516683) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 8634103146174271488052) (lf 16174686381) (lf 16174686381)) (node (lf 1117015867454554264) (lf 7674755343157132083220) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 2040055)) (node (node (lf 1794203) (lf 1117015860944044043) (lf 1794203) (lf 1794203)) (node (lf 12752142490) (lf 136353669906516) (lf 12752142490) (lf 12752142490)) (node (lf 123709622460577) (lf 1071984267011932264) (lf 123709622460577) (lf 123709622460577)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 100067101294636) (lf 12148056197) (lf 12148056197)) (node (lf 981897982089117834) (lf 8855473103149164445786) (lf 981897982089117834) (lf 981897982089117834)) (lf 1630363545429098538)) (node (node (lf 647199) (lf 954857684640038919) (lf 647199) (lf 647199)) (node (lf 11068262641749675245580) (lf 819754093328646196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569875) (lf 8781695088973470040072) (lf 14698569875) (lf 14698569875)) (lf 1657386792662138928)) (node (node (lf 7822230218758660702340) (lf 15301640199) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466531) (lf 123157516910646) (lf 1466531) (lf 1466531)) (node (lf 999920078253801626) (lf 8560226081394077073430) (lf 999920078253801626) (lf 999920078253801626)) (lf 1121531563521802424)) (node (node (lf 2214846491) (lf 6715389545532692463640) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 128658162139236) (lf 12819292335) (lf 12819292335)) (lf 15504007363) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 126455380754476) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 9372063005305799114848) (lf 6376005711) (lf 6376005711)) (lf 16175177963)) (node (node (lf 1695919) (lf 1144008872412823596) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 131953475846196) (lf 4228259887) (lf 4228259887)) (node (lf 14967054547) (lf 8559955859918876213260) (lf 14967054547) (lf 14967054547)) (lf 1085497268139327664)) (node (node (lf 18143619768329) (lf 17046757502) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 9150539923744552026166) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357932668928030) (lf 8781695102167609573408) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 140204243140798)) (node (node (lf 14966579355) (lf 8855247886883911794712) (lf 14966579355) (lf 14966579355)) (node (lf 12752126112) (lf 1053958868151468108) (lf 12752126112) (lf 12752126112)) (lf 9003056068993060733092) (lf 3522871))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 8634031084182186917932) (lf 12416491657) (lf 12416491657)) (node (lf 16040714439) (lf 1103492969715548186) (lf 16040714439) (lf 16040714439)) (lf 69826438324271)) (node (node (lf 10805715081) (lf 1080962874132037643) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 9150539922645040398388) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621060246) (lf 7453376395475658784780) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1859763)) (node (node (lf 101715631349897) (lf 1080980467862077524) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297269) (lf 9371999931821271629878) (lf 136901614297269) (lf 136901614297269)) (node (lf 17114587295) (lf 8560262124484747264048) (lf 17114587295) (lf 17114587295)) (lf 3227913)) (node (node (lf 1319057) (lf 8043735262827291246616) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 8486484175180238897236) (lf 1613893) (lf 1613893)) (lf 127008828350631) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 55528357404677) (lf 9371999915328597213208) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736546106338197510) (lf 9372062998708729348180) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175145191)) (node (node (lf 9887797105876965343236) (lf 1008889885857349643) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8633859947400709554314) (lf 9371972904725949218860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933443) (lf 855785093397463048) (lf 5704933443) (lf 5704933443)) (lf 9372026984762366017742)) (node (node (lf 1220629) (lf 622599) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 8855473082258443518004) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224275530) (lf 8560009908611962896406) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 17114783927)) (node (node (lf 10403094669) (lf 1144039658134208523) (lf 10403094669) (lf 10403094669)) (node (lf 434221) (lf 126458467762266) (lf 434221) (lf 434221)) (node (lf 1013431976446263456) (lf 8781695121958818873412) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195163))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 8264961094718503436332) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634058124478159274122) (lf 9150666044325327929434) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131407546245347)) (node (node (lf 1187975) (lf 981879285827190828) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 8486322028001467220020) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522516036) (lf 6051198665889813790732) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 132507192107217)) (node (node (lf 84022336846697872777953286) (lf 15436144742) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 131953610063926) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853205) (lf 8781695098869074690074) (lf 14832853205) (lf 14832853205)) (lf 16376496348)) (node (node (lf 2080595991) (lf 8412490000317058220056) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 128658296356966) (lf 17114325151) (lf 17114325151)) (lf 8634112179769926238370) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 139649520484396) (lf 12416508069) (lf 12416508069)) (node (lf 7449731147) (lf 9150666049822886068324) (lf 7449731147) (lf 7449731147)) (lf 16175177901)) (node (node (lf 3288473613) (lf 12080701492) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 981883680853688372) (lf 7449468971) (lf 7449468971)) (node (lf 14967054487) (lf 7453178237092054122508) (lf 14967054487) (lf 14967054487)) (lf 811091)) (node (node (lf 48929945329673) (lf 125353654517836) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669463) (lf 8855419040162426601526) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862875) (lf 8191237164420267802660) (lf 140202833862875) (lf 140202833862875)) (lf 3187075)) (node (node (lf 1318945) (lf 8412535036313332006936) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1080983764853276748) (lf 5033730115) (lf 5033730115)) (lf 61029942616135) (lf 3309887))) (node (node (node (lf 1188963496839159814) (lf 3219847) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637815433) (lf 8265123224305089069100) (lf 15637815433) (lf 15637815433)) (node (lf 62128917192783) (lf 134705074077790) (lf 62128917192783) (lf 62128917192783)) (lf 132507192090855)) (node (node (lf 14027071633) (lf 1144013270459334708) (lf 14027071633) (lf 14027071633)) (node (lf 1369121227842879504) (lf 8486484157588052852788) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1777753) (lf 828744804740546580) (lf 1777753) (lf 1777753)) (lf 2007269)) (node (node (lf 6789122479188201341064) (lf 1008926169741606923) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 15033172044) (lf 12416639129) (lf 12416639129)) (node (lf 53332690018337) (lf 936856486981271620) (lf 53332690018337) (lf 53332690018337)) (lf 3178765)) (node (node (lf 1335331) (lf 9371900836136794882072) (lf 1335331) (lf 1335331)) (node (lf 11953868503918561476612) (lf 8486511196778003169364) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 135805189808295) (lf 3440973)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 98967589650476) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177349128326) (lf 8855446081551400173658) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712016101)) (node (node (lf 774698310208405636) (lf 1143997877296545816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131661) (lf 9371981911925203976236) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 972878683709308936) (lf 1745107) (lf 1745107)) (lf 9372026984762097385646)) (node (node (lf 14295408787) (lf 14228185172) (lf 14295408787) (lf 14295408787)) (node (lf 3691405331) (lf 9150639001836842729524) (lf 3691405331) (lf 3691405331)) (node (lf 12765570287405265141786) (lf 891813891356016662) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 2039929)) (node (node (lf 14832377997) (lf 1117021359777448042) (lf 14832377997) (lf 14832377997)) (node (lf 69823216672799) (lf 139652607492186) (lf 69823216672799) (lf 69823216672799)) (node (lf 7181475939) (lf 8781695128555888640080) (lf 7181475939) (lf 7181475939)) (lf 3178785))) (node (node (node (lf 1409392645) (lf 3359083) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 8855256905078282829868) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9371972933313251541088) (lf 44535388872717) (lf 44535388872717)) (lf 131407411962059)) (node (node (lf 1302667) (lf 1035922481624170540) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 9371765743541136310324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522401300) (lf 828743704692031500) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 132507191877809)) (node (node (lf 10671562903) (lf 15704342539) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296204436) (lf 1080963973643862070) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810645) (lf 891813892027105312) (lf 1810645) (lf 1810645)) (lf 1720444884563640382)) (node (node (lf 6375596055) (lf 9371720692151699734552) (lf 6375596055) (lf 6375596055)) (node (lf 17114325151) (lf 131957099724906) (lf 17114325151) (lf 17114325151)) (lf 1603338648727339044) (lf 3211569))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 1053936877918847020) (lf 11879637129) (lf 11879637129)) (node (lf 14027448523) (lf 9372026979807314968678) (lf 14027448523) (lf 14027448523)) (lf 62129856929895)) (node (node (lf 5435957257) (lf 98965375254580) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 1116991671688069172) (lf 11879702699) (lf 11879702699)) (node (lf 14967005335) (lf 7453232280287582666764) (lf 14967005335) (lf 14967005335)) (lf 2023669)) (node (node (lf 101715094462613) (lf 1008922871206674439) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 8855446061760190873654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321375) (lf 8560262118987189125158) (lf 15101321375) (lf 15101321375)) (lf 3318163)) (node (node (lf 10625756950164884619280) (lf 125354526933016) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161584323) (lf 1117015860944044108) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118798886) (lf 3195205))) (node (node (node (lf 684626317392527492) (lf 3408255) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1044931881714614408) (lf 9150566939844758159404) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12396716465226540220432) (lf 5460866824533992112136) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 140203907735783)) (node (node (lf 1543675923) (lf 12214255627) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 9371927873127721943092) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769369) (lf 7969714097152671875092) (lf 66526963769369) (lf 66526963769369)) (lf 8523817079)) (node (node (lf 7969822190145161560200) (lf 1117012563415990362) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622745) (lf 16107044940) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457315872) (lf 936859785516154954) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211535)) (node (node (lf 11208532131) (lf 9371927857734559154200) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 9371954912317672259668) (lf 125908377182341) (lf 125908377182341)) (lf 9076843046387410583718) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p29836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5747234e958b6600ca0b0c067038a05840a24e65859e038417b47b59cca1ed23aec0850372040403082d903fa0d0c3ae4e2b837201841a18e94808f011c0328e2a9dcb171c2024ee3804200bc20f4ee18d763b7e2c7848e8ebb0a2c3ae87b69dbb15c471ac4a70a611f5e32982c28f5720743eb43a585b206e471a83a50f5621943e947f18fb61fc276dc069038a0d4c0a24ed9838a03426dec04d1b793b5e17586a09dab11b4301424780c2091a3c1c0ef00ff019403f40b38f0602ca769c06106861e9a768c0f908c20342767c0f90ebf118c06840998ebe0262766c30301a13b2e3f1876a9d931e5c3f24ec79d26078a3d3c7a701653b161698e349d8703e43f347ef90ee1fba3f3c08f05be0342219c09108651df602e80b30efa21d43b58073000a38da188c31101a11e06059877d0f0221d4432876b0fce01c4003840e9d7f02cc3be878110ea21943b587e71d7e103a21bc091086d3b0603482e101a13aee0dc80851d753afe00380729d7b0d0c3d74ebb82020d0c3c64eb98ae6153a75bc76f0f6d3ad606e84531ce139a6225805d1cd13ace06e84590bb639c2758c7fd08fd1e1e3c380b29d5f1cec1d24ead81661df443a876b00e53aae02e814f02713aa62bc8dca9ce3017473847578eae1052753c77d01653a9618a83ce9c6f38dc123485f90f2217c36e4ea180ba3a82751c76f0f8101de02e80769d4300ec0374e9f829e036c16687ae9d3b01747174e458af212023d7c05d1cce20743d78245001e00147224e6780ba1dcc3c88e668f4f1e9c1254e9b80ba053c09d47d590961f52727ce5f0f311d6600a80b31c9e1d623dcc81d0f711f8643287e09d33041474047ed8fb61fb23afc75f01651dfe3bf80b29ca302cc72881829b9702cc2408dcb0ef93a5e73e81dc9d2b040409b4287810e0a1a749ce5f0f41389624a84fd1c491246248857e9d231bfc3914e8f90fe204643c881090d721b443547858f0a02ca403c879100d3a361b883ca9d1709541af4e8983e60f3a743c6091b6d21ee43e887b1c411e263c488770ed93a1623280d09d0711c42b84e8180ce07441a881448f6721d43d94e7f90ca1eaa73ec7a10edf21943b74e7b829e07723c6c05f01661e043aec75d0f1a04f273cc7b51cca0be23bcc8770ef138c671882f89cef36a44164e3f8dba38fc4164e6b810e01840fe8e6b051239d63d48e5b90ee1ed23d3ce5b0f551dde0f983d08ec30184735475f8efa21d43bb47578fda02cc3b0878688231e9c3d787570ebe1dac3f584109ce71e040594e7181661df43c087570eba1dac3f38411882201ca737c8650fcd39b63d7881d0fd539ae0fe82469cd30f6420b416b809205aa733c06f000604da04ac09505ee1de4732c8770f7d398e0488e6188be034272ece5d0165397e432878c9cbb1e3472dc8650f011f0e3af87c28823001c208478b90ea1e2a725c05f1c95396602f803b01b6053c717c06f016638bc3b5479b90961e6a720ce410f4d395e0db81369cab21d43d3479790ee1e5a3f1c8750fc5394e05987810eba1f9c2074e518f2e393e43b877e9c9b03840ee80b31c5e1e7a725c1011c9302cc3c0875d0f1a04e2723c10502891e3e3c7884b0f59391609b806f1c871e2c720c8750ed538fe43e885c9c7b03847194e3b8ebe1eba71cc87f108321e44204e378f5e02cc3af87849c6b07f41224e3385ee38c605987bd1c5f21d43be4e2d84da0f4242bc8830d5e1d8e3b188569c57039c03f4e298dfe1cfc6d5cdab0e41389e1188de29b5f1bfc6d747cf8cfe1d323b3c7670f9d082e37c85030e5d0826104820b0de5389625c8765901a1c943b288708ed31da443d4e2382820d8a710c6ff0e81387e43487c790f21f1a70ec6fb1c391da63b488670e493876190833a9c371c4437a83750e5d386637a86210e59385e37f87249c2b08140194e13901212e2708c7070e811f2e43e87ca9c1f201c43c88229c1b04940d24e0b8df2127c282853f024a131a430c8610db9202643688089c131c2c3a64e078ac237e23cac7650f293816402880f90fa203a701c80f10fa219a700c1f30b3137fe28c8dfd8dba204c43688609bf70e3c1c8832f052d37e618c830501a116de016802f0b6d37de10682eb052d37d617382969be7125424e83f7002a1f7443a87549be31cf4356887b10fa21426f7c57d092321ac4368824890f121c05e84909bdb006c01784028407080c10083929bd70e3c1c9808f04020ba414b4de9875a0e3a6f3c4e509ba04526e4c3e31b913796048846707c610da6f1c6fb06f20ce26f0c2f90f4e21d43de4ddf80d61c6420f416b80ca03bc0b5807e9bbb1fa42f3c84b0f1d178620f85e10bce1bca6edc3230671376604783929baf030c0648032840b080c10286f289db1c64276806b08ce107a6eac70f0e55374e23880d09ba31b9c37684ee9b9f150c2c04dcd81de01940b8807e9b9721d43fe4dc98122119c21744f389e61ba4276458d8b1a1cda2c2c5850e6d371e37d82310ba5371627784ed0e32370a6ddc09107ba36ea6e1c4611b8301ac1ed841e9b7f0194230841e9b7b0194079807e9b77117c21742278476089c0194db98e0613fc3924db78e4616fc6dac869105f21e44174db3884614726d8c5f51b4936be3918dad8e7e36ae4338da990fa21ea6d3c7030e49129625184a50065369610382e704a5) (ReplayFast.packedGroup 6 0x1cf2804c3d11e3e1662803c1d70afd40162ce85be906f177c41b882ca00715fc800c82911093ffe18383d09ffb08a419c4ffb82460dfc19d4ff98a761cda7fbc53b0989186e388861a9feb129c2964ff38cc21cfa7f8c64f0e6d3fbe1f1841e8e5f1c3c3974fed8cb21cda7f5c8311085102e32a86ce8803100400f840a9fd3014c7f3c3dd08053f962a1857e9fc714dc25084c69fc321a470b4fdf86460e4a7eec807105e16f436b84b69fb712842654fd98dee1cda7ebc32306793f560c781a89fa705047e8c71d09e93f3e38e83609f9b0c543644fb79f6e3efa264c49f09913f2e41f86329f93127c2634fc78e3a05041b04237846e376a7e2c6fb0e6d3f0e14883929f8315042964fbf8cc218c27dec5a70c8d3eee0f983cc9f730e6c1c74fb7907a1fca7dac71d028214142774fb38a86146a7d8c08501123db424a8e139c26204a7d7c6530e6d3eb618a83d09f5721a43924fa98a723e9e0c7852c9f4b1b4c3924fa38b5616a40194fa1894214aa188c089010e18c2180c301062107c634380d083cf07c40f380d09f3f21ac6d34f9d825a0cf27cdc125098d3e66178869a9f2f1c543a74f958c1a1c8230dc61b0e593e4e14886489f2305b40d24f8f85220e327c6c2911f170c8c1c64f89861e1b2a7c3c201052d3e1604480831ef53e0e1bc8dda9f0302240438f709eff21ac4214f7d860e0f2a7bdc47908853de64098f7790d61c927bac4631ee712140684f718b3e18ca7b7c12d098d3db624a851c9ed701843f58e6f1c7639cc00582469ed3022422b882a9ecf1de43f24ce381be035406e8ce29ecb0f647b1c4171ec33b2c0394f5f839203dc3af4f5d859e0e827adc03d1eb303740394f57859e3d563c287ab07413d4e29e81aa9ea300f420b8f4f9d9601c20b0c10b02c13d362b28f4b894e14aa7a4c0bd01763bfc2d6869c9e8f057c0a2406f836601ba7a2c1bd068604da7a1c4a70a6a154c2954f41828a135c0bf4e7d8ca239f273cc29b03f639e274ac58b0e6d1afe35f848e8b6b16d474a45f18bd617c43794f3f8a7e1cda79ec3e707ca1bca79dc7ed081d394604382d51ca1390672082469c570d0c715878f04893ce675a84029e6f067c39b4f3588c2107a799c6850e953cc60fc8ea11c820912797c06703a20342796c7150aba1d3a795c77510061202794c1d302893c9e2d385ca9db3019c76c4f258d8a1cda791c0cf09113c861d580d09e3f0b8c0ea8ece9ba707546e94f1d81e201fa78dc69f0d3a3c662d6864a9e2f0f542074f158cf60342789c5d5083d3c4675a84069e1f091c00984169e1711c47854f0d859a176435386709ba70bc46e94e7d8b4e192a0efce7d03bd3c2e3a48efe9e1310fc04b4cef99de176c6784f0788c21222782c6c10e6d3b6e76d876a8b93172439b4f0380621012780c6f50e6d3a4e2bb81df1d2604e26f0c2cd0bb21a9c6f082469d6320ac7584eff85e21a7a77ec1fd0f660a2a77dc20504793be63b780729def11bc6e0404b809601fa77ac1d11de704140a24ef18b3a36da777c2f11ddb11bc0684e79859639e41444eeb836e04e2774c78b1cad3b9e1ed84049db71e2c42e4ed181da027a75dce4300e13ad61f083df0de50af602882bd013d3ace0388e431cad3aae38a855d0e953a9e414857c812b04bc29f81a68083035c02082a901293a7e3d685e7027939b63db8e7f1d890d960a78e5686bb0d7437583649cd7092c72cce6d082d3916080813c812b020c04a40998106026271bc0611c6d1e9e03087a69be7126c6f945e180d617826ecc04900fd37560448eb490fb0b34759441180c6104243cc1b11cb113b627684ee874b01841d24877889e391243ac2cf05f521b616c8eba90cb1bd46ea4863811a3762430c06b1da121760d88eaa90b306c474f484f85a639aa039c05d00e501d602e807480e301740384183810a060a122c06104890a260438288830b02140c2441380c6104a213c089084d103e031840e882f018c20b441580c61052124c06104910936030824c84970184125413d80be04f209cc05f027104ee02f813a826f017c09b40978106025a426c47908810a2e043828a88530224214484b82c63b6a422c86d10c11f3643687cc906321b441847f590f21fd23ddc8790f7500564328014905721d4753475590ea1d52414c82b1051205e4158816901b20ac40647fb90561fea41fc859108920e642c88388ff321643fc483390b220ca3adc87d0eb520f643e883e906f21f441b47db8fb6213a41dc7db1079207e3ed881e90071f6c401481d903a213240dc81d10751f7e425881a8f47212c3d147d190ee1f7a3d2c8770f491b7643186dc8eb7217436e43998fa20e6200ac75b00291d563aa801480df036c02e806e9d8b01847624e578202017c72b420b8e1e082a6fbc08f1bed37d60478df4885f0244217409f8116027a2e6c6f70b990cf637d833c9b6301a46d84431812210c221ac0910869094e0348252852f023c14b472b8dea1caa263c6f9098d107e035841e828b019c0a245cb8dee172a2e9c6f70ba5173e37b85ce8ba31bdc2e844cd8df21332264c6f90991131637c84c489971be4265433b8df60cea19fc6fb067d0ce637d83388e5b1bd4396472f8dea1cba74cc15f1d31376e37d8dda9d2f01346e64da580d23692723c067038a058c0a2406f9d2e01ba0aec1c500ce)) (q (ReplayFast.packedGroup 6 0x7e487f4cfd804a005c32a840499bb05b4261850e99330eb43a64c958192009423d4759836e392a3aac7151a81126643881d7105215fa23dc64f0861101e00980051ec50fd6385872c8203040444783f18a163a7a18fc59d0b79090618783d082033a7c0348067208a1ca408083a706b904ce033806519f9040674f8503208a325418f89291d3e009400b81010c3e101c394806700ca016c30c888711fa247c49889370c42090c120894308f611dc6448c99026a04cc1fa83f10eb10c7e08080df208a325430f8e9f0e52181427b8067004a005c2038887125223f448f89310c32188449b89430e12090c120859d08ee337402d803d07e201cc3b5882b0eaa076418f8499222215fa66ecd1d1fba053c83a4c959d3e41143948101192a33740348025002e442c6ac4cdd81be01ac0348067007a34646ad814f029611341ea8d391a02103c0cd87e519ba1de47844f678ed61f8c2074c9580d2019464a40979ece025a891c711223f0dd439650458e1e43227a8c119097d3a7e1c1872e9b0f0f547a84d3f8192031403580671a7e15c26a0c06b00ce127c2784101870604043974d3f894e13c269acc9f02a23222080cd3f223e04046c34cfd99fa34d4641806700ca05246444d3580ce33f40328c8e99fb33f40a7815519ed33f667e814b1a251dee74f824c820304041c180c9016e12246a04101819203142b885110a0613540338025002e44841c1872d224634240cd81910c3e101c8928d2119d634d46bb803701aa04040db8185123e1e6c822877aa24b019464e512380ce019464e814b1a4135160a78d449b0f0e0c6c39121816e0324244511f8a16223a88ecea70e81446e387872c9d4f3a9c44251198a72063c0d24d3f9a7e1ca438590c8a22f0eb41e751158a721cda823c32906cd34fe1059046993701ac03380651a3e326c0a78d3ea22701a4033832106c5411e385872d004a005c310861f080e032405b848f208d444642288249a83019c0328d21193a053c6a0510f80d601a4886c5a50bfd442e30f8406a08f35dc48f861f208d4426034806707660d72883c7710fd24416207800700e1440e32186450bf13d760d98f5ca203390c09d50ff859a38da208c411048d43f6194838ea1f707e487cc2db048d43de29f84c49df33be440050f59bae107a879c46f083d43c605e80bb0e921a82877c3dd085d43b638b874ca1d714540c24eaf83820b747574e45836e3912874c05f037e1e12873c4a907d61bca872c5291b9142ce169824ca14306f409e5085a14219c22f5c46b0c7e0fac21843598aba3aac796850121464214859859102ba0d6424f86f909d613146e185eb0de5079e0f387c8a1c720fc40a50e186e20f3286fc869105e16f286ec70b1c121ad439550db8cfe4366389874aa1af1c0439050d5893e434e38e86f2a1a3167c2de47c98a7a16521b6c36d1c391b6638b83b30e9d1b5630686d5106616fc36886d90e46387c19b46d58f9221bc19b86d50e45433e0e3901ea19b150c86686d70da618b471c873ca19b150c80790c0a1971bfc39044b58dae12d42e050c987061cb2863c735218b069c0d2804f013d3f9e2e685cb00b23f9a861c71d09d543062a18516a17f197c2d0862c9e3302440478f18a17b0f2c17a86aea17720c442a4e419c8201ca3e7c7130f9d42e608b84b89c331c3c70c50b78e1a1cb285ac5070e5d42ce24f855d0e2a13ba858cda90e7d42be1f986dd215b203425b50ab901a1b72854c64b0c9a193c34f50a78cba1d32852c08b011e0c3c843509d8116023484e50a38a7614047e450a1903a1e1284fc59f0b7d427629e81f3034d426e3818e24a133108c31650978846145a84ac4fb2127125425c50918122023429b908ca11f108c31940958116009c00c808d012a068a846c4a10a61422e39a81a6a113150428c50878cae0b0a1c2c3850e5d3d962298f6490e71c0c43947678ece0d1a439c3470e4a1d9e3b38872a10b15742c950838a861462840c091011a38d283fc1eb079941f64228880a0f70bd4358507980a6027a83bc6f3041a0e4a83ac8230afd41ce04382cb0f09123607c848ca0e3115c837c3d90bba105a836c5dd082941ae0448455105541a616c81c11ce5419e0a9813a8a9f15d42a7506581d60acc04f50638e0a1cfa830c0f520bf071c068505d81ea416e0e480d09a1b33b401f8d0ca0b318345dc50578c1618245d850558cca2f1243dc87b10cd414e24a8518a0a318342e1904f9b6a1c8a819c06720653e9e2538fa6a09b14f42808f6f893e3dba825c59f0b81412680f80d1011a0e4a823c919208b0fcc4985043887610e466150419efe18ba81fc6af207b1d8c437503b90d2201c25c50399e9e103a81bcccb02a632c281ac42f0c9940ce03584f2a06303dc0748cc8a05f11347b0cf61082940b614d8286a05718a473c502980aa04ba813c5f504a51dee3bd8096a04b162424450238d461232810c6290515407e04782e901a11e2607f81011965046e3c4811a9c93017c7244eb79d6e0a1a80ec29f03fa0a1a80dc0590065406605e80bb0e921a723dac2cb05ee1ed41434289859607ec14d8288a02f116c2eb8416a02b1aa417d4fef88ce3fba72ec1b11cba04ea809c62f20230e6c142838ca01f205c4428815107e1984316900d8da21cf2805c2bb01d6027a336c3a706520e322a4c5490cda) (ReplayFast.packedGroup 6 0xb1a7bfcf7f1f7d467e3a8874f0e2645ba8cdc70b0e9d46560eb839b079d4546175869ca29f432c6d38abea29313e45684f4183a63d02749c1b51d2539460dc8e50a20f11ac8a848378c0e20da86fc60921bd43ae06f9106a1ab039480a506980c241a22a7c44f0a9d40be06f902e9c570b647154dd981e63762866c6532291429e33090cca0f706ec875506d8df24352830c45b20d9416630490589e130364784502785c6418243bc0e310ed21d607088749e9714e47a54fbd8a6e46527d3c1cf229d1d56851875486b31c541ac4df78c0e401266bc2ef204d264629c8fa6928b19447de436d82460db2454c6411bed1fde32b864f104e22a405e809f0fee007c21a48a98cae193c41387f70865209e2b58827013d228e30b841e911b10cc21884a107ba132a413c01d003e0a5c06784308ff3177420847f78e6a1fce0c7852d0de20e4a2b5c0bb017a0a5c0188430870b0e142b588d88c6311c417580d08ad70e5c454865712890e1646c83851321133623c857c870b1fdc46c86530a821cd40428089072e13343f987f91b52203c413851b1172063c1c288b3094214c431e866d0722228c1cd83ad1c2223421c2c56b1256246c8538cd70c6211e42be84fb09f222341c288c899af1cd40f98599034e03b486344cd8ad624ac329891b0112020c22284cd07e622ca266c0890106246c2218475088a0fbc2b58f850c621cd404280870a021664266819b0322335c31e8cd4932315ac49f47f791b215ac48d89910c623e143fb87f310d6203c83d91a12346466c1d6874f072e467a8d1c7351f4d468639a80850112194c4b68f6d1f4e25f283dc56b12363e143fc87fb10b6209c3f9880f08f21cd4042808920f646548cd865313423ecc4be519b872e021404488d11f6622e283dc735075a41ec3a781d70dd21bac2c18de909ee064426351998dd60e3283dc3ad0ea20f3c32e907aa3230bd41e7499191b21cd44c8918f83e6164a4c8c56b0a02264485389330ca224fa495c92b117a194446050a789ee246c044808307e611143fb8831101212fc25b8335096926464b68653072e22ca4a8c397115124ae32c8653132518c64c48653072e22ea2b5c91b0e6a02140448083072e15ac45486591256210c423886b0ff6205c7c2844508860fbc23a863123320fcc8c8899112c625442628493094214744bb495189ee463c4c7860d219518c62b5839711521964318892b8112021c7c08fbf132d18c62a0891b072e15ac4548659010a02240418847107e1fec40b88831f0a1114221851b08ea18c433089508c6324ac2a0873512a234e4318918f1c0118c62a989808ad7246c1cb8089010e15ac32c83ad233646844388847233e429c31851a18a82021404487fb102e3e1428d88bb0aae22e28cfc6fd0e261c2c49c88c9233b182c391519b8112021c3a8874f0cba1bf4389870b0c6224e446488430c16463643587228ad71894351891b0112021c32d918d0c66211c3fd88171f0a15ac7cbc3ad1f2d46664c2919783e61f228cac18f22ad464639a81f30b2915ae04280890a82146c2b59195075a46428cac977075a063c8c9c74d11131bac6f4456b810211c43a49191111225dc2b5818f060e0e441e781ef051a03428c8c3071d1146360428089010e1b5c2d0859f12721c4c1d6874d0e9e197431888470ff6205c7c2851d231a26128c7c92b0a1a24cc1f98920a31b155c4bc48c5872e23128c5c32906bd46261c1820aa30f430c0ae4c998e263262876c3b321d91e063c08001001a40e28c2c7150e99460e00d802f08094606415800d081d101e2038248a2ff169c32885cca2fb053c300517b8d6640f4393517981ba10428bbc6f106c545d6191838ea2e70f542095171853639928b7c46b05d6190c34d4411880e10428b6c47103aa1d242b850b383fa42ca8b5c5671fe945a61f9904aa2cf45945de865f178545963328661176d458e4f3860b13c145861c982b11bd5457e303860d1775415e5d99057175945763c7813aa2b707e416c8244a2b32a0c1f98a68a2af1284296409981b2114404c51558de63ad42d8c5b1006536ae37f8dab0e79454e2f190f2a2a3190c2184df5840e37d21fcc0450b760fe28a7c4690a5215c28a6c10b1d01452e29e91249e8f04141a68f468d3307fc12946978d2e033c34c514985220b0241bc59d200a199441b4e4f9c9e06126e5c2cf01ca1aac6e550df8e02167486f8722912b2254035806709f2226c2798541020143e62ee90f8a28f125425b51458ed21cf289ec27522793d761c583ce8f571eac7ae5143850e1ee4839475580ce01ac27980c9018a3f8c3aa8570a27f163c89f5075a0ea12228a0c1bf0271442e29f910aa27f1624819513d84d217320efc1b101b6077a89dc6ed099544e603580690e3217fa89bd03d0d5944d61a1885883bf053c0ef8070a267163c890513190de1c9a40fc81f0a9544be0fc8244a25b1bac27a4e4981ba0b344158e490ed6000c038512b83fa38da3b0c2d30ec144a643d8e90a24f1e943df4585816e03242458cfd0b09449632b8736a223008400b86fb0df204ba823c71d208d3c16782848aa217127c26550ff9db63a8283ad0a308053d8e3ad88669cbb1bb437384f08c030b6475e45fd8c021b9c2fe4e4b996a06c46584d5b8f1604da6acd0df0e4d34e637f873c9a3b0d0c16c8e5c9a03))) (q (q (ReplayFast.packedGroup 6 0x16402a84caa3c3150c40988811f66472e8f08e209bfb195491542a5854a37f48e5923c9bfb37f44c8843308d6117c3109250a46f19ac91a8e3920c548be1cb8a749bfb264466c8dfd054a26446f28421086610d422f846b07d648bc91b8f89072e29ca91bc42108be11ac917845f08d610848ed8f89072e29ac53a918d14d948be5718af1232e2b942a190ad23b62ba27c4c6571f11463637f8609231a48d28fec62d1c7234e2827d04f21a1476e38c8d56a15b48d471c92789bfb26441d68dfd0ea120d68568834a39726443fb84329bfb11ac2194cd98caa48da285c3e90a152bde1d68751233211ac343925d086d0a96152899108662a1638a8f328fef195c93d42a5932249f491c8657054a18d65668615872e2942152c991247210d41f5843308d6379415286150cae033c01882970caa117c21087f715ee33642cf8711072e292424a863514762a1418e87071bf933665ca8635072e2a3a57bd24115ed1fde32b86dd95a612de1cb8a56854b264491c865708420a94942928725022b32152c421132248e432b87f70caa10cc22f846b086a0f7400f8031047a033c14b8735096e0a9466c866d0dba1bfc8e5849520220e5c2cf8a5d146e0fcc18e875b0966201425e51cba4e60e5c27c86ff14b628d41f9831d0e4a12cc43488072395473e3758d578c2e17e266cd26f24ed0a968ed82a516122b7c5158afd239e150c1f982a11aad0a962cf91fd245e404456c83f30ff63dc415082a519b148be91792418c0a49428feca27202228928edd269162512de21084b70866033c21a8031052e19b4930926524ce13e41cb8a430e0647f225bcb2715c22c545858a2d15fe0fcc27c8495096e1fec4058f7110660a848b4450ba3b6142c27550c187e62df2701c6ff2182150c27c8e03102e2044302888510461cf4920857ca5034a04944c397150d4a1e53d839715f14a165909283872e2a92940d1f324ff0e5c551525f84ba17fa31ac4950b4219ac38292350c6a210c43f884524be1cfa57bcad315922bdc41690d107e62b0257bc80f107a2bda93ec43308be465a93dc30b2399495e1cb8a4a8c6b168424a88111082217c7b692570c6949e633587050e7948e64c892388dbb49e424a86dd072e496236ec59f102a205c41f8f71072e0a143368a41063a1c1c36e5279872e29fa93bc397152949d618e8fab90be3eaa939c39714ed49c61f98fdca4df49b48f98397150549b61cb8a78a46309449185011892a167c37f90c10a86204c40a8817108a20fc442831b1ee24044710526b8b3e432c434882f108216fc1508f70a45f2bcc56b84f907e648ba934caf523e62c02933c397155549961cb8a8ca4c70e5c54b5261872e2a0292fc39b06360e3292ec031052d495e1429256a46f48ac91b8436a4b706041c8525994fe4304545525783020c6c1c95239a47210ca57bd23515ee4304581525588ea1b32929c2851ee148b61d691989c7f206c3f544b5a45a20d2259c3f30b3e0cd425a9169096638fa928c3150d991c46194866d074e1c441ba8df506bd1fee1f987faa49f1c441ba835ea49b195c50f4e878b3a1c047434709863a1c243ad524b862a0f2a924c3a92091491e6fa918aa48b37d41b8918aa4872c9c3358b18a23f1c44310911ea48311d432e86c6a47f1974316470d8e021c3291eca6f072e2baa91dc4750cba1b2a3f9c5390fe548e618a91cca46f117c235861d0d8d48d62d0866b0c5948ce1cb8a6e8ff7210c42388310ff645a41568444a4631c6c8c550d78c12435a917c5bd1b6a432a916c80d097d48ae1f583dd245318742e552278b4a18442e652258a6a1cda8e6c45f239912d63928869105e201c25a84b6a447117c218470d8c121c8a30ac6150e19488618586cea43f0f8c2338430a37714e40c791baa43b08b416051a987ba46a290dc6eb072546668cc874e9bfb37f48605187a30e13ca90cc7150de5485e38c8602a3b3024425284c5098e0f7408f80329c53476471452158c1a2b3a909c9d11b722afa908cba1241f13fc4ef520d8c1a2f02905c0cd02894826017801f025d481e18e8336a40b1bfc90051fb804a47ea901c4a9006547f624a91fca403046471251ff8e061c8a8e7cb13164e473c58451fd8e4a21a4403881109723db408b8181035147ee06484368ea70eec3a951f988ea1ab28fbc70f09d51d4e38b8752a3eb203441a51f38dfe13e47bc90c0a3e3182c8ef91afa35e22028f7c4f9174947b627c8ba6a3d719943058e288db71b6c25c519f875a467a8f4c60d0d5d479e1d390fca3cb11ac34e518da31a210a8e7d1cf2181478e4348726a3c30e6c0c0838ea3430c1c8d051df8e0a199439e470d8e1a17e28eec6610cd62ee2620c6610cd631028edc3e9005e1bd438784f521ce0ca40a251d98cc219ac58b50c1892a4302701c49521821bfc70151d780660cc48eac4ab0de5381624a8f6d1c0a12da8e9c0e51d6147468e78fb29c07380c39151cf8b3e3f2e7e58814a39b11ac36551cb89f212fa8e4c60d1b6d471e18682c6a38b21ec39246358b4219ac31a51c38cc218346d551c1860e0b1a8dfd165177d46f630985cca37714b48dcc6e30e6d46de3308e28a36b3efc33091b3907e220c39f51b1847217428d7c86b1d2146b63329062a357070c06851a9845a17428d3cfeb0b7d469627c8bb2a34721a439051a1845a) (ReplayFast.packedGroup 6 0x380e24a8ac11c062b3455684230e063de49144e0395a62b3421190a7159e195470152298a2e48a428e52c9a5aa295685b8a54a5530e0483f4a55a5ae4b2492b839714aa0e5c52484f9072e12545228a2f0e063ddc4098a5108464aa46d952d78b924b1c92b839714aa0e5c524839725ae295c1cb91f30846294296bc49509f20e5c5188a6514be0c7438191f30a863ddc392888110d21cf4313885e8ecb1d948a34def9bde1c9296ac5c915854ac608c89e681d32f7c9588c211b66312204fc1a5035203a404f52d38cda37d4968c3a70e3a462a967c4951b654b3623c86610d594b2e00e803108054b262e492c7872e291a962c04d04fd4b0e21191f2a107125484152c18ace264295ed2bd13cd41068208722a57f0e5c52a52bd89f62ea295dcbff09fe27da95cc31d0e060d126e2c15d1b894ad637785ab14f14ac6610849517f9452656391491585467e05f919ea21f4a841c64dab811a00a453c4b698dfe1c0c3808b688ea716ac11085d08b9336ac29f86f70ea60c8c09685c906791d4e6d592b107fe0ff429f910f0ea54ac629f84a11f7a063c298846925314abe27f89c08ea71d4c957525f88f22b026d5c53f1b56473c24f8715098a132c948811f02561c54931856d09a6497a954c5172453060495451fb8b42197c3174dab8ea614fc95884a11f7a063c26284cb0a8214c427b812d08d247ec26984d5252229e437792291b56181456792b515a24ade3058acaa56b17fc2fc824f0d3936ae5678ad115a636ac56652b38cc21c1c6f852b18ea614fc24f84cb025a4abe8ed8acd158e2b3c5698ac1251e2b12956c3cd04d20f3a753c1c7034936ae3308daa8ea71d4c1ff83fd1d4e14fc887c49f0e2a4a4488792a5011a0eb4955510f8e2a473c37b80c9075a461439b85c5221d4aae1c78391011e4a82954c541253d4a9e046808f0721443e063910f0d354a9695080332547062c53c4d6d8af235b2950c32f066200ca94ec08d011606a23a9c53f1d4e473c3a9849f0e2a15b426284cb2522134c08f812b24bf1c541d6918524be06441c8808f2529497e1e783cd05ca4a7434d827524bd4a6e1c8838f011e4a6a3a9cea70ea64a7a905cde50866482c27a529f9112498a3a9c53f093e132c0958125023e3a9c3a986f7011a061c0a2871509ea4a4403580331e7a0e243a75289875a0f323a9c53f06520eec1c68753052e16ac940475387760ca41c6928905d61d4c24f84d709894a762d485a51bae1a6a94dc6eb252b0eb46fd839125270bac3a6528986520eec38b8af706cd49fe1c688a90de5498e1d6874e9d4f12dc93184a10a7e063c2988fbd08d24a6426284d5252229e43779229065213dc8fd854125124a5493f839725262a9c52084790cc21c1c753529594f21bbc91486ff252a0e5c5228a5324d7198423c926aa52b1c9443883971052297c93e857ca453195491452898a7e498c7de84a1031e14c4234929923f64a54944529987ba10c2944c541098a13dc94686ff25121c9443383971b522a2494bc6611a714a569318fbd094214fc0c7853108d237f42185293872e298a948c6f7065e16ac379528f8846429a946c3971515498e93184b6a51711e45cd4ea79d4e1cf293ec479177d44de89b90caa0271684335901320c549ee27f8e0b13c5496e369839b0c5e1464142925aa4c7495c8ed926324df0e5c524526b9d4e34e2931c3970c2a49348538423148949361cb8a52a48f07bc1e752458e3609442d286130bf549063328df0a46f16ac2d290f4a45b40fc74851fb893e140c26251f78cca182c35651db8a7e473e32a8fd8a33f032c0ea8dfaa31b0a1493d45a38cc21c1c7488daf10d221bc433839d073e21043b18da91f7e18b435786ad0a92168c0729142a16f0e9c336871d2489186630c90b69aaf1c4c8aa4cd98cda0e9c9234b6f87ba10d258cc39714f52c365df860d175d2a168cf922c8fef1bfc3818b6e8207040c566926f08661fdc0818614854b19743644103961a0a94081843507d237945424b0d854a1284081921f150b140c8fb4103a4de49f49378433020611ac1d68750820749bc21a83eb086611ac0818de508422a1457e8b09164e150c85691db16312a16937843308d6117c7c4926f02060a9421a83e907ba14fc2658433019e0fac2358de501221084542839b23b60e5c555923715392a166fd81911d49040e9378433150a49bc21a83dd07d60fa400f8031086611ac22f80cf020647ec6f282a50df2108466c8f89232e0a5c336853f23b21cdc26584f7024a2c34569924d248249aa586cb0115ea2c5455a89cb0a8636e4856886b25162c3257bcdf507192a3e8e78a7987260e3c1748296820749bc152843308be11ac7c4919715ee10d40188433019e117c2358f89052e19b41ee83eb07d20f4c00f8cd923f6379437c84210a7e4764265873709ee045c1c28f8914f2167c7c48397151e1bfc8c6872510d2219c43587c710821f2c7b8862d0cde355c18e885f066e084c10c82870f6e39fc3b0834900be040c00a4d57947628d49458a36951f3e2452b4a79a4c61bfc392839710d221ac53c8a831082478491a86eb1aae2a3a945d1cf23c14a06194906ca4f70e6c1c852778dde0e32248c4910e4949be7de82a4a4d336d439052658b5608842e652618e321bca92ec3ef022e132a928cda91c2148e638d9154a457)) (q (ReplayFast.packedGroup 6 0x20cc8984f799ef2414a6dac4f906460cf408b903b0e4d22c6960871521c6313494d83ad24c602340c081870e9a15b485b9159146629bc45988b1115e288c53387030b3e1a1c538860d0e46413c6db8869008a084c91f8db5084637ca8acc65d072e45643068aeb053b0a74429882f1082427c1509304a2b323843438aec989b0c8c1d68c4c962b2c5439351438596450a871c71114e6438c577c39715dd438e9608bf3181e1c5486ec3230df64a6c1d6926303021d347c585410cba49fc1428493260a438c28c50b1872e2c2276ec39715c938b638192749b6b2044420885f0a320c6c2a0838d0ea20a1432e862e989b3e2c97b82011bc531063908b159b6a427a580c65b0e6d1a1e3438df9151b491c0684a5f87e62dfa3b4c3f316ed1c463888a5f0ad62a0c3b48a5d872e2c02428d0b110a11c4652f8711150e1da43fdc39716091c4652f856b0b3e2c543b4871107e21fec8c48b07144e2a3453b8a5d22b229a44da8a37092a0464383831d215612f2583c397158d1fee3b4870f162a167c52f856b25360eb493181811c1243742a0865d0ff629dc52e8a6908463bb23fdcc41072e2b9424a87fa95ef0e5c5834ad986522bdc8c547fb944e2b64572842307e6145c3fd88131ee220c4150904a97c3308c5f0925317fd31069398af2963300b49514b158dea063c29c870f2582264425390770aca15a476e832306520cc41f88b14946331045188c4c953306040d24a5f8ad61da49848e2d0ad61c3c58c926d25c24c741cb870f0e221bd432d87370a7e1864864860514924c5c54c8a5ea62f150c1cb859f148e12545298a2f0e0e0c7498b52e18e1e4c743b48e2d24da4c6c3888acd159e4b8450f531d8c424322970caad0e1e198497388830ec64b8414e531b8a862b12936cb19096e49b293cc5031f9149b63b48ad29c5b1da41f8870f0e221bd40c785391322129c2b285690a6241dc1988b15828a1c3c90f843109e2007c28192788ed31c3c191837d0ed20ce419d872d032238b257ad26d15e92a5e54b839716294c662118f70a007400c3a05317a0fa4b9a30cc3830c314c5673b909ea6270e5c57f53118b3a217a71cd3051c721d0a987c39715514036806862ea4b713ec92951a78a86167c330874324b61cf214ec59f0d5e0a7415391a726094c361f785c0a617062c0468323025a455426551b3a3664c162cf862ea0ef41dc53c4a93872e2a4a970c605219148ce704847123353bb67b690e30c5938160358eec96331c2c2b5929b075a498c0c0818f0a820fc498290dd1c0a2b3491992e116323e448608bae9c0b3814984cac9260f0e5c5264e059c0a4c0e9638ac2a1bb1bd429f85030e6e437432d4f919f22414a702d307261249bc1f984231c0a0e5c9815309872e2912983cac1158a27041f9842309f63812982c3ad06460df47c592f704020ce2846c53f031e4232220c42308814c0e27d89b0a5c313ec4f1525388460fcc8a38e051016060441f925307254ad675a8404a51b203c41651f587e6451c8fa85c2a2d713bc278846d0ae1295600e802d24f11da6191837d25c117260d281a7009e04ba2b5c56b14aa17244c88769031e4ad429c86f70e1e0fc425385650de614c4198928c8ad729540c7853922d60c8c0c78deb22ea0e4c6ed86f70ad536b66d687248ad714e40c783ab07861cdc86380bd0ad64c0676e8f4aa5ff033424452f7875a3e2c97b8296a5fb12a411352fb9c4a281a97cc813102a21ac41f87230da218ba97bc2eb23094bd625c849324314bce4388db8a5e313742ff52ef88d210ca52ad2db14aa4bb61918e26a5d712a437952e98cc248b2971d2e321053dde2a186ff09f23ddc409888121063884971c181073645d2970cdeb06714b6e30f9044847704a411d833ca51b10c400f9279825e027a920c47914a53e464098809228d31161c18fac954b13ec1f889e490b720a442d4a99a4fa2a9453d8aa1147a2a642a1870724812c8e23c8b8c95b7027c559c05303512a9e30f90c882e705cc7c84a318cbe31123b4ca55031e4a6c52a818f0b924b84518876916462c2456f8479163e2c9c4c8854123ce2af49738885105245242be476994aa063c29c916b154e172452a818f25c228c44c8854123ce2b0c27c8ab315b61da45708abf08f21c0c6f747698dfe1da494b4adba3ce2b6c3fb92e29567063c95a8539164a1bfc3b48ab2a4d7402c1e84ab3963a388493c8d39073649ac58b4aa78b9228c48a48a55031e4a6c553888110d628c48f38da715652a9e52a92e114622c1c582899125b62c2a518ca5525c2063c29c91e7253626442a08a31251a0e5c5518a6315562a9c520847925ce21fc44287f5105216040eb81a7094e024c298842108854b9e33087070e7949ae1c8838f0cba37d437886eb0c06487c2984a318b9229540c7929b132215048f392e124ae0e5c52384f925ca294c51887030e4a219c4388da910524a5c2be847914c928c6518926b14854b963fb8aa114be4b8e23c8deea5370eb494d52e18a72473a96fc46908614b762a08990a5b7150494b52d987363a9246fc86f1072177a444c4f911be2abc444870303021c94434881125af4b54829529582324252444c88925294b262d285cea47f0eb440888412452461436b923e9c0719542e94a5594aa2b4452a85c9216e2b1c8a492c91c062b1296ac5411f2d) (ReplayFast.packedGroup 6 0x28a658f859f22b218ca50bd267164d27ee388880d17b2232a4f9c3ad0e2a49fc8c248cb95fa29fa406c9ef01d2180c40686ff09f23ddc4588a7b1ff6232c4fd8b551b7221a44038de306f2083c6f5833b0322045c7d684b918621b5c8e449ef825a2bda1b3cdf506cd2756117821f0df625ac25284cb0e2a3ad24b5c21f045e00ca465c4f911623ddc37f88cb0c1a378c1bc8deb067606447d68b9a91631bfc0c7838f1bd60e6c19e81170e4a21a443388071b5212e44588e20901b180c0748bd91ff629ec4068bf112d625b44f98b4b0a8613fc6dc886910ce21c443588111b5220a48f08e211a7215fc2be839b073a0e7c22880e322ea1dfc3c381810fde1f6c28c849b12df109c23c843921be19c2406cbd901d2180c40689d509fe25ba4eaca7b1ff627bc4ea85431bc60de41078deb0676427c0c8882d1f5a36a497389f492df1bfc465480d8df636ac304860d1bc60de46f5821f045e0cec0c88fad12de30245a792a48c0703a44448603101a2f6485b928509f2167c50b8a19950212545074a17872e2b4a507ca2d1c5a290a406c8890c0603a45ec8a7b1ff6203461a87f7142e27fe5b18e24901b29ec27c859f101a2c545ac8703102a36da406ca7b1ff613e430689ff092a378c1bc8deb0676045c0c884b91f5a20345b892f3143127fe7fd89ff16b236e46f1886917b6083c41791688c0703a44448603245e2bc2301cc111ff629ec4fb8b5109fe1c0c30188cb988220561078de28c07183460a8de306f237ac19d81911f5903a6388856b01d22a5430183231141180e2b5871101d2301454a8c3d111231643018c2b1142150c6298ffb14f6283c5b284fb16b6201441090950afe045c0eb833d1bd606048418ab5102e0e6c4428f8b25ce080462b8297060a0f3a301c0e90e2215ac54a8a29114103a63888603151603a4858460381d21c4451d888915f22aac5158aa30b3e205437886eb0dde0ca4520860314fe1254422881324b2231e2118a628c071c4455188cb1556063c29c8fa90a6215048cf8565084242b454e88c71bf60e441758df5243e180a463c8cb118e0e6c1d48e1101a221fc0f787f514c6069c1f98093088920563888aa315562f6453f84950a862f7c0c090831026205440b8809107e221494a9013137a2a744228a41074e0dcc38d8ad8908b0c74383884497bf479c1c78a4107360c74383907d1c212f660c78a79031e00c429c8991094e2f4e2b284310a612db61c08fac95f303a41cb871115a120c60c7839314f214e452a81eb034e209c71a40e9864628ec3888831189228a47c1820f1bd606045ef80e9251a45a2418ca7b147628a41918ffb11121c4457c883118662db450a8b5b100a2f4a5adc5431b52203c9718e1090631c444448a3b14522be41918ffb16b63e0c1078deb0302420c4098831101245a44f58bd3a12a2d8e08b8af696b71c4451d8a2906462bdc1918ffb13fa13ec7c1820f022e2c4c5ec4b4f895216bc9304b1387e612d48b44af998ca30ec1918ffb1436496c5f54af786f20cea577c1db1d612b9e1b58dda956b150c8418e8f1c212a1e2a19251100928ee3888a7315de1c445fe8889182e28a45f98a3b169e29ee1d383690e3a2b6251dcc0f14f6060451d839b1f160a145e9842323a128ee0c085431c2221fc4088a3b1f6529ee2a18323181e45d41c9839b050a384443f88411ee228ee2118bd294530c8c513c18f1bd6378a458c54109263ea2444c56b0ff622244588a8317ea29742b5832325360eb47fd818f1f16280460c92f70402376c19e8369022e426c5ad48b191121fec2b5929b0302063c4588a27216e28ec51c870325aa28a2343c6850d0d28ee38a92630a8228a43818a37872e2ad2514c4f91ef22bd2513c4f9075a1bec1918f8b25ee37d4100820d1bb60cf41b4811725ea203443887250e4e1bf438087030c0a498c3a6927f25e22d8a458c56b0ff629ac45888e3872e2b9a458c56b0ff64a6c0c78bed03020eb444486fb06463e2c97b8ffb040208344f88ddb06d22d1c6dc886910221c5490c926309264222444c7fb0e2215ac54a8c05111222861cb8b12911315ac3888c3d06464a6c1d68ffb0302063c7c58a0f18564bdc100833d022e4254402880f25ad1fee38a92c111122284458929b075a498c8c2808d0302061c2a0856d189a42dc3fd8a87144e29dc51b859f092a1c0c51447fb91c61fea514c31d1bfd238e32e829d15ee1a1c1cb88e491434b0444487150e2231245458c2121ba42c2444d2c10e2a22c46268eed09f222241d6929b24c642dc8c2808d0302061c2a0856d1142084c829881310d6435c39287270e06183451d42138cba29ec45b8a350d0e1c0c53e87250c1a21a44378c4110821d8c10993050d5a1abc07287b4914313e451288a1143a414c3438703102628a44358f9491130eb44588eed189a4b0438a9263216e46142a0856d072e4a6c0c38181011a13e44718f9107e62222471c65d11c62be43438afb053b183414e4eed9162313438883ad1dda28ac46592c114fe1c5494d9263230a06042a0856d20a6204c4049295137a0e0483f4eed91620eb48988711189a4a6c8c281811dd941fe1e583cd20fe0b9444d905c9ddb19741cb8b1f0b3e3bb48acc42315bd44c638892c1189a2bf61cb8afc947728fc3e78a3a9b6b06048294b15892a36d41078b14a1c7)))) (q (q (q (ReplayFast.packedGroup 6 0x14e42988421132215049608397131a295a361c6f1132215940c785390a62170470584210a824204960859f064625ac56991fd215a261c8e1865d0d86233e6dc89c08d870ca419188d5156e1b0c55d41218a7210944c885650ad2150484092c1107a048446784f9258d26ee6fc83d0919f063c29c86f10a62108419483230662233c0f58397137626fe52191c3119926ee0c785390de214c4210831b0e061c944c38a7509662992467c5c903ae07bc1cb857f104620844208da91ee20a141c8839b0752388446780d0931b1bfc4c387248243109441e8323024213e45614121884a0cc41918329107a063c29c92c113221504378853108421b944c681eb034a04840d3838124d61cda4c3c86910ce21046d489871ee126362e4900710462094410884110d636a47b89213130f4634710496b9c164aba4b0ca1914e923960f58b6c918f2ac455784232021225624a8faa911b183459246c38a7e1b9439b8331065e1bbc375812b0066106c54785f90712064436183ce907b109419187110f0f4afc56845c18a7e2232212c42524ae1702301c7190de616c62d785b08b83109456389ef0b82180c37f84250f0e2c145fc8ffb140a289c4ff8c1c8f0f1e1c41e488b831e0e3a41ec425158d1e1e2e08603084a2c646d587871ff622541bc83390676083c6f5819111163eb484f882d1b5220f480988c709fa23a4503489594d213f44da488b89ee1bec30488c709fa22544458a02918f1bec4b08bf711172d3c4b547878b82180c37f84251ff61e1c1bc83390676083c6f58117188206443068fad25f62fea3c3c5c10c061e1c37f842506f2378c19d820f1bd631040c8860d1f5a307a3c3c6ff031e14e41c7839307360a144fd46038c0613dc2e08425163236ac3c386f90a7e1fec4728b0b0e2a127c7e484c502560fbc8aa90df16051fee29f84f71edd1e1e30185c1084a22245ff8b0b09fa3fec5044603884a2c646d58787160a261c62587fb0a7e180a3c3c4250f0e1be424f89ef13e62c2a3c3c7870a2210944448be08f0f10943c38aa30ff51e1e5ec8c228c0704b44ea833c8b8310943888b09084a1c443018c4f01d204b419e8deb189204b419e820f0a7e1be42cf898d093e132c1f780590b8220b46d4883d2026310c38c930a8c07109438880e9025a0cf429f898d163236ac4ea4425918e10943c384ff09f2180c1cb89bb1c1629ba301c8c70f0e13e427f84f7084a28ec3018543072e222c70581eb153a26e630691af252d222e58c8dab111626cc37c853f093e3f24262812b07de437c4dc871922a9180e463878709fe13dc2128b191b56180c37c853f072e3f2424f8e0b025613144df888b1aae0fbc86f89b88f0f109451d88c70f0e2aac1cb85430dfe1ce439290b7156a4b92555c787084a180c37c849f13e64a0a3c3c4251476231c3c385432386283e1cb8a0e953b2db45384a0f8dfe1c942a1886b156a47844e8c42314c127364d98a71101a28ca466cb6d147d203655a8db88f0f109451d88c7101a180c37c849f1c1627cc1cb89bf216e1be424f89f311a223342cf8a43141e36e424d849d10d2219c41788410f9608642118a648433167c3168f71050a0b5c1c6839b257207f414387b71cfe00543b082190c124012212c8c7101a109427f84f90f0e27347058aea8f0f1e1c463880d084a13fc27c8a9d138207ac70588e912df2db457648e98cc20a723c3c8c7084a13fc40686030df2127c70589f313a1109651d88c7101a109456f85430f0e27340f58e0b15562bac86588e7892a2bba3c3c5430dfe239c4748ab910ce21c44358aef1b5220a48f0849b1c421cf42bf857d08960b740ed81d90f0e1fc43ed896e957336e485b8ab895df21a443388111b52472c28c4adf901a10943018aa316412aae3068b6d16392a8e37c849f13e510962128e0b1476231c4068aa3216e150c8e186ff157a150c8e186ff1556273c6dc886b23c22b662118adc957b2aec555cab50e492a8e21286f9101a127c4f98ad2884b28ec463880d1112180c2a191c3216e2aac21281eb1545109655581eb16da150c8e18aed11de23ac8089253084a2af4434886710e220446d48829210638842bf857d035e0e740718eb0957b48548a74aab955a150c5558da7156b219c4388da9105238842bf839b03ae3a92555c54323862bb447788eb139e40449298db9084a21a44338871102236a441490831c4215fc2be81af073a2bba551cb6d15752a765118e0b135929fe53d839b071e06047bc4a7b8dfe4712531d0e30b7d28ee4068a3b17b249ba520c2cf097f039471944b38e4a21a440383f3096612fa51dcbd915890ab651282ad219621a47ee83f315ad0ab637f86050c1a2bec18a8ad707e61c944348867105e1fd46d491690e7e0ab432e9255088d28ae1b88cd894530dc49254a1796da2bea4fdc72510d2219c4208da91ee2388421085410a5d231e406871101d227ec85b86f9093e27cc50b8543145228ac0c083970a862a8c520859f0e0e28ec142838d07361d0443f8811118e3eca51dca6308463f2c7d94a2b871e0e4c83b839b050a1bf438c874110fe0e5c4208aa3153a19ac9824a298df2127c4f98a170a862c7c55e8707145606045148285071a0e6c3a0887f102228ea514cb1f1452211c40b8a3b95be108c7d94a2b963e0e3c1c9907707360a1438c92431c71) (ReplayFast.packedGroup 6 0xd9a2b5c0e903e614f453c8393034e295400e90651da20f4425cc1730b3112ce0c3919e884b120c7b9420d877e061c1c741838ac21d42090c3bd25260e32074c1210ad603a4541820d03050a7629f84c68307060c090856b01d22a0c14e87fb14b90a760c181210ad603a45418711187a2fd427e8a011ff629720c1c1210ad603a4541820d024215ac0748a8314ba27bc090856b01d22a0c0c1820d864629720c1c12101d215ac5418a5d024203a42b58bf5030630643888c3d111230fc37f8ffb13fe28020c1c56b02421c440748c3d111230fc5fa8a83053a2972074c1210e2215ac0748c53030613e427f8c011c16282a0c1c56b024203a45488183041a0cbe19189ee841b15ac388812101d2314c4448c5518022a44106856b0e2204840748c53111231546008a9103060a7619188b0841b309c7bb8183872e2c3a074c0e9024215ac0c18e0b241e0cbc2b5820d064603a40908af5084a2a5c2a1829c884b0484074820d06460ca42b581830a7e1b9437786eb075a4a6c8c292630e6e02340c385410ada12cc0eb857f084a3e7c412432f830614fc2b5820d06460cbc37586f101d204840c78991258214c42a085650b8204ac4c6829d952e1bfc3928867156a36a494b8a931621060e2b5820d06460c6c074812111122a5c0c185a315ea15242a184950539060e2b5820d064603a409085a30ad604840748889041a0c8c54b89910a821bfc39286f10a72063c298886710e236a441481830e810a7637f872523e621a4433884110be36a431586272019083614e856b041a03a40908e0b0cde15ac09080e9041a2f6414e8af50df2127c4f98a970a861bfc3928867156a36a494b8a0f1621109651b8a38853b27bc106d0b717b2222407481210ad6083454b85a315ea150c37f8a7f0a9108365ec888901d204842b584250d860a745f684f904190a767fd8f7713e236e443591e108462f2a106c56b024203a44448bd9084a1b0c7fd8bed053a21a44338807108236a48098c250e321dfc0c384b90a8215c4238846d1c22033c1cd8f8b1bea0a5c106921689732c647fd856b17b204845f680e9053a21a44038889084a1b0c42088671b52404c61287190efe061c0a287110972124c28784ee89733fec2b58bd902422fb4074829d10d2201c5b184b88eff1bec6f59077067a124c85c46c381d21c0c2b5812111122f647fd8c07185a27fc5084687872e28e2337c4ff136e0e5c4e545a389f215264718a6a884b2d1c5a98f7716cd0a765a98db913f103a62b581210e222a54450832313de03a2108c3ad25361d340c38686824308440909256842f167c716860d2386144c2d14211824210941918ac68243048430a8121084a0c8c56641838afe0e6c0eb8391104e069a090c42506521bbc37586e5107a0484108829d1c16060c27f8213872e26c20c1c213072e295c37f8183146a150c8e18725156a28fa0c1c59f0dfe38b4392821710d2219c4388811108236a44148f811492150c24e85491a7238842bf857d156a19bc0d980e311861dfc3cb818313a2146a109c53f075a4a6c93187370e9a02340c081870a8215b41cb82130966075c2bf8823104a20444358fa50a3112ce1e783cd05ca1ae434d831304ea44e4068429d8422048441e84250652222414e84ff09f20e5c53a89b314ce28cc0f58543153a18348d792e6853b22241088121107a167c212832906460c6c1cb89610dfe0a7451a84bf0a8607ac4df429d8b3e1bfc71684b3042e07ac54e8495053912fe51a8a33240226ba259c59f0dfe38b410b829d0a8612544e6429d94ce12cc52d42178dfe1c9443488411f02219c6d4886f0ec6204430686612386469c8db922d0d5a15142a388b5073a12fa108c83d084a0c8c361896b084a0c8c194883d02421b0c14e831b042228945168a1d0a86470c10b4211853a1b0c090883d084a0ca4191831b111a084456986ff157a085e37f8e0b0b3e085c406886910ce21c455a881110be36a441489cf11de23ac24e8e210a9215fc1ce81b303b602cc3cd818315b2146a406ce0b119d085e4e3880d15f508462cf860d11d2453c47c8aff11ea2afc43488710e06217c4148c41209e15f4108821708f237ca446d31b15a50a76361853f107a109419186eb0dca1bc41d6929b24c61cdc8c281870a8215b44b58a1f0cba023414e888d079e0b9435c88ed06260342446c53f0b3e075c0c8857f0996208c1f7882f1082412c150862e8d8720f4212832311121b0c27f84f914462bc44e288e903d625ba361c889024220f4212832906460c6c361888d144a28b4511901108462882446c1eb0b3e223437f88e9142e25bc24a885f1fc122362cf8aff157e2bc424a870310be21a45b6888d229d1b0e4448121107a167c212832906460c6c36188c7144a28744d685431b72470c4c348c7884a0ca4090888906621bac3788711118e061c46a49878dfe21a455a885f15da125457d48c7907a0484212832306360ca42cf88890d8623a44ea89fb118e150c4c384231386203456e49878a8640444c38db91389280e977920a93f723a45718afb055b4b6415646c3957e1c0c36149d582421094444832906621bac378871103ca23560a2850f22d51b0e57f8af1242612547b14121907a109419786eb0de2063c29c89910a62159409085c102561b0c46a898d89ee35048ec48d5831e)) (q (ReplayFast.packedGroup 6 0x3c7c3644a9781ee3a12342c2291bb5170e10785c283e31a140f84a9587960ede172905c876b0edc1da80d086b314ec1ac4a93a3de2e2a548cd0b193e052c691487b90f6432a547c5431c212a0e04d91c693f702ec05e869c92df032c066869c84771bdc32a861d13f6371c118896f0b9a0dfc1b586ed0dde1b9c2d484b904760cf466e811d246e0cc253fc6f7097113be04680910a61050e0a184f1137e13ba53bc32b12fd28ce375916a93f7195430e86f7146608b418592270b9a169c4fd4a6f8b520ff42e54a6b83e63eb23b2c5390ec924b62e985cd0b52100a448c92d09fe2242533c6ef0dce0d8252ec5091cb927ee25c89fa94ab1e5c3b64a258a72289251dc5f30de528e60f98f52946f125425e47658eca14c47a681cf01a128d638d85fe9467195437b8f3f0caa187437b84b901d2169c2e682330b963f9c3258a3312c241943674a338dee195425c80e90b4e18747f385cb0b9a12e4074864b1bda0c5447481ef255a2db41c58a27034528b60d581a7020e40a2513c057025d2896840818d0065288e019818b2555288625483ec8133010c04c4a1d8e3a4baa50ccae5228e2bca50bc5531fe9283e33b86488fb302443ec4a0583aa0e3a500c4a721a520c641890c293ff02e497f49fb91d223ac36449f991d623a24f9c39b1b5d27c66b68d3c93df010c78449d586460cea4e8c1cb021605124e7c3231ff51f661ee803282ab055467f8c85029e33e2339c6730fb61f624e6c139001220aa0aac9cd1916055468a49cd8292052c64843e987d210ba4e5c6f7135e1bdc4bf92fc842f1bc43778216938f34fc81949c385e21a824dfc46d083d26de27b84f2935f0c8486949ad9e6a43cc366418d8a7212bc0c68bd30a721d942968431031a375a0c4c1890a5926365958b2f09f22ce2474c6cf11d21b223b3c6ff0ece385a4c3c71b06561bca4bfc71d23a925be2e686ef067125ae08e803291c7292c27c8a46864f451c53b4325864a0c9c019432b8656238a4b0c0531da123b61a686f291d702ec05e86a091d3119424448e3865a00ca46ac4630911233e46789db09fe2e12467c4fd09f22772466c6ff1b59232e37f9144918f018472448c3a57a2e3a45ac12d067d22c638e84ab065a1bca457c53f094a00cc08f84c691432f24406c80d1721225638e8e22911b05041ae488982460cfa418cfd30a1d203627c8baa8f03018c3c047cd8f9a22023bfc53d1e011d9629c852a8e23026c0d346c3a5162dd2337d1af1a71189e32986270c6b1bdc88a46278522169c329864b0c9211ac8d4842e8ad70ea47904513830e0e4225fc653097314f439b44b381360c34161449d870642d224dc397159d109652384fd13610d9e1cb88d6804703a429e80230df21cdc32d80e90a7a1be439b909d03e6127c28085990b26131424184851e4a12cc67e8710866313c479484ea860b0e5c45342ad831e14c210bc3ed254108462418485209108362cf862c8047085c106821700462034156821106ce1fdc91e928721821d92156c0e90a7a20c437886e5066212e439b421983e61fea10bc2110c4e18d2011c0e903e614f401186e50dd615ac39b42118b3e03a40f983670a7a085c378831b0dca1bac198832306521cdc156856b0972084410c89610dfe22545244219860a0e5c24a859f043212542cf8abf0d862b82182d313072e27ea108c331064614f437287370dd607cc2b586a304222a7418a85c907120f3a156c0e90a7a085c3728b0084331bfc7d542178b3e03a40f98367101a20c410b86a30046083415689610dfe08645248305143a233425f4305892a494c2cf8e2d1441086637f859f14ce22bc4598a23146638b424d849d0e4a0c544348867079e20bc4208da90f960e6c10c85130e810ab60118831163203a410882ad072e494c56042ada62607cc1cb82ac841b03a40f9820c8423084437f86a3213a07cc29e839711c225bc2e48315030e0f3c392839b0752219c6d487410a8210948cb4211872e2bc2106c3a71d49008e074909d03e60eb4106838d079e1b7c182821100460a5a10bc80d1062167c07481f306ce209485b82170cde1dfc24a8a1f1c5a28ba42fc397157519be1cb8ad311d22b3a10bc59f0cde299c53888af144628cc10b8960907b07cc1d390e08cdf0e5c3378aec904b18ac074480d81d207cc3fd8626841b03a484e81f30a7a08341d6838d079e0c147928297232e008c70347fb86f23eb23bfca7d150218348db85a307364642361c703215d19be4748af08c4f03a429e86fb1601168e330903f219515fe1dd8f2c8ab31704074455587e62e0225cc53d031e14c464a909d03e614f40c78fa90ab2155486385c91376121425c456b875a0f3c35c874c86cf0d9c2b583230f0d15ae37580e90a7a3c0432d85070afd0d9e2d18bc10c4e168c1b3925317010d9e2d180e90b8207cc6d5853d12fe0d9c3378483090a1b0c2b581871bf21c4606883a9079d1b0e242848303e614f437d8fc51e4a431c7448187249119be32d8fc511950d9e2d180e90b82189c4bf862b03e6167c6d5853d232e0d9c2ad84b31f8a196c1bc89ba8c570eb479646278b462e3a2e0c5531321168e074853d1e02141c387865b0aff1884395436781d22f640f98b190a7a465c2cc854109aa142426b85c906ce06045ce84950a32204c5e48b39108a2b421b3c66d074e) (ReplayFast.packedGroup 6 0x3f7a69fcec920f534f673a87609a6b124c36b930d1831222611488889a47195c7804d1da4d2434268ac6591fb1342e04780911cf933fe32c83ff236133f611482c08e671ccc284859899f31bdc37d8ac90c122b2a66ec18f23cd2a3617f8a8c99b313f44e04cd5852219b2212c397084903663f187dc812f036444c843b012d32ae2b68f3299432e848d28b86993f13f44f2860d13bd32565c3860d1719281e27c84fd140d324636f86e300ce01ac2784c8ba62a3fca30dc6530b5a19221b7c36f0c3532162d0865f0c16410262ac1c903864a7a54ac3ad2466466c54a8e08989b0e0c7be4a95952a4a22625c09b058d312637c8f3e98870ecc7be4c41875a0f2a61fcfdd234530d6147839298671974876401d803a3c0a53bc22d0cb217323e7ca770065184633f86110caa1f3c36343b788e20eda2b7c7150ade1d3a502c1cf140930c625383e8969f03743558b4e80830b3c0204b6d96da3a82616c71d028213c2613c5431a7130960288ed09847127c7da4c21a14614ec28080570989307e2388bde941f16b45074c1d8d7a45ba60cc53f0995304630386650e0a37c2607c08f05d62a5a603c2d9049530162ed8b269803176c16c8e6a97e7190c14b47f988b61fe206ac0d500e52fc634b869b08e21d3a5f6c61d22fd2f861b8825104f921963108864955707f422d8aaa95e72bcc3594bdf85e21a725edcd3502b2053c6914b6788c62d9a5ecc46921dd077e01b81de97970a7c16582f696db3a8c17b4b679e4a03e42454b658bb610425b1c0b9019a122a5adc45f25312d4e043808519a91ed60fd829b0f691d766608cb1196632e43ae8cba826f06c476381368293052465f4b4f85960bea5a3c1f9048d2cae024812e9077176487d87b11076183a593cf6b082e0034590c0131c6d2c7e22e84510af92c0e32a8b028bbf19442ef4b1d8b4a46f21a4c05f00c20d22333c04704f5151633385450e7914b6296853108d20f742b592aa82fb05040be4b198e023bc258ac2ef0d3122562ff832b112911fe225847e9517093c06845ff8b5e106c2ff4a73825a38721f5c6ed0a5a14c41f592de936b14e478049b3962a26d427c89b2937b29cc54584fb13792c5627f84fd14d12b8e3328ae296231ab485d85bc95b336bc56c922c961f1984827820d08721ab2584c1c1089e3d5233dd1cd0cf6191a520c44f03822902582c30721992c0e18a861d0d912c061188ae695b30e6c56c4afd83820e7441f468586f21a12571cdf7133220bc1cd885321792ad63058e90933346b473b8df692f718641c1861f2246369413e497386d2387241fc0e5089e38ca2dfc59f106620fc57185be92d319844f983cf05ea48b249bc30f079d23de02c87d891e30b348bc48e18386023407b8e609197017475648b788720fe244fc44d1e2d1d7e079806503aa1d7a44dc08f05ce034244cc45307b2103a449c1bf027920e6079858711a91bf632191508bbf169c32444d58a6e455a24cc5ad157905ce29c818f02e512466928d4519410e7e29f8f9a854f0a9c7194155878a0a0202dc05b0e1e252a02dc719126e055438a88d70dd224a44a7805b072e1bf429f84c509ee135439285df1322250c4bd892480b71c5438e88fd12521c6438780c9016e12241828919129e221c06480c700ca016c14c84910d3e250c305866508f236bc916866f19560e7c1ce80dd0a8a38ca248c025002e08ec20241558e2a1c3c49480c9018a20e481985410ae2055447888f711c213e4375849882ab032438a80c5107240cc2b885410e321bac494889b02aa12444cc896909f2126653d839b1115124681985410dfa019c0328499113205f4449849109f2327c45b8d22913340cc2a087150dfa0e04449889f09f2232c3928665156a226224cd0330a821bf40eb81eb0923224c27c849082ab24a444d88392066150437e806700ca008400b814709fe04bc392849902a9226e0648715018a20e481985710e1e1bac494806700ca25cc57e8b011136046427d81551a160f0c4454b0180ce01940f5817895fb019c0328021002e04bc0f5838102f922de06d81b103ba1e843b78e5f00e2000c09c48398e1e252c46b871d11fa1bf427b872510d21c3c38a8719063a24dc41c88b7124a250c48f823b092a4c44498497b8a862ad245bc4d5132120e637e84f712521c944338da910d2210426a839715f9177e30587150e32032406386a30d3e1bf427b872510ce36a44378763107221a442084d50dce016c8f591df0382150c2ef8991019200944bd88b7052240d257ec7150e32032406386a30d3e1b9c375894f114e477c4c89013157a150c4bd4af78e2a01ac03384a715ed0dae38e836a95f3150443d4af78ace13d2579d03d0e450dae1b5911295df01a403386ef0dce0d8a575d03b0e412b8e982820f050a0b0256fc657061e1b2256cc2f507952aee32c913b0ba118be55e829124ed177e3328701217e168431791f7245a11542ef81fd15752af63298f92957703948a148378e0a20da55cc2d121a91cae387872a941f193c50742ad8a720ab250bc535142d2ade0308d1c956306cc7ab4aaf85a63bf2555c5dd1cb243e2551c7ad0ee201c400282468023053c87585e710ba004400190388eb302143ac4a9d8cee10c2186c4b901d10bfe18682ff01a11cae283872a8d2b1c4c34a874c8f9f436c33f87cf0c22))) (q (q (ReplayFast.packedGroup 6 0x34c05d81b1029e40a465c9039205a094c1a080711c863a6a81cc0d301e231fc07a8cb5205232e40a781b1007602ec81d8cc52072094c1a0910100e140ee07a8cb501e231fc07c8cc901a6004281cc031017a107a816cc69089a113c6628d13199940a60a781b12037180465f901787823302808c147029e0514658500d859640b20b0c1bf037606d46588cb3196a05846e5cdcb18fd401e3f18f571b62369466285d508293aa62278ea89feb056403b4fe7997e095c65b4fe189a6332a73ac2db01e639d466284611a863f842ec8f9e9a8701943d487ad1cb6179c09d813906861e2465f8cc1011a09bc0e6901f196e034465d82e31a853f8687d8fdf9dfa32da73ac0f305b6177422d8fdf20e239d420b8cc719860f4c22f804d20e93f7e3f487eb0bce38ec09c8fd9801e091a4e6c8010ffa397c4e646bd880e17542ed869f0d7a333a7e9c06501e203427e5c1b3059e20aa7dad16f183a1aec07d4ec3859a0b4c65e8ec319753ad675a901a907332fc1a98cb08c1f3a5c661817109a6331407788391992012c65b860f1f3d3ece0d88f529f57135c6654fa586b632e27cfc849199d3e6e0fc82cd089a018c072847108d6333466380891f3632d40da8e731cde22627cdc089089a018c44c87eb1cde38ec7398245037e06ec1a08cb102c232ca7b9c4170bb6333a6e5ccbd01ca00ec039876b0fc63ab4668846b1132331a40dc0ef206231fc01d8f78878f0f1c65f460f87aa113420785bb008a0f543f287d1116e331c3f687750fd6206c7bc8c7f1b963e4c2358cbd0d563dcc3074f7981be01ca7b9c5d719a2176c65c82ef00d21fb43ba8e6f1156113403180e51eb63dcc63f80ef01a206b40e38e731c7f0b3c6604dcb801a332c74b8cc307aa334455c86a5197a09ac71f416f82de32fa006c8ab01de019422680631f3600341ec8cc71f3e3de42358fa50bb632e417780d1035a07240e38ccd198215d46e58f949f4b113420a4f9b9f363e7e6688ab91f293e6e226840f1ef322ac0778065089a1fac7378e3b10023e6c7c98cbd1ef23e427cdce6f100211342388ccd0aea3e447caccbd1f2709cc65f4f9181ca1aac2404f798aea33340e480d105920bac1778cbb197207f42ed82468a470bac235864322de10c421980310a46449414b4f738baa02146598089198e021c65d8c691572176c6688cb908d6190c8b784331bea148c8924f6f85360be27b1c353197d38fe2eb8d6d202e38fc3074f57869e32fa7aac08722553d4e26b8cb09e073ccc7814f4f8bba116c7378e7f1e9b105c79fc01321f105d60ba8cbe9e67039416d87f89e532d6c661484f8536213a790c46300ca03cc6e988ab199e1aec2454ec98a5237923afc0a10bb21d843d887db0ebe18943148cc71d9237923afc6a711560b34786845108ba33246668f21000a07f465d82e90ebe3a9463f4f218d4e176416682471cfe1f0417d4f1f8d4e176453c8087010a3c6665d8ef9871632ca53cc2cd00c238dc3c28e3103ee07f440e8299197619c41c58625070e29e271cc5d91c8238e2764c1ad015e3b2423a8f09206232d40d781b51df13c26233806b0d4e1764166901f19761d843d887db0ce2189490f4f0398fe3bf61378cbe9d93332455c8cc51b923bf47648cc09dfb07040dc8ef9999a14a46594ec999922ae466286a7059a3b2465981b703763bc66588eed89ca3332764c5d9015e14a4666838b19761d843d888030fb612042a386749c8300040058e409d8f0224225877c9d7b32c481b8ebc9d732aac65f4ab99572175c22687c11cde1052756ccbd05a203943fc8cb91d5a3ac612b8cbe9d5b32f416886a901ca32dc01d8ea580e61dcc3e182fa9d47099465f4aab955632d4723810b196606e4747c3c319812aae0d781b5036632cc6668cc113a2051c0b284e518fe33145558e6f0ede4412555c38b19761edc3e08aab1972095c12e8cb71a87350c65e4aab89ca0e2c65d8cc513a2059463f814709be139c046806718d22aac6688dd30e920f041c48cbd0de60bec3518f4895572aac83080071e9d39f687c8cc4909309e465f454f85ba114420f84e509b217546668ccb0e76070433a854f0fbe212273dc165197d39de45586a50d4e332465e82e310c139d62ee83d508b6105a451c4e511463334247845d0e76070475c4d4383f640b2461c8cf118534ee2bc8d3a99fb195c1858cfc9a2713742718208991f350c64781531a2526f606d8e7a936726cc4de4e6b89d21bca0c4c5390311343e7358d0f087a3322735c43f0872331a730c0df1df211fa72cc44d0af61202724c45d105511fe21c847e9c730b6c3be4dfb9bf60b1271ac393039a0e32719c6ef0c820e4a709c20f2199145e24a8e130a2d37ce2b88df301a1388e7f384009b5b127c93048ab9b5a22aa6e3c12d1b8d36b68528dac915722ac6a2839711b5371e29f929c847b0064014823d1bf6371a70ec4790b0536b64a38d4511b636b4302860d0c1624d449d85a514ee0e5c4554e098cb246826abd0a5011e218c95380e9075a1bbc5078d569bf700640148dfa9c0f03943da4dff8116023c3eb4dfb861608f26f9c0c3017e024404693009be3194c78c4deb8dd61bbc2fc4dc78116023c8434d078296341a6d6c94d0c0a023c046921b219136ae14d8cbc9adb32dc2dd8cc29aaf030c0608091011e42a26a2c08f011a) (ReplayFast.packedGroup 6 0x1da54bc1c5038632c472b8cb286cb071c0e881cd196a0d9465847a59eae330233ac1d303aa0724658877b196919c68b98cc2854f332c16b8c7f035a03bc65a8151196232fc0e5826304e609bc6598cb9197a32dc042806105b2038415340c5818a0b5e665903702b2071465a40c58ce203146678675196a07140e181c7196232cc66082d7197e32e413a8a9710d919d633880c5199e32fc33a8265197119d6338814f1962136466280db035a01740e88cc105ba072c65980851ce639fc7378f0f0bba1e92338c45d16da33340e99036818b06b406680b9018a32e416d85d90ce232c481b814f196a070c0e481c71966333466080850e760d0c12587a70f62037c3ed8cc90cea163c811467185b606b40e28cb501b638e2062c05d00da06b416b80c51962072c0e28cb3196a021406d882b197e1ef43384b6d88b61174662883b89a633323d2c4d919890b5e16b81c7196a1e940a787ab808a31fa16bc04518fe0b5c0428cb3038632d40a787aa85af31fc66082dd035a0b5c0a78cbf196a097412b81c9197a32dc66680dd0076117446542d798fe330416e87ab196a070c0e48cb3199a117441d803b196e095416b8a9781ba32f241dc1c9199a117416e805f035a38bc06e87e98eba32f23d5c77b1d46333a3d2c04503aa333422e81cd196631fc06d80c50eb11dee3ae877a86cb0d94659477b8ef6334463f80db198206b40658cbd0f060d043d58e668f0731fc66082cf01b63ac465b803b16da0a6414d8cbb040e36c46d28297198a17543218f65198d1dee63f80db19821d7465e86a710ea1f04758876f0ebf3a8465b475d84ba32fa338c25d197a101e35382fa85af02140d684071d39031606680b9018a31fc05182d705ba0b4465d8cc1197a433c0e881cd196a32c43c4814f04aa43fc65b454f80d622ac068901f05920bb41718cbb197232f40fe854f048e1ec43ed8f0d0c523c24663460f85b61124236846108ce19d46668cc9198e037c7638547090103c616b8cd1059632f417c80f088ff02c405182c907b211fc2ea8699196e00ec7b3807288ff028c7b2840780763f9a1d2c2cf05ba32f466880f908ca3b02133c5db080d092607a8ed88437098465e416f84be099c65e8ab9199d03be006804584c632fa006c849199e03bc65c883b001a332c0b88e97008a33143bd8dcd009632ec00f8035196e35b40fe87a4808b0034665860f199a3a5c661883b1972212466788ab01de01942ed83d508b2105c3f58e6f1c7620043b08cbb05d6011465881c51db22a5c2358cc9198e3e4c65e80e50d5611fa022ccb91092333c2ed800d19963a5c66183d50c1e333422c84170fd638ec3b08cbb0fd2179c41d8045068632fc660826f04e6071c65b867119790116124800f1125003641d8cb91092333c45580ef00ca1e0c661800d199211940b78cc507aa011465d90cf05d633047af8ed9199a32c422c83431801011665c8849199e05bc66285db0f06330c3b087b10fda45ca006c783107632e44248ccf115603bc032800d198a11bc3bd8cbb05a607f402280d11db2071c0e18cb1198232cc3ae83430ebe0e9431285d50e721a82022c83b1972212466782e5197a03943558efd03fa0b4c6618cb71ada011414d8f6f224e086a0b7ccb910761dec65d81fd1092333c3c180ef02de012c03f8cb71ada007c01a87a5a1e617543b087a90f4a32fc10d82731b5520ee41d878382de01343c1483b9092333c65c8cd11b923bf441d4dc99092333c3538f94907732dc6b6883a909f32f440ec275197d1e3e20f83db19851dee23780ef00ca023c86782eb1982034476c82d9038632c465983431c8a1e4471d912f1fbd19c6175808f01de01946078cc91f3603422a7c8ab0bb617646628eef19a114a666886a908a203942ea82c9019e153c658805f037a093465c82e7197641cc40e86710cea18a439d8cc7199a14a46e4424d837a017c1a1877b1ce61e3473f800f04991dee004800b0ef5153e20d854e8a53106c142811119a2175404382c9017613942a98529196232cc02f81b70f1e32f446a92df1992189435480e521091e3e16482e105c632e466081fd06861d7e126878f1c89177e35491d28223334406780bb08a2116c22e8457199233146668cc70836487c2d68a0f206a154c24740c7996206fc66681b7196617540fe8ccb1cb233041718cbd05e2334438c80cf018e030463484f10836177c7648cc70c52213c65b8205006604442f0875f199d396616480bb037a0d0c12687ad0bce04ec833814700fe31fa2efc5d5050a031c0608c690c4a1a342d6861b109e177c3798cb7064a3bea5a3c5d50592013402c8c7f196e40dc06f8ea10ed6395472c8cbb05ce2d1c65c4e59996e175481c824f197138c680881e28edb32c41ad8cc085f3021c2fa8cc500c6179466780d3017a02e405d80b50eda31fc07980ef1fa6332465a8cbd089a1aac165829b1c620be40da87c5199a200c7d98e5919951db60fd820f0bea33142f28ccf0baa034c05e803b00e63d943b5876d198e1ecc81787a5197a0a6c144821b0c4a4a646b6502f81f23324817844d08a233142fa8cd0a05f03e4664803b0baa40ec8178cc4a07703d465a80d300ba021c2fa8cd105ae21e44158cb1036a3bb281cc1fb05a6091a814c0f9199211342278eed198903c60788c7f007603d465a80f91992)) (q (ReplayFast.packedGroup 6 0x1d466480e3038606b416c8ed2838701d466480e30cea32e404280a71966072c0e68cb1049a33020b3c00d196a01d466480e30cea32e40b380850002002465981cb039a32c4660814f1d763d120b3c0751992038c09f8675197206b46e4877c801b01d466480e3027e19d465c81ad001a070c0e38c7f1966330404282d90ef9038e06f80e30ef504fe2ea8167027e31fa125c011198a0f8c33a8cb905a6090e8838cba838b01d46648675197201840d680cb198e343c1eb847d10021ffc3fe87e10fde20ac45b842705a60b3465b8625197632f410082b1052d04fe0778cb50022331403a8cc90cea32e406680b9083e3fbc00f83db07ca331c03f80892086051c09f8cb1156e33040e681d5196614cc666851516e9059e2ea8011198a06b406681c5083e3fbc1ed8cc7198602240b341c58cea32e416c8243198239643c6836482cf00f446540118cea32e40088cb103a2330416c80751992071465a80e302ce31fc22684110bba334403a8cc9002232c40e28cb501c611340e58cb3010a06b433a8cb900c2074466082d903a633342bc816718fe3aa435180b30fbe033406585d50d3e1ce42a685110a2a331c46590ef007a330a0b3c6751972018403a8cc9002232c40e28cb501c611340e58cb3010a06b40e88cc105b239cc73780b90496059c03f804d1e2e330a125c0751992004465881c5196a074c66685790b2e092c09f89dc8497004465881d1198201d4664844d054d004603a8cc9049632d4071844d0cea32e403081ad109e33040e68cb3010a1afc3ab867519720b3465e80751992092c65a844d01c6004423d46bf80ea33241258cb5089a038c0088c7f0cea1afc65c484f80ea33241258cb5089a038c0088c7f0cea32e416c824d0d7f176c7cf424b80ea33242268675197200340e181c718fe32cc66080df10d901d61258cbd00ea11ee7c98c7e84972d8c03a8c7f01de32d4070867519720b3423d8ccf00c206b405c86a31dfa32dc0fc86bf1b7a01fc6b68e03003e24cc42787c10f7a39fc4158247049617546df8cc4909f32d443a8cc1039a068a35fc675197201d463f847b199e3bf465b81f905ea09f40778cb501c20b3403081ad019a02e40a3816519621afc3e08875198207340ea8cb3199a02147398d43049611541238cc50f3f331c2ea8fee8d7f19d465c82cd1cbe39fc1228343198207346ef458f88b2163c662447b80ea03164248c7e80eb031466081c703a2073465a8cb10f1201d416bc5e710b901d603a8ccf018a33040ea8ccd1cb207340e38cb501b60b5c662858f1966021433a8cb900c206b43b88ea1196e11ec059458f88ba11540f0ccd103c2331a23dc67519720b3423d42d7818a33040e68cb3010a071c65a80db03aa33340e88cb10f12396403a8ccf0cea32e40d684592282231c2f38cbd0ee23a8454e40c580ea333c062884e83c30f8c8a940c5818a163c65881c5196a036c0e58cb3010a074c6668075199e06b406680b903c2078c2b9848f0cea32e416c8061035a1a8c35d887519a239243de41e1818a163c65881c5196a036c0e58cb3010a074c666867519720b6403081ad0f3e1e8c4158aa308b217546e68cc4818b163c65881c5196a036c0e58cb3010a074c666867519720b6403a8ccf00c206b406680b9018a0b5c66886bb091e15cc26c8cc508b202cc3d181e08b1f01d466780cd0172163c06282d7029e33447708cb48b1f19d465c834305b201d466786bf152e32d406d91351e62163a54ec26d196d1afe3c88e3b0cea32e41a18075199e06b4300915b01ba163e65b847b84da32f203ac675197211ec06d8cb5038a070c0e38cb1196633041a1858f152e38ac2f380050ee201d22c7c47b01b632d406e8cbd019a02e406282d719a2163c35f447b953a19d465c81ad08f633142ed8b271b930b646608e591b921e36721807688f719d465c8e57199a2a740d6847b198e022471182d71cb233048348e7f0f1a1364658478d85b20d0c122800f0f1939660e381d1196a053c6584e2388f6331c0448a9d0cea32e472b8ccd00ee1dac3b7878b20d237246604ddf99661e24775447b87c619d465c8605019a3fbc6ef85d508f6330c01e80730ed639543b08cbb086216b432185fa88f73fbc1f180cd017227fc245921f214611ec2d68e22953b033405c80a51cb2334472b8ccd08b211546628cc707c63fbc54e848a9caf19d465c81ad03a607540e48cb11cae330272cc0a5016219d465c81ad08ba2db466681d303aa3af4660424b816219d465c85db08b2092c66681d303aa32c41a18cc09caf45f465a4dcd88aa30067f78cc68ceb06b433a8c01196a03bc0e181c9038e31fc6598ccd198203140428cd1197e097412b8cbd196e0374167803b1196116422a8cc5198e17d47f74c0198021eaa6d5c7350d9d300633a81ad029e0b5c06d8cb1197e07440e581d304ae09746608cb3199a32dc65e82cf010a00ec26c8cc508b2232a33ac7e90cea2fce07080dd0ef732d40778c7e8ceb36ac0d680cb197e098c132825718fe333c65b805d180219d43b98ccd0f86373466082cf20d6331c3bd8cb1038a32d48b88e65080e32ec14c8cd1040e2fca3bdccbf04c637341328ccf0cea33346d5878b0ef632d40e18789228137366d5878b1b9306b40e881cd19621e2409c4dab8ed630043d5440785a2101a600c7e901ba) (ReplayFast.packedGroup 6 0x1f465c806101661e6c0898cd11ce639bc07e8cc720f63334236906f1989090e1ec8416822703f4238846b022633320e8c4e5198905be0108027001a034c07180d108ca33220a4cb21082d04f6085839b021a0e3a09cc10d0216117422d8ccd1bce331203ecf63021e04340168c6904a601f466280a38bde17dc379407d98d2043c086802d04a6028c66885d5021632cc00a813900fa116c07e80e31992117c2318cc7199a0f6469f841680fb011403e8c7e827331a4087810d005a094c0518cd10042009c00680d1027231fc0b780f3199104e60138021001a0344069810f021a00b4129810b1966005403e40a784b632da03ecc690146334422d85d5010a3ae47384015805a31a41648015027a3344121825300fa32c4086810f014501f601382c900420034053813d19a200b400a824304a61a2c06885e5199e19dc2ea81d1198a02c405680fd049601f463f8139029e105465f8cb50fda095c3ba881b196d01f6077826304be03cc03e8cb5197a33240a486ab13c9092e164802d002a090c12985d503a2331405887930fda1052121c0150eba32f416787a483a3029c00a8c6903a2331c121813d19a1090e0168cd70c7e22c209ec13d0029074600a81d10f4a0cb40538c6905ba0b546688cbb0c8225fa0e8c421014e0054164802f00360084013802d001a31a41298cd70b5a17a42fb8cd1128a333c16e82d1198232f49508e7710c2095412f86f3199232dc63f84a5007639842048cc2814f00540538cd1027b0b443f44113a0f6331a055c1d10279029e00a82c901fa00b4053846f08e211ac6628ccd198e02ac1298341022632c444981d19bba2262089c02d002a0b24055825302160d6c87e40ab814e11bc662846b198e0f642388ccd002a02c407e802f003600840138c690baa105c3f28797254241ec05181131965029e01382c9004200340688015005e006c0168c69254212ac05182530d361a8418b83bb1c7e32f2051c5ed1475005605182c901fa00bc00d8021004e00b40068cb905b60b6416682d319a2330465e8cbb002a409c0688fd3196a31fc950838b1966029c14b9161060232dc80c869d0d3600ec66687470156043c2578cb1086e053c6638ea114aa41ea055c5d5014631a437985f1198a3d942f58cc6814f32e41698cbb05b233041c5802f004e008400d92a105b633440168c690c82029c66684ab23ae139c08a40a799720b4c65d82db19a2190c66382d919820e2c65982cd197a009c00a8021204e32d40e88cc9016202b407e85790a2a41ec40f879c802b32e416d8cd108d6331c2378cc507b211c4666802105a632ec1668cbd05b2330405880ab014e03f4017801b004e4a841c58cb30a2a41ec3cc879d1cde1fc4214862522c232dc0fc8015007631fc13b8f7283a30b6c668800d08ca3b0a0e3cc69229a3a0465980fd021a12ac26c84db198a1bcc0e38cc71a7e22620e3ce81005e071c65e81d119a20b6c12e8cb883a311ac0e5c63f0861071e16882cb048633420e2c0ad03822aac1a88cc08387176416d82470f62200c3ed860e835b017c0308fa5196101b639c8cb503620d0406980b5001a01b40a780fb197e0d3c66083a507461f4c3b782570ebd05ee0de805f01c61dac004882b05b20b3c3f48cb882eb00ec0b3c255196d04fe22882dd1ce502e616680ef196a038423781b100c202e42ea841f1fde134c1e983db198e3334661906b208609e43ee83f9199d02e616680e1036207e412387ad1c761f7c2698ccd089e43a42bc8f55011232ec66386431bca14442a54079997207e466290f90f621fb4830407585ca3a12026c0db02b201c2025c65d081a20742fe40119f3e00441f18cc707b6330c1e9804b1992343c22589d902ea3324071860501de32d4665857b16ee11f440087e107f232dc1358cbd0d562dfc6d585988097004400f80f300fe012c73d8cb08097004426980f3003e01fc0778131070205ea008c46d01de32d4032800d137e134c2728ccb1962004465c85f50bd2334466788ab009a012c66480f31515012e228804a809b003416482d100e9012e0d8805f01c615ec35289cd090100464df80ef196a0044664804d00f2333c2f18cd105b6012a03cc04d0022332423680ef196a0034455804b05920b3403acfd31979012e4df85d509ca32c40d8804b1982038c7aa87591e3101360088cc901de32d42728cb1036213744df85d500ca31a4228844b19a2331c2f88091009633046e980792541012e1a1915d180d00460778cb508da139465881b1137e1754032800d01e6004466891531e42333c66088ab0686034409d82eb0f2232ec71d90b2802303bc65a8cb1036239d2006c075199200342278ccd002233147f08675197201d4664800d089e33340ea8cc103a632c41a181c9196a073c3c480e30af6054409b400d80ea3324071813f001a32d40b38c7f038e33040e881cd03aa32c43c48ccd0396012c7498cca8097059c63f817502ce31fc03a8cc9001a32d40e38cc103aa33342bc80e3027e070c33a8cb9035a02e4025807f196e01340fc8d01198638dc65e82db04ee3344667824b0389072e0e180751992038c33a8cb9035a02e40a38149009609cc65b8d011979071e03a8cc901c604fc0e1800d196a00446628675197201840d682d901661e8c0e38cb103a633342bc81e309b20a9a0e3c6751972))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32e41668cb517e6056455188f10f4602bc0ee41e3999e1aec232848a80df056403741d18492332c07b8bf30d7611940f1824319761dac3d9821b19720bbc0e8424981ee1aec2328ede848703bc63f80f70d76119400a8c6909ee01dc0399037006a00f401d8e47198632dc1ab834d0b8e3c44851848e8437005472a87611d8a17541a08e4719620d0c66082f10d36189455741e381de31fc07b86bb08ca003404782eb181e3b640358cc5226640dc03b8ecb1132331c8b786430baa2d6c33841d1801a01a42f2889b04b61a6c65d8cb70c4a0a220e5c81d199d06e606d8c7e835b0054006814509ca0d047578ccc81b7036c65a8bf3078e32f20c2c05d1b4a1a6465d8cb7010e0b5401d8e2e82f31ecc0c281791975061622b821b01122fcc0c28da506b606b4658882b036e3be20c2c7e30baa17a41218cc482f318a410d8289014d04de00680690ee61f0c45580d11d820bbc65e8cd117e6101a052c1b520d501d62bb81e280db03e403a4029996a31fc0a7802900da32f465f9017014a02bc034804d8c0232e2014c019001a01341728ece803300540148019005602444558cc7199e114c66285e321e901b60a780a5015e0054006806900d632e46628859226a114c1a08cc1198e01dc3a48771030a1e8c3c48cb31c6215cc0e5404d996a31fc65e8149029e02940578449001a03440dc8cb903a209241a0806d02f215cc2c3813703c6332c00187a10ede01320bcc341196a31fc0a48131015e1124006857102f214443c48cb31c9e3a6a124cc7f0292053c3c141798892003463485711f4e331c2298cc50bea134c689825302f21a7a0e8ccb518fe06e465c8449029204c4634874903a245b41248fa7198e114c66285f509a6344c1298eff02f3332c0bc8fe3223e230a124c789039632ca0e8c131089200342c38f751e1617d42f98cc508a6331c61884f0837305240a780a5015e02c400a800d10b244d41a08cc103721e2465981cb0ae63dd47188f0b0f46175455141cb815e45b42888e4f10b906e63a48449001a03446348389030a331c2298cc5147245b426e84e30a4217c437987370c6e43c20c2ca391f4d052617782f1197244d466040c5818a333a00ac015031632ca013c5dd164d00560138021002a0604017801b254205220b7c76b00ed05262558114827b011465c41398d461aa47858cd082270e2c65d401181de00440a88cb4821b2fcc03b4005800a01ca085cf59000b001412240fd9c821e9a050c75d197101f612983411c89012e1a18244802b012c00a8cd105d60bc4085810d0729005602580a1197a0b7c1708cbb197200543d4807d0baa1d8203ec0150f52012c0508cbd05c232e416f8cbb03fa39f402580cf1dc500560858cb30096028465e82df19760b8465c81fd00fa033c00a80fd005e396c3cb828b030a18943148511086e331a050c113198a028465c804b019e00bc127841e8227028465c811318fe01740858cb300960bb466082e719762fcc07e845b1ca1044e02580a119720b9c65d8bf30f6a096465b40a197e601f402580cf021632cc042802f0142333422e811318fe04f46628f1317e604e209ecbf30bba04e66808fde822701f4030810b1966021400a8e731cde1e1471d8113198a17747a6411380fa042c6598085002a012c067810f8efa232c2ea80dd807a1e3a050c0a108b60742050cbf300fa01840858cb3010a005473984e51e9e331203ec04b0176042c65980150042009c05081bb035e06e46668cb51982374c07782ed19a231fc65c84e50ff23312025c10b19660524662804b03763bb2025c0270042003402580d101ba32d4818811319a2092465e86a908a2034c09e8cc100fa32e40858cb3010a043c53c40dd8226334409c80dc821f0524662804b005e3c4a06ec10b196606bc0258149198a00bc789807d197201840858cb3010a00540138021001a012c06880d301661e6c0a48cc501ba331c087810d01fa00bc6348f551976061428884370c8a39aa0a4c11319a2009c010800d00960344069807d1972042c6598085002a177422d816f196a06bc7b5814882df034c07787f918fd03760898cd108ae009c010800d00960344069807d197201840858cb3010a043400a80fd02de33146f380dd199905be0898cd100fa32e42ee816e8227042c087810d18d2072c0898e330de5044e089804b04ba1a7c351800d021604340e5824b198e009c01080d101a632cc00a80fd1bf232f417d87bf0f2e41ec2738ccc84bb31a4085810d021e072c1258cc70baa17c40b78cc48497190c1c941cb8226012c09e8cc1021e04340178c69138617542f88cc502de10c4663416f804e0084006804b01a2034c03e8cb9021632cc00a8453164e06bc65a80ef082231fa089c0270042003402580d101a604f4660807d197201840858cb3010a043c0868015005e31a439c87470e921bcc66681bb0396331c22a851501661f7c2a840dd837602cc3cd907a8097044c03e8cb9021632cc08780e302de3324668846108c6117c6628ccd0a66331c2ee8515049631fc06e8cbd00962e5a125ccd101de32d40708cbd01c63324230826b00f232da089c449027a330400a8113197e0d445554113889201f465c8061021632cc042801501661e14739879b1c7639bc0898cd10496119c66285dd1e7e112420b424b821632cc04280150892) (ReplayFast.packedGroup 6 0x2fcc0088c7f1d46333c3538eb1196e39e403c86250c521f04663876f16b63d6c66140a983fe01140088c7f014a0b9c65d82ef19a2033c0608069002a331c31481371eb6330c02c803307b60f84662864d0bae093c5db40a78916283c5ad40a580d200340548cc91cc6331c05380a51989029e0548cc900d2003423080d1005622ac66785e91e6902960548cc900d200340558ccd08c6226c0688cbb115601bc6688629115601bc6688ccf08c601140088c7f014a029a055c453011202a46648069008a2fcc0088c7f0156333c0378cd105a2036c465803b014d036e0088c7f002a003409f81c1037e33046588179028a1dac05cc14700ed02ae229804517e6004463f800d115603442328cd10bae0b446ea806d80da32fa054c069008a0bd40088c7f001a3a8c66788ab01a202a40868cc5157233440b0847108d6094c6668cc7068204fc41c80ab1132000c3f687751ef102a666780a9083a3312054c5d5002231fc02286ab17e62ae4668846b0d16331c73487eb0f862d3c17e8cbb053237d203cc2cb1edd01b60e281bf1961011665e80450395018e8088cb480c315d47958f78808b028402288ab001a17642ed8cd1198a0b947024045802231fc022806900d6036c65c8cc5197e09a465b81f9007601cc3b587e31caa091c0588414808b011466888ab0c0a004463f800d00c601b465c85fd05b601843f380d1197606e4171876119821eb472a87d50ed601dc0a381ad196240dc0de834316da03f2036c0631156004463f800d1d8210746628255196e036c036406380c60282036c01118fe00ec2248f6080c70114668801118fe003416d80610fce32ec0dc87611caa1dac0318cc508b61042031c01118fe0374039406185b622ac0088c7f001a033c224806108223314430846d08ce33246668cc70d4a3b1c0e181bb038207f465981131981018600881b8808b22ac0088c7f001a01b41728cc901a2038c224846f08d611c46628cc7199a39a404487eb1cde1fb471d87751eca00ec65b82551972004463f8015001a41a4133807719820d0480883c5196900467ca8efd1092333c0308cd1115601940088cc901e60034022846101a232dc09e8849199e1a9c1648bf301de32d42ec81f9048e378473f829b0f8232ec43a82e9198101864248ccf115601940088cc901e60034022846101a22fcc1758cbb1dfa1ed465b4045802233240798849199e22ac0778cb500ca00346628061008a334423280d105de0bac1788cb9197633043b08e7f0f8245c47ef40459dfa32dc022807880c303cc4248ccf1156019400685db0bae32e466882ef1d09004609e8849199e1aac0778cb5002232c40318061198a02a43e2880310ee3bb2054c0ef196a005443a8cc1197e05947404061859a11342ed8f91100239bc73f8f0e80230b345f98849199e03bc65a81b1002233142268c04802303bc65a81b1059a01844248ccf0d562fcc05480111996081c3c287c310ea330465f8f1f04de334405c8cb6840f113c41d4011815203bc65a81b1059a01844248ccf0d562fcc7548011199902a60448cc7010a32cc0438cbb01520b345f98fef0baa09341c58cc0830b134c66240c587160f22031c0ef196a15e42bd8fab199900166628cb9000a32dc0c28cd11e662ae40624005859a018c07184491e0633442358471198e333404483d91ca6005400681b5037e32d465880ef18fe22643f587ed1c761dd403b8005028e090a0c2c2f51f36372a0b0c2f519a211ac6638471199a0f64044806301c611240ff8207196e32ec1658e53027e0582086ccbd0d562fcc237846719a2331c08681ff040e32dc8158cba821b119c663846d199a11bc6688bf3002a094c09f810d0f5504fe0df81c10ed9043602e808905a211242ef88cb208600d41ed8dd680fb1d742698ccb08da01a402e800d18d232f42728d13196240dc086876b0ede1e2c09f807d196602340c280d0827f038c17682e705de330465d8cd1037a021c09f425f829e20e20fbcf411999061612f84f7002a003465e8cbf0276051c81b8353028904ee12b8cb70ee61f0c3b587b3002a07dc660813b19620d4c4258185036632d209dc76b0f6607dc6608257196e1dcc3e1878b037a06141a0813a830b034c05d818504a636948168cbb206245c465a41f78176095c65b834f04a636940fb900d1975097e7f3825d807609660698072849713dc00a8147206e3a0465f4249859a2fcc00a800d0ede39fc03b810b028e40dc121c3410289086e1ed8bf31f22120466786a922a6334209cccc3007a04e47308c0083c732c40de8ebc83bb370c66141d18b4e1742052c03b05a22fcc3fc807319721dac03487b3001a0b4414487f91976226c65c406f999e119435d81cb197a2fcc65f81d1196a078c05d80f318fe01741328cb9059a09c465b803b0436332c0ac81dd00ee1a6c3b586250f660a240378cbb19823ed47858cc7014a333210dc0f318fe32dc05d81d1196a1aec2328729043609241218cc48493178c6e091530d36188c1f386510ba1090e39482cd17e600540068c690486175434d86230b4e05a4658814f10f23a840048eda82d305a40a284d109b623b2121c1f9059a2fcc00a800d048e39543b58ea1029e40446588351198206cc593421b8b1e33340148f5283bb333c2f18cc50baa078c0798c7f039632f465f81d104ca)) (q (ReplayFast.packedGroup 6 0x4463f8cbd003232e400280d3016e02d400a8c6906821c740038ccd09be09740398077196e00f405382051d6a330a003c2cd002231fc0028459008a06d465a90311ef2042c0038f3b0f61011600280d3002231fc02e8b27014a01146644019802a003400c8f630289011675f80011ef1006665e800501a602ec05b80b5002231fc00a8c690282006466284d909c213a42728ccb041233341298cd7083617a46688033199e117401a86a700c240c4013c38102fd00660a3800501a6004463f816f028e32f400280d3002231fc00a87e3197e212c12b80fb113232dc6638ea10276175420a917308b6330c6688b5b05f2190c65d4005808a2fcc0028cc50032036c013846d00da3332013c005198a01ac0088c7f008a01e465c8bf3001a02a4660901f197603742ea87611caa1dac01384d91996092c03b4027802231fc03c8cb9004e33240068005198a01ac0548cc1203e32ec06e85d50ec239543b580ab1986036c65881b7037e32cc666808d09ba134c0688b47018d03760548cc101b6009c6648005198a004463f804501ba32c40df8ccd1b8204e206ec027199200640028cc500f232e40228bf3002231fc26c84e5199633342ba8fef0492331c400847d0436410a054c0db000a02a466240db80320014662804500f232e4166801118fe2fcc06d8cc3007a232c72080890f3d036e0028cc507b6036c65d808f004e33240028cc500d6011400680dd083e407c0688cc105d614a206ec01118fe01740228bf300f232e41668005198a119c663846d199a41ac3de8027199211bc80a8cd081b7009c6648019000a3314022807919720b340088c7f17e6017404381fd1eaa41cc73985d50f721dbc0558cc307b63fbc8798cc720423342055c03d1ef1009e00c8005198a01ac022807919720b340088c7f17e601740068461004e01bc45580d105d632ec04380ab1ce63d543b785d51eb60772055c027000a33140358461001a01bc45580d105e202aa013c005198a118401380db199e31a42458f070d82037466681b50b1a32d206ec4e50b12392a013c04500f232e41668bf3004e331c044801118fe00640028cc508c2043a06dc027198e33440028cc508c20064022807919720b340088c7f17e60174006854f01563da43de840681573304054c1bd03823bc2013c005198a3fbc2ea8079000a33140228cd1004e330400c8cb9059a004463f8bf3049a32c42728ccd038202a471c8cce8153009c6608005198a00640228bf300f232e4166824d196213841f18461002231fc63485e1014e2a8c3ef88a2814f00540068147028a0d3465f4027800a3314230806b002231fc02280791972003480f8cbb1fde175405387611986395401e876b1eb100660028cc5004e332400c80db19a2115c600402781563334022807919720b345f9801118fe009c05481e319820014662806b08a2112c6688cc70122374a06dc00d000a3314035801919a2115c6638e630892011403c8cb9059a2fcc0088c7f004e02a40f18cc1203e044200cc0ab199a011403c8cb9059a2fcc0088c7f004e02a40f18cc1000a331403580191ba502ae022807919720b345f9801118fe009c05481e319820014662806b001a113c22e84551992334466382f11cc502a60138cb108920014662806b008a004463f800d16da33440548ccd089e11546648cc71cc63fbc0a486831dbe32d2054c0050309009e0028cc500d6004463f804500f232e400a800d18d2009c0a2834109c21394666844f08ba11546648cd1198e00641f18e6305d632ec7628e550ed63d647ad803519860cac91c8dc2804f02bc0028cc5002231fc022807919722fcc0a384d909ca332c66682490f4232fc0b180751969001600280af004d001603c8cb9000a33240528045059a004463f8bf3082102962ee80aa804f0294033802708a602a46634027800a3324022807919720b345f98b27004e02ae2ed806f19a102a60028cc9001a398c0028cc9008a01e465c82cd002231fc5f987f919a201bc17585db19761d843d88e550fda1dac20980071eb102960028cc9008a01e465c82cd002231fc5f98cb1197e02942ea80a919a2104422c8ccd005202ac74740c19cba44e2055c343180e1eb472a85e70ed642840018f588153011403c8cb9059a2fcc05440a5808a01e465c82cd17e6029466880a988b6009a052ccb1000a332402280791972004463f806f08ca176c49c88f110fa33348128028800b1034022807919720b340088c7f17e600347998005089a334420885d50bb6333c0528cbb011e0bac0688067196202ac44380a8815706f40608cc0814b01e465c801118fe0114166844d17e610442ed8ccf0baa3ccc668840d000a07f40528cc105e202ac0608cb11e5e023465981bb199a1d2426b89c3049218943db828a818331a40db81bf036232cc6668cb51e161ad40ca8736815701e465c8087089a004463f8045059a2fcc054c05d1d7d029603c8cb903fa021c226801118fe01141668bf300ba3afc226801118fe011403c8cb9059a029412287b11caa1dac7ac80071e7502960de8cb1008a01e465c82cd17e60d0475c4079808a0bd40088c7f014a0bbc6688079199202a47568cc481533a8c052804505ce32ec1648bf3002231fc66780ab049e32dc7f780a8815700ec14d81fb1d6e01ca03cc0a505ce32ec1778cd1008a) (ReplayFast.packedGroup 6 0x2a6325846b21dd029e3068dae814b3e8c2e740a18ca60a44162409188f21ab203ec1291fad01e633b849880ef195c91040758cfa3c52038c3f30b7901be573805512e501b62d7841b0bf1018e2808ff680c31bfc5cf404d86422b9c1b48e8b0795012e048846920b5001e0038ce519b60a6c67040459a4234240a58c9c80772a4401d8cf702ae322201dc153029a320a01ac6e90de20d82014c30f0795009e891924f04c20f2a00cc6070b3a2c4200acbdb191d004e32c85d080231bac374812d18320cf41f785c2801f194c148864a801b19641168b1c8017016c4e3400985e2417a003c0071ac60a8c6a9400785520a7c6a84005a0ae41648af8bc480071a5c34f846b0c9500060058cb90eba00341a0800b1972001c658801118fe002465a814f000202c400280d3197a03ec16882cb0006334465d8cc500de369423f86050baa17cc6638d8722063ca2006c0071962004463f8009196a053c000800501a6003465e82cb059e32ec660807707161dac7748cb2801b002c65c8001000e32c4002800d197603c40b3400d801a33040058cb9000e32c40088c7f001232d40a7800501a60e2c65981751d65003600280f91992002c65c80071962004463f8009196a053c00080b1015a034c0ba80710ed605ec6ad400b997e000416c8cc1059a0f0465e40098002001407a8cbd059e33041658cbb05a233441668cb901620024803876a8013001407a8cbd00020b3465c881b1fcd000e00082cf19820b2c65d82d119a20b3465c8f571b610006003800501a6004463f8001001e33140019031089e004c6668cb909a6078c7478cbe800700040088019000a03ec0048cc7196a003c6628007196231fc0068cb900061dac3c58e551fde17547ec885c8013001c658801108ae11540054003996a003465c80071962004463f814f0032001407d80150002003c66280d300e200240018cc31b86175416b8aa2801b3f9c0038cb1002231fc0a78019197a00140698ea10ed61ecc013800d1975009e3b987c3003232f400a8001001e331400280d31b4a36c42f48cd1080e333a00cc001015e001c658800501a6004463f80f901ea332465a8013029e406c65c401580020d0400a8cb90032113c666800f198a02bc0038cb1000a034c0088c7f0f5e134c81b4019800e32c4002801118fe332481880f9196a216465e4015868202bc0038cb1000a034c0088c7f1d6232dc0099031196a053c8808ea08027003c662801118fe113c2288ccd19a217d403e400f800e32c40028011089a116c22c8cc92062002e66880291999000600080071962004463f800b029e32fc1e18cb4801b07ec806400b8002001c658801118fe002c3b8800d0f4632d40d889bc801b0f0c65f400b800a034c008807718fd00060038cb1000a034c0088c7f198206f40008cbd01ea32d40a7804d0fd2000600280d3002231fc02e8007196233040de80011ce639fc72f800b19720d0c025800f2141002e0098007196233040de801118fe017400280d3000220ac3b580091986002c01a803b196e07fc00280bb016e02d40088c7f002a094c2ea80330fb20f6c6638dd51989002e0038cb1198206f40088c7f00ba0014069800110561dac0134009802231fc01e800c8003004c66080071962001405b8015010e0224000800b1976331c0048cb7040223dc661800d0ed639540258eb11971003600280d3002231fc00a800d015601c48188062801300240038cb11982006465c834322b61eb42f390a08033001400c8cb52062004463f800101a632fc1328ccf0d563a9200cc01118fe00240038cb1000a034c0a790fe802733040098cb9003200240008341000e32c4013876b0f164282013c01118fe096400240198682001c65881bd000a034c0088c7f00ba20ac3b58027003202ac6614027800a034c0088c7f00ba332481880f9196a2ac465e4019800e32c40de801118fe001406980b7016a00546348cbf06960d5400c8cb70076232a00cc1ff1d69004e003823f208d001e00280d3002231fc02e8015001a001c07a8cb500261f8c02280192022056412f8cbf199632e41a884d9198233140d982d92301006602280131caa001400380d3017a02ec0088c7f18d200641a0871d004e32e41848ec519760ca403082db05b2334466088a907761bcc35e84e1198901860138cb90026395400c83411d8a32ec00280070e3a011407a8cb501a6004463f805d1e62091465b800b04d220ac8c581af1df101160029029000d009e7b18019800e02840068015028a001400380f50022006466284d9004d006600987e3000a001c07a8cb501f23324069801118fe00542269061113210546688cc70baa176c6678c1d19760b4c3c081b5155607da009c00701421dac002800701ea32d407c8cc901a6004463f8ff51996136426b8cc5199a11340da8077008a051c16c8cbf038e3302003c007198a139466684d91996004463f8cbd003232e400280d304921e8440080131992113c2ba847d0902086c7c890430d5207846674013800e33142728ccd09b2332c0088c7f000a034c07b8cb502b206d403a4007997a006465c82cd000e1dac3f18e5500c20294123801308250186003876b0fc632f400c8cb9059a00440028e55002a332407d844d081e004c12283411c8e32fa003c01118fe00140698015001a001c05c8144800f))) (q (q (ReplayFast.packedGroup 6 0x481a02dc06900ca09fc30281f30f920f3c88b83a4804b05dc37c806b00ce24a4012894b07020dc41bc888f11fa016c46b84ff1b4e127c43884f51052150429f8397114e449448c84cd128500960bb806900ca049c24f828104f6009400b8ee51831049e4a5812702ed074e57781d2824f049c08b892900d20194447828104f613fc302820f06ae23f46d388690f8e481c09688d682ef252c00587771296002c0bb806900ca24a41da891f050209ec118836b0c0a24c447e8703039624621dac00b0042005c09783a383d60f42005c91f07020dc41bc888f11fa235c3819201124a2bdc2e0850f001505de0338065074607ac0bb435780d2019c823910906ae0e961cd8af9129d0e8e3bb806700ca143c01d888e86d315040bc41278a0a049c3aa41e3825a3e743788c1883a701a4033836903a6078a09ac135038221ca1cacff101d1056e09a8d25036a056a1b2c57300ce01941b281f309210d9622c83648247019c03281eb02450e4e29b8fda86cb424c2a588191cde3c5c207849709750d8632c8c48824f049c1254123824605da1adc32311150d5e035806900ce074c7e843558c1a1c0c0c4434f8cae3f121a5c59d11bd0cf62ce86070b790cb60f78710854f063c18b8fc3054e0ab218bc6f105aa0a541c9430180ae2aca07dc3ad254e03ea17ec6f72522475a07ec0fd076a461217dcb0d18a6483463142f9811a46aa175c52508d20fa216fc71d09e2397437882de85cf31446148c03259e2f8a170c4a509950b7e50e87ce85af30f462c8c5718a6429c61542d5895e12b401942c98e02197c38682bd1632062443787b50ec6039435642bd8e023212158c00f08d62af2154c2f51c250a9e21692a08547121436541bf837e20fa14fcd07192d00de03980370072000214dc2910fad0a5e15e81aa851728c46234289811e18c213cc4390c59097e12f8dd0826f0d6c09b4277800a188c6c64273982e13ec627416f8e9a0edc3a7416d82de05b2038c3f3096a01c2134c6eb0dde17ea133c7050a861d02131c41f09e9097e4df8e5c84bb0874115803284b3127c7fb4255a42a2b42129c5a7049b187c53b424b80b63502124cb071495002607b8008848f0b3480e42458df236b206bc0d7179500b6327867a803700b400d40238b72008a036c71900d9090e84e8d5684370dfc44440d586e2310a01bc03701a9082e38c85fe841311ac37e42078a6e3e82102c6511e4d080638a8caa83f7020c5a941f9893e30820fbc4a70ec906361f1850a8037006c0c641e38df626ba0f0c3db07ca132a02ac0551c29014e02983dd0809077617586431f0d074e374917683a304ac08f85b083970fcc27c8c3e838f197492241c58a06043c10541c38cae31220dec61f0e5906ee29f8e0c83731bc437492630a4e37a20dbc37101e106ce18981ef07a1058e56f816300ed06be33f90ec835b14f48048fba831340fc39141858a7a38020bfc117153105ee128904682f314f48c7400988ca00220a6c14d1fed05d632c8307243905be0b78c5d0cd6318a0b7c6610cca316a0b6cc6118ce197c63241679a9234a40a78ca282cb15a40c4416388ca492c7d680f70011058630e8a7682bf192c32382eb0d3d057642886ac82af199400c41078942424437c90a30a02154c50b8f431842041c81983dd16b613b42cb815d230e0ca491c8fee829b16446e28592820b13c408283308293015c2618ded025d04fe13d813785da094a088c3b30099043e24f8fc9098a015c202802f07c20f6c27584f103a6057c0a28f4720d9043619089ca82170e9c1948fc681f70eb4078c0f124c5030632881d0814f11e4522406189fe385a024c47105e2075408681a7011a06ac08380c10216012437d86f900c237e44dd80a71eea166407d816d1655029e3a4810d03aa043c0d3406180921cc4060810b021a06ac1788749034e11c40308fa707163c6a030c6df0df21cc437d86e30e920bc4238855307163c6c872842f2412142439984f101f2057c1e840498182042c3a4810d034e06ac0838181011a0e6c238865d0a82063c1c4916d02221cdc38c80490de636b424984cf1862166423a80f9090a0f4460f800f0ca204dc0308bb50e8621fc40883790a322bd2030c0a70c32018209ec3f31705018609d8bc90d5a214c42a881110d614640308722827718345e440a7814e1d0c43f888310221d8c35686050e5614645ce4137822e2f1c5d881370c0a1cac5c68139097a20146d4880f1a72146461b4137826e04e652f8b8c826f19bc09b8a7118260df41cb8aec826f045c5bf84bd101620144198da900e21b443a2411386260f42060c749021a069c0d580c1026e18141cd865d022504de08686f50c320442060c54101821cac08040c18e920754060810f831e3a0a060c06b00ce0434060810f14ba44e408840c1821a444408887490736150403580671296253c53d84f70181044e4a58daf129d04463a484711e163fc44e1410f9922142488840498b623d2402486b70d7203ea086c5390a7a45b2085c74903aa374c04681a7213a14e474141098d721cda07ec3b50ade07c207ac7130ac21a4c3a540f1879a0f2c1db874c81df2b24071cac107e62b0a06ec129023a16c206dc6612609031e1bd8338817b1c4c3a740b9834e013c0d240b580aa01440d440b18212480a057ced713860e32056c6792309) (ReplayFast.packedGroup 6 0x2ed41aa89e9018e083c09ec13d20a1105e40a8df686ab2e4427e80c9170505de1cb8e9110de1d8c33089b902ee0d5220ac6531891104e2d682448823197433286611666126459a43d98cee3f321e2c50104b1053629d849f214614040a6439584322b221b4ce0b13bd0bbe2a18ba0835b07cc84e81ad02f10aee1b4912884df327c64a412f825e2cc209dc001176a04ec5e341838e463a443818b3a804b1a2c34680d080030004012814b075a4a9c37c853b04de060c744426f875a158c62a875102120f3a100cacb03370e5c527416f8702058a0a5c1c30df214fc1ca40fb8e160e0c07d40f18e2e0dcc078411b97e21d3206bc49f081901ce9088bb2807f02ec177807f04fd00060128001007e4a2429f8715021d00fe1d6853f03de07947e48191253e37a41c886eb05121d32000c3ad254e08040004039830e0bfa01bc397159100061d692a7004a14fc37c87370002196c01b80390356047c09584c3098201a438a83ad254e498c3a686f30c72134c10b4039875a4a9c0f781e50e2a3e5c033856d01a100de1d692a70a7e1be439b8037222e03ac80590c720f204ac0c38c1907b21ba4347874c806f07bc0cd9079221500060008307222d0006012853f0df21cdc0a58653075a4a9c25881f303de079424387151f2e4b04269918501f6046c2b684d708660a240688391057e1a540c8826f04e2001401c8001190e32a46408ca7194a00fc04b400199c600dc03987730002341468187c301ad00e667d8cd31a5e34b46958c8d0072025a0a5c3ad05760adc88b81930721046e1e2816e81ff03fc08d843b0872339a08dcd75087e33a207fcceb1afe10f46bb407381fe00e4039814b0235088e191812d04463f5a18cc5031c350b8630689e509fe2e9a11ad0df1a3a2eda0f3cad11d0e2b2a05fc0bf0196079a0e6c1cd1d4d088e6e3812d0a7e1be411a8223256a0b82012c3ad254e0094100c383082100960f8802483070c640c141f1862a03f61d692a7248e080407e4183860a07c40c140258c5600941a188c2837306e4542852a86871c541c080fa804b0eb4954862b075a143c38a8f97230a15bc2b683ad254e0a9c1e79247004a034434a8004854f4a9c18983d8804b0eb495381d303de05bc14480d107221a5417789d10326188c6af8cf31b2234c46b78d670686009202dc55700b5002e00582a685c3002c170428980160a2217cc00b05f10b7e00582de85ab002c16a40fb801603ea17ec00b05f90156005805482df002c0b7425d80160972208c00b1529074600581d08013002c00441ad801606b2078c00b01e1058e0058162814b002c052404b8016012a058c00b0161103e00585b0881b002c30140dd80160372204c00b112901d6005807481fb002c07e44078016398a1fcc00b1d690fde0058a8c87d3002c4c343e780163e8a1f2c00b1be50f8e00591d687b3002c76643d7801618421e9c00b221d0bfe00582fe878f002c29643bd801623820f8c00b03e10ede0058a24876b002c51142178016085a0fbc00b03ed0e9600587d8821b002c086437b801615aa1b5c00b115d0c9600583248423002c108432b80160caa1b3c00b25410d9600592aa86bb002c7ba43178016374a182c00b1bf1089e005822681a3002c0684033801600ca178c00b09490a7e29e914b1fe2008a14bc3f313b1092e0348abc836f2f145c0809f036e2ea2123c6fb1fe1079e00580cd16c6079a0e9c7170265032630680c883970fcc0e586d10da620d42de41b788f236520c4d271234505ae27e80c882b70e6c7be413380160ecc0db41118e2e0442097cb370c1a2ce2091cb2317090406114830706f20cfc14180f582d60f4206fc00b0e26436407a874f0cba0bc48fc81e6819349c48f140b79e6e470205ac29124ee003a035c5390016063c0358fa902520c5a04fcb8f0aaa2eca035cfd70646063c05a8fc3013d01a600585b480cf0ef4348874c80cb026c14d405ba4c61b7c37483ad017a1d448cc929f0a6a148c295403b90b60242012ce6d048d0086005812912d5005e42288808017002c1c1800b216a002c0808541125201ac033870f09ea129c49285431f2e253a00ac60715c5002e05b800b0df214fc00a81f30e6e005c02d812d052e0cfa00bc37900b500560128307002a0de41b388a6802b048c447802500160c1c4538015078a005c0994015804a0c1c453800b00ce019400a8d1b053e005e0968366802b252c033806906ba23f43818025062a250c064848d12520bd40358065002a347c68c8c891a420b6406f84770ff22d940c440159252019c034835d11fa009418a8943019212341a18d5d08f22462005c94b004a048c03380650042005c005815b0a1e074c00a803b078a06448ba812e83a7048c447415b8246223c4a5800b03e6048c03380650042005c0998015022e04bc27b81d31936247c47e87031b4e38944348871124a201c3ca855302b60d92093c3d507ed048e02d837b0245016e01288d7060e0c12012c36b004a016c034806504fe0a04107894b00161be409384f7049640cc2c28258824f448409390a286d7252c02d80c9016e0dac00586f90a7e3c121b5c7772241009602d802506f244fc1e843578ec605de41f86ac80b705dc01290a3129605dc012853b00b613dc700405b804a05dc02d820f024f045c096877711ae0dc447e8da71c3e)) (q (ReplayFast.packedGroup 6 0x48c08b812b023e0744903840d041e0d9c20d806d007e00748f28a208247124c29f8d351832083c5bf801d013a0afc7ea828526322e6a00ec01d230610141d2806d211a19746138b9a82270c1c3068005115600048f68e1710d20bbc42082fb0b3e38b42498495173614e40c782ad13220cb421085690aca08347b883e506f61974142824f05e5043e005830700c2031c00280dd0c1a1bfc0898b8d0a761ddc38c8501021d044e12a860d0eee0e044f281191c4a17045cd40dd91560de44ea83231bc6087c11786fb01ba018e0589260802312a4206400b8016004403180ab8936294a031c0110002031c0c188711052219c6d488690fea002c03081130dfe02ac1cb8aad1582018c124847915e60bd41558f7b084242345628a8f232a373a055c063049202ac091857d09fe382c4d841238a82150c7de8a4880c7140403141138246044c092c8e3072e4522091c06309ee044e0898397158203245614113948e032452240ef83ea044a008c0c700c200440778b8d06461bfc7ce820f1d0e36dc20f8bb881df03bc27e89cf13c903be37f818916fd02ae0538a4a8023031c37f80610022273c24383231bc60de410789d51b6e045c09686d7119e143c5758d8502462dca008c0c700220182031c1f30a7a1bfc15d8599073611d474482f515e500466a283231bc60de410f820f13aa2b643bb81ad00423a1c096865d04da13dc036826e80170004063818310de1d8c4348841105e219c03086ff027a03bc37c853f0016251c0088063177e167c827909f07de083c5bf848703c62b3c18e875b0926132c092812b023e02ac38c840d06ce106c10b842114063dc40c7842b050a0e44196837a81570004311869723ba09e46cf406385de2ee4743820f1609004629f86f90e6e00443298acf177e0c742cf904f0eb60fbc2498062801703bc29f8061018e1bfc05584f702ee04d4005849f098a0fbc827927b174904d629f81eb024a0e7c0d584c9094602a604e840480170a4432984f70a7e224424f8fc9098a04ac08f800b049601a405440ab81de031c0308001030621bc3b1813d01560bbc0bb88711052219c6d4886f0ec60a6434281e71c1604d20f3c86f0ec621a4420882f0cc2427c06d85a31c0e1ab209ac6ff127e24f45d28b7d159a278c2a2809108f2133470e831d0cd22bcc09a8e3c82ef03bc0bb80c6802300441114177860e3a241cd8501057502ae077853f018e0184000818310de1d8c09e88690f8e0a6437f862302ee060c43787630dfe459411a869723d236bc356839d01ca382c17b87c10f7e1dbc3bc80ab13de32bc0238cf482ef0c1c3428dff219a083c115821d03ce414490382f124b903be00080c7030621a403080ef128e2e340bb84f723da05e415d855f0ab60e6c17f8e8882ef2e3409c8fdc81df0004063818310ce36a4437876310d2018416a80ef118607ac0bb82ef12d22a4a0bbc8c30c460c1c1c083c91a8e0e6c89491ad0aee2e8a077c0c700c200040c1886910de1d8c4338da905aa04f41ad82ef10d221bc3b188671b520b54183868501de0e041d140ef81de2e2c5c292cd16e503be4208fdd0192430407789d91236245c4dc80db0b460c7409a82cb02ed0bbe6f882ee86b70004311830706b6459434b8da11b1e0e04287435ba19a083c743826e85ab1bfc84e853d03e625a416a8e8905ea47a4579866508ea166427b826f05de2e2c8608fdc85ab07cc4b4909d073646b415d84f704de0bbc5c580c916f909be5c480c916f504f659b88fb11fe10448f48daf0cde01ae35682cf01ca2c22030c06b16620184063413b870206b2030c9350dfe0184526839715920c8c1bc8ffb1bc627544ef822f043e045c0968b8704de389470b8b95027a14e40c782d51f8101861838005176204ec70b835b08262e840308368882714fc27b83070eee1c64087435b84de32841c0877685df194c148849909660bba09dc6ff10ce04ec6d48baf0cc23fcc973839b0a820d6a035cb311762031c000818300d62b244338da910de1d8c37f8397149a04ec5d786611fe64b9c357839b0a820bd41adce891742309c4c88b94827724d43298291096604ec5d6835589320bbe345868d06f6144c068413b90ce36a4437876323be47dc2a084750fe6465c1778b9480d701ac1978b8680d70004063818316622ec409d813d0a8201ac5d780e903e625a209ec32310ce36a4708839b06b6239c5ca406b86463fec4ef89350dfe01ac5ca8f771c4a2e8408b8a39232e30947eb413b8002031c0c188671b5221bc3b18b31176224cc49786ff053204f45d6813b175e19847f992e70d5e2bf4356413b852204ec24c42c98cba27ca09ec32310ce36a44348841235a404c1cd8f8d175d04ee32e89f31f15031e0008bb50276031c5698bc71676060c434882f05922ef4438882910ce0e5c52b831d0e06254c09e8b910a7e0d541078307219a2f0c5c1859f209e1d6c1f78493098a306427b8125023e04ac0e882450e3214041b38bab0836133410b85411f7a280a1aacbc70daa414484f811707de2f0c26586f108250b261cb8a571bee083c1648307219a2f0a09ec39714ae04f41078307219a2f0c5c183f3209d031e0008bb516762f1c09d8183018e0d545de83230e06105c6db841f8b36091220bc32310290d561918869105e105a063c00117222f1c1918b3b0e06) (ReplayFast.packedGroup 6 0xc2c372820d0d92120c057412f8cae04ba06ec04f0c0a0c2c06e412382460b1a097c30b045a312c47440dd8cae2b7c0f889f88157013c07480dd19f202ac56584b90c12195456440dd81d204bc27b804f0e3e058c06e84fd027604ca0b1c04f01d214f48e782010c124c1a097c04f025e33e40558acb0c122b2432a830c825f013c097819b072e097a097c0e90a7a008c8e7930681bb2e243058b8c809f013c06e853f0df200fc38f91251fda002a06ec0e9007e013c38f80dd001622ac06b4105a52e3efc2a0812e81bb1c7c455810501d2013c29d86f911561cdc0b184f701ba1b140c2416381d2008c52683970729035e2d28719093e14040fc825907fa0bf203ec85f147d018e37c80d6809f013c006804f25da4c0c02781630462058c02785a50dee22ac30292c925963f5c191807d00c5058e4128163009e169437b871f0c0a060427b812503e614f40c2817908c6122c4fd80f901da0a940d383890e32079c379418182c6060407481f303c60e5c5668ad303062b3a0f1ca5314a2295c0c1c661119a0e6c9564181809e181496483ef01d206041cb8ad31c2e21a440385c1228e2b120c0ca571c2e21a440385c1228e29220b7d14715f5058e027871f115604161eb823a81bb03a41528179030a0ea41d5835c809f00040b781630df6037438c803f0e3e22ac302800b0cae0c8c114830b19fa3f5c163828f009e011c058806304fe17bc2f681050d9a3a54287416382de058c5c88ad313d22ed401f8b3b0e06046427e872503da21a42dd88071ea1058e0b780dd02c61c7c46184f7007e22ac302800b0cae0c2c36486cf0d021a0c24280d10abe05e20b1c0dd007e1c7c00586571156181456f816303d2093c0f2893682df037401f871f001622ac302816e81bb037436e82ad03060ab4155803f0e3e008c0058ac90d460ea41d5803f0046385c43387cb10d220441cd8a7b0a82233432e87190e3e181434392b9063a08fc43985fd04d217ec098841d0dda1b846e890770a1e060490f8f4305ce08440f142ad807e1c7c472800a830710940c142ab807e1c7c0058315054b0f3c0f980e884df0ff41b5425f8c16294a099d16313c9048e04e892c807f00fc38b88ab0265015e2ae8594807f015c12f8123160200fc055d2b7159d015e055860b00ae097c09188ab007e089c5db8bbd04de0ffc1fe8b7b06560a945cb928f174614041b585ab20d902ae12f81230c0a02ac2d38a77249902ae12f80ab0d2e015c09188ab05562efc5e3866b055a0ffc1fe8b7f06560a945cd8b6f08460dc46c142ad80ae09be24f8123115609ba155c0ab04be2ee2152c6f7140216ac1db426f9832047c09583e7250102ae12f803f024501ee1cb8a6c80af097c091803f00ae01ec305812316022b2a03dc12304be015c5808ace80af015c091825f007e01ec30583970155043e32c84b88157293c1b883070eed01ee02b807b09ee043a03dc25f0246089c03d8057007e0ccc1cb80ab13ca1c04302872510d2219c4208da904de305460682798652404a137c7010e4a219c6d488691082201c08c8f5103da0fbc10785d30b9e19643778aa920262a82055c6f701562a6c29a8fec84ab281c5fd84ff13e9050e56e8acd08462bea055cb171812317c61792051425015e091822700f6097c01f86970e3e22ac28788c304aa1bb42d4814307ce09e424380ab15ce015a055c60b22ce2e8c5bd84791b39015e30280570ba6196405540578e3e230c287869700ae27945c68acf178e2efc08c91dd1a210956091825f007e181453b8255046205f212ac1230c0a29dc12f803f15ce05f2113c71d0dee22ac302865122fe081412a926506520fe203dc25f024601ec1168231007e05f6055860b040101ee0a083770246097c01f871d0dee22ac30282270a12092c2e792cb02fa01ec79c832b07b60b7a113c123044e1964074422786ee050409186050b9a299c12f803f0496142427b839b0dee4454113860b22ce23345de4227978e233453d828b0a862e6a01fc71d0dee22ac30285a504a24914886820b083a22c4113826f04f2194401f869c84f308cc1108032807f0b949648059007d09be4558605163a49941198032844f181438e8251221a107492288ab06ee22342048bdf046645fa0f6c72510d2201c3e386db066d05f628481ed02f90156113860514de1bdc45585cb0dda1b9c02a425f8e3e08ec09142558dee169c45841438e3a050a127c39b07820a944664227915618142e985cd07fe0f9a086c2270b520432014c8eb062d002656f8077001200a2125c5a904bd092618a840a846b0e5c58d422b8b6e22c2091c12304470e9c514421d80120f4210bc49f09e90596253816483d319743408683119a0c14068839b248d078e45586050d9a078c18281e90b29083639886ce83eb14fc37681d1098d079e37684dd0bf1078e39a858b0d8d060e66c8ac282ef0004569413d8dfe150c6f741358e6a1b2202ac0550995016602c92c4825f108410341238e3e007400241138db211c4876410f86e206b2078c5c11729031e128820a80db047c0194061876603c200ec3a706e248c2005c00b00c2001406e82550c1a4934005812f00c2031c00280dd04aa043c3068113171a0c1c00282ef1c160bec2cf86f90c1a2e9c00288ab0c0a00044f282e11b7238b44348867092620bc3e388411b52)))) (q (q (q (ReplayFast.packedGroup 6 0xacc0f9828304361c0c39088691022201c29e801100360b8c136839703e614f45288969150229940bf8a7484db2b34139826d12d205fc57042e381720e5c15ccafb15ba2bb40bf8acc80370acc53f801100350ace37b865109710a5e29f801304d22aea13eca8914c229f4920813d155105960b28bd68347068c15983ce82e730e48a38c1481732a845308a7102fe29f200dc0e903e614f400d818f0b92422c05c900b1da21ddc0b98184826f024409b8a5884f70c9c534416f82de2bb2139caed12d22bc20bfd2cf02fe424a136cafb12d22bfa135c96915a50246437876310d21fd404840a38b4e030432886f70476445433c86471bfa0eb4051426795aa451c56b40ad875a02b2123d25f158d090617d86ac846f0eb432885a7251244f41e742298e320f8a048c84d01221084114406f89f201ba114c65d1289087e5c884fd13d1086e302917f008d08164fe842313d5080e23284630ea107de5f28c2b0846314a0f1c6910d1e03420dbd14717a906763028205008d00ee01d8e1c82cb451c5e8415583423452051c42f17b2028a09fc0750c9104de8a38a5a82532f045c084231739047670386ae822327b44fb81cb141104367f78ef70c8d04064ed829713bd03d66c68d4702a2349a077c18f0a7212b4216853080632e2c33580311815032619283ec817f386428740b193a23bd41c740a38d1e1d42037c4fd141101361398a1a8063099c5fb8a8f17dd00860b282e703ed00461bc89d50022376c13580f480230de400880311f760ebc1d88777035a42744b9811d06422b9c37d84b9021a0c1415c802101de287406885b30ab60bbc8cb4031802200c4088804d06de08ea026c379002225cc018811715ce083c38e8a7306da013498e87fb1186067412380b0809b00c4008871d263a004438e8031009a0de4539836d0a1e02fc008871d064201bc4b98ae706f21bec3fd831506b6087c0aa8137014502fe008871d009a0e6c302801106da0de4539850f11860c8438e86fb00622b9c107897300421fec1ad84a91e7a439c0eb819d0322461c298854104da0bb443d90030e0a2eea058c91d126a248c589894080630044580801112e6045c1bc8a7306da00c4058872f0c3213dc4a3891d127624d403889228163230c4a68947123a24d406489228063004419083790df6008450e85b303c5004600883791f761ddc84e86fb060a02fc1bc80110eee3eec17181ad0a12427401080ef006200bc25480d11c4e05142ad8419225900c61bc80110eee3eec17181ad0a12413484e802101de00bc25480d1028a156c20c919709ea101c3738401144100461bc8011016208dc01840b1869e09040ce89d480633514008821b00220de401082291ffa0c1c0808031005e12a445a86eb027d00469768379002202c41e889d501d2067412340b1802235141bc83231ff60cec19c811d025a04a407480690162230c28781b6816304a437d870f05e61bcc0c88203016104fe09f827b04fa17a43114011862a35147c1832f06460042136cb93170a2e848fa8b7680230de419d8129023a3fec37d802104da004488d88c30a1e09da1afc76917090d6e19087fb0c2e09440aa42df8d2e0b7a0aac15506bd0bee59b82fb16510cfe1858d8885bf0b846c741ff9e0e235427940a38e3a0d8c0ff82df0162096c79e80a313590c1629e8f25060a465a195c59916ce164a192ca03005e10d2182c55f0ab60c120b1ceab08ca058a0dbc401036d057e877815e861b1c1c0ae40bf83aa02fa0b3c2e102cd06de0058487036d0c2e5e28b8108f22ea217fc53f08010026004824085f711e459742e788560342170c2e705c10bde6c48d7b087e33b209fc619027d000e001864885e70df41e842f19a9a32b40a78d308013429400442ef8cb63a52176c001172208645c191f5173d0b9e8b382e6827f04fc1e5415d8cc20572173d1dd178d0b868df8bc280e3181c2ce807085ab0cac8364107820e0f12165c4a105020f7429842ad83ea4a020dac4790122387426686b3163e0b440da8e4c8557195c047808b1bf60b0a152c6590c690a0e29e91ce850312845e984d484ff271427c89c884fb143c19842698256047c1f3422f801a08b432c822e84cf2d145a48b5104ce2d0a12fc6f7021d096633085a3236e4a5c52086ac849719ac5bd423f80022e42036c659045a14fc0098abb0ea616a4095806c8463083c117c2c1058e3694333421d8b4a092a0e5c4f90395006e017801a843300045da402786ea009a106c4ef078d071638781c481c303847e5418d8e1e06320fcd2a707a5002e38f800a81bb00bc20d80dc83db0efc50280bc83d30eb408d41e78f9a3fca0f1c68501d1060e4cd8f81132906061d680bc82fb10847df41639e5a3e647554103820614ba099c495212d02ae18a828305021a6417683ca804302ac117821f004103762548330815f2d8427c8b5081570ce419f81290649008601083250675013e09a83cb043a1b3a023c04f008e02ac38f92ed0009011e0558219009e02ac074803f0c0a195c67e822906163694163827f04fa0dfc02340ab807e1c7c05580af00160d8406e41238aa6053206ec0af009e05f2057c04f015e2b2c3048ac923b602aa057c0ab0df214fc8928162815700fc38f8605015602bc005822d060e196409140af8156037432b804f0c0a14f48e780010972) (ReplayFast.packedGroup 6 0x195c048802911ca00b430b80310736492c49b80b7818a09c437280b680633a444338da90dfe1c7c4618daf006206241258b7c818b195c9258937071e09c40c991c08053239401685b9006a0aac1878e89018a087c14f83ab07521b9410880771f12465c30b8028818b0c3c744839b0cae36bc32e8f890546120c1bd407b8cae0a44259402d8b7200d4155802d00f502be5a0816b16a101ee472871f1186143c32b830f160a0a4414d84b311d209c47d68c751e6d00b607288e50cae0c3c29e81f31d12452c37186df0dc200b403d8a83013628b203dc53d01fa034479781cd03aa48241314035806a03a401a88e500f6087c011407b862a3a241cd8035057613dc011403581ca239418a864f0e3e16e40628e9110d2201c01a88c3012202bc03d839702020d7c5239295149100d674482c9006903162dc80c4806b193c25c86e11d121924151838b006902be74888671b521c7c8a48ac5015e2b1a082c001170503f632780cb05d204fa072c64f0c2e0f6206fcb0b15e2072c57040d7862a185c5f040938b72024a010c02b0041033e29b8280818b12dc0bb40c1872e004456940b98716422a059cf8512b500e614880b5072218bc2358038804b194c1488abd1c6a009400140af984e48ec09e40a58cba18ba051c2850209024e1f9823e8123063c8dd91150a821b947dc912880f72da43908869105e201c048831f1fba01ec574409195ea451c2a4408f8dda09a460c405786e20e9c7be403583e614f4862400780ae0c1c003803525a60dc4003405780ae001a03ec2650795015e1d38e8c806b001c2d3803501820ff468583ff05a900d615985a701821944003871f163a0dc4086805709ee230c0a08c2d136e129c01a82eb22da251202bc65117da169c0038d0b03a62c74060805702be0334159871f021a01f4050809d1fd2100c4a283df1d0620c203ec0c1000e342c0e98bed00ae0acc1f780110436035c393405b82ea0c1c11781eb018a06ea009ce0b1381001e009836100fa03a403e80131c16476c00380110436016c94d818b014a048a02dc1f300b501f600986511891004e04780130dee196408d4013800e01f438f898d000e004c03e8091011e037c04986590022086c393886910de219c438880710821d8c6d48829014602bc9749297236e198417a82cf03820c4435682c10742039422782850faa3efc05989010846240a057cb6116a22afc5a0891512262d6494a81b481472b344848b4b12162cf43fb8b5516ba48040da4093969a2dac59f8b5f16e24b0c5ab40918e3e023c18780fd0475023e00980e900fb1bdc29e8fed00260a0c008807d03e602e4091407d80260a0c0f980070022086c02dc07d00b60e5c5668969157d016e51e89691485004e31380130022001c159871f17da01f4328821b0dee0eb439b898d0e4e21bc3b182370482065432e91928027004400380c107de0acc02b871f17da01f410d80131d22263406b4013815e2d845a080910e4d001e02d86591892016c32c86f702360494351821b0e06001c02d80cf01461c8c43387cb0cb2004438f800d02ea4704142808f051e027404980130dda1bbc2d483e7076a062c1cd8155022a04c41a3831d159a452471482bd1635024e32c91c1012605d4142800d04361c0c3918869100e1fd414c83ef026e0af409d8445088e108c23c8c1a827724e44338da910de1d8c4ac8be717ba2f3427c8258826f0fbc32c91c101262a4c09b81b7179d04de351844724fa2e92092c05b0cb21bdc08d800700b6033c05186590dee1cdc32c871f0476470404e809302ea023c183800d04361c0c39188670f960a6400881a1033e06640d183d107360e1c1c08255024a004c37683e7022a04c41a3831d159a38a4592412584aa1c0c39188670f9621a440387f50e3e0fbc0b7816502e60c7495c8445088e1d9c8948daf06920b6c0448475037e0a2c28789f082371cdc18391c1033e445a06fc6590a722a0c0c783eb00260c04165840307be0832067c62700b5028e152805b800e03a468586510dee016c39b8237075a07bc0f2819503c6464a02dc05704361c0c38f80110146001c39180c107de169c6858651163a057c0678003052a016c09280d790d2201c06b80df072e04dc13d40df872e09f206bc869100e2864133809102dd016e29f83ff07fa0dac01984c303162b6a02bc6510c69006e67f826e800f097c00d84f7000e05e42b1818508c607cc1d682a7222d001e00d84f702f206142318a7f03e60a0c29e821b0dee04ec195848b1d1203b41cd908b05760e2c10f83c50b8a001c52b401b84be086c381872110de1d8c14182b303e6427400d805700b50296095909d03e614f437b9289222e09d41958149014902e694d9289075a445c0c58381060609d451392c90b9e1b9c08d40578a7a157402b80df02c5016e02d801b0566086c381872110d2204440382830022035c1ac81f30a7a0e5c05c412383e614f40d283ad222e061c15385610406465a06bc1f31022201c29e83590571016e02d801b856607cc00d80d7096e0acc0f9801b01ae086c4b4861481af086c008826b1599006e091801b0566427410d87030e4221a442082830022050c98780110506086c381872110d22104159909d0036048c0a1839714c229f45508423246a035c54d414382862c94566923501ae2c5a091c1230037)) (q (ReplayFast.packedGroup 6 0xc645d986ff007e1c8c4348867108236a4020866d01462eba039cb9500e615040528b3106322ecc0528b310432009401f866f0cc204fa039c0a51662086401280f11766308c0b98ba100e601d409e41738a0205e209fc041175d03c605283191661029605285410682002c5d980651742141c0bc40a58682002c5d980a5174205cc0528ba10682002c5d980f107360e0c7dd40f1970e02945d0853d03e6004456482191c2221fc3e38811027e045c9038397041e29345828baf16f204cc078413fa23206946da8b94814b0d040058bb3004a01d405281a3027e2e1a052c2190e0e00445648025223a15f41cb839b104229346d492e70e7a02945d741a389f60fc44ef40658a822644032412f8c3a04ba0d0c5a12131067e1118022832b1c048ce4175860e05d4116897a82cb0fd40b2404f8dea1cdc31083150706013a0abc33d105e214c4168da90cca46b40ab91df15fa1aba0c4c60b004905fe1cb817d802227020b9c53b038905c6020802282df352c6538cf103be34b20b5c2051429034622980d082871cdc372838c8247195437b861d062a048a090c661023904560a182c282270a341d4839081bf010456640c78cc244da035c06b02de29a4004830707061864063861f17ea31040a440c780d618641c1816f14d200241fa872d02921b9c1268bf480d72ff403580c700462fd2063cbfd02de0494534406b97fa05bc5348cd504462fe401f834112be258c5fd80c717fe3a4408a866110de19bc06f876300d5031e0b78a6912ca43b41d981130e2e0ca409081e9018e0fda0a4cbf717fe257c4b18bfb0cca181c0b78a6902d62ff401180df23e22ad49168149038221bc166835682df004476e416b97ee181c3328705189a0e0c183839b002a083c08e90cd17f103866cb8cf5087a366a068c87501c21ef2021c47101a100e644f8043087e00e20b2c6971b1d058e142817c82bb0eb4187807715be11941bd89c301da0a6a001c6531f1e0a443778002823b3fcc44187632366322c08e815c82bf1c7402b8041145505564eb8a0d14164acc50840cd819a12248a58b6282a72b2c3038ac882a30b8439e41498e020d2c386409780222b42024c31701160122025c0e900830e9c1b88fbb06e20e9c1e68371003a088c1d3802725a2010402582270009012e24383cb04c20cfa020c223090e00fc1b892d123ce064c1d3804b1ae633ac6c4825b04c235540208d68809700fc1948371074e07ac7e7866d0526479c0f782f925a2064c0c8804b003a088c66a8027012e22a4836850f065207ac3368027074e088c00e83710096479c0c8819325a20a4c0f782f91f9e00fc04b846f030e0a2431d81952372430a04bc945012e11cc27084d904ee0a74467409789ca0f2c1308d8119da343404b8d7c809719b4194886303a6088c104863d06e20a4c8f383a70c4a0f341e583bd0626012c1b883a707960f348f38341032a4b4439b826118f631dc6398c7118f21a9416e845d1d5e1cec33940138e3e004a0a1c38b034d004e0099148827308c400a413183e64ab2012c139178a00440988025001504c60088acf0dee050c09884b8828700445678149028608b407441498c4e49320a1c139000e2f1209cc3f113ca12745d3814325b62ec407d8bc700222b3c0138b37027e2e3409c8aa51ea220146d48a8f1c224b745cd414380222b3c09b924c827f14fc0e2413b8e1e06f209bc39b189904c632c924c804b00045e38acf0dfe0e5c01f872314a621a443388411b5200745dc802504f22efa012c9470049049e82a8bba824b08b4003400987060022055c8650c4231140b880aa801318840044123809e1cda08dc70703ce0d1208ac04725d104265568215145d013611c8225006500a6014804c818f07b44b7405980461c6c0118617022a046c02c849f183204ac06386f907d1016601182510c2e04542fd86170046094408a8a350a7e1be42dc8ee70212016208dc023002216e411e80d6822b1bbc43186ed0a7e074426583ef03ea13dc2cd8d58822305440a98c92821b193c3644035875a00d2080c0470e4503f687392228127000410c8093170502ee05d8f2281e711c476a40df807e36ba06cc1f705ad03162548a2109ea11a42b840b79fca383c84940a184ba0afa03ac47916f101a62be900123bd019610c8543172900961948f8f00ea3f0c1dc8069004a0c24032409d8c0e215c83140698b66062c034825d013a0282057c607200a19944cc8837105a20bc16c8da910a6477c35686af0a8e20fa048d2b115a1009e19483a7004d01ee29f812b0602306203ac32907763e3a009c01309fe2b1a037c71f229100e606c812680470044011402980de4aea011c023008e22ac302803900522b7c03d807503ca0eac49b40398052008c023860901ca080201ac039053500c613f84fd09fe2b92016c4b306f500a62dc800a804716e400581f10052052c01481c3062a3a2484e80290df214fc7f8802307560ea427b817906ba0612014c02911ca00b401a8657061e1c7c461850f0062037c08880af0e060c74390886f10ce1f2c048839b068e04c405b800900ee23a41e180f305e102de4728657016e06cc1388a82816f1c7c2878657061e07fc7c4865d0b7e2f0a048c657061e492c49b9247016e23a2018c02911ca1c7c46180350cae0c3c018800911d2093c9234031806a) (ReplayFast.packedGroup 6 0x35e4017809e800b015c00f805b003e006c29f8005034a079400c87190352026c705849f053a01ec60c807f214603dc06980570152460c02981e1028a085c74188d51f1202b4005830b0089007e00d853f000a06a400f81a48033006c29f80050352069400c801f8786312415b83908033015c02d841501ee034c06840058386127c00290f7023e03dc00d807b1c1614fc0698057065a083400c836500663bd41d5909d1466218a00cc49f21ee0fbc705811f00560ff41ed83310dd61c6405880c309e6156c00c4005838614fc37c8faf0a02047c07b849f003601ec0698057003e0c2c002836500660e6c455899f1356244418689a4800b03dc280801f0616121c261853f1c16006c24f807b023e034c02b802b004200e434b803d02da367c002865900a900e60158719081e106c0644021865a044c010401f8a02034c27b812d1c160a64023872710de21c43b18829003e27045638acd004a0e6492f917b0d5a198c2c180c705a207640ed88f511f220aa00fc501090e00e4261812d023e127c00d807b1c1614fc02b86f9019e007a01cc04709ee015c39388690f8e130c015802f0cb2047c08b80f7093e006c03d8297011e172c107803d066e0c6c031402f8046003a00fc02306ca00cc21a808b012a1cdc1e1865901fe255a00dc53f01e6006c046801f0256047c20780d300ae0914046812b023e103c38c8e0b13a2063c0c3836701ba106c28084c30189006e01784150386007c0c881970256382c02b89d1011a034c14c8697003600f407080391e3a08bc0028d8f1a4e33b46b58d471af60bdc6c4805f03620b4404c4039805e10540e1801f0322382c02b89d101a600e201ec06d0c4500e634b81670159006e01781c3003e0644705805713a2130c00d8623000a03d4056401b803e130c0cb811f1c16015c4e8808d0cb208741fe801b009a0a3c162402f882a070c00f8191032e047c0958e0b00ae274404680d3060e382401785730a020f14083818502f23a245ad838908ea37642a080b900c609c4002816f01760554011816a805f015c00f81971c120c1c20a81c30322047c04680d3005e028415f825704e2082c002803907de006201cc6971c1600e2017c01f060e06447ae401fa146052c24f8c1901b20f841ed801f005e428c705805713a2034c06d8719042e073c1228389031e15c4741803d1bd60c1c03e40dba146036429f849f18320ff41f7927900ae034c00c407f9d2e01fc07381aa8033003c012800b1792049c18580191775036620a853f093e1be406c8fed01510366183818b011a036412e82c681b314fc0d581d701a649e4851814b031e127c60c83ef053a13dc02b8659080a48ac15f828500162ea418580d90b06208c3fa884101b62fac63284411875036e5e080db0b3e18cc61b842317d103de29f80f39a2a0712019c03306ce30d2068c1c301a103861e281c3090d02a60548c1881a70d84000403985c2353c01c8cf481a3001431182de81770bc408880ba8087072402140c386f60e3a05dcc8d02b2345a05cc2c701720afa02ec6070049014e250839300a614c201ec0c3081e03ca01cc4b1078a365c056803d1b3e00e421f8d9917022ddc2bc84ff1b46134c6d0403d9b2e042c24f84b1015a02ec24389ff01a20474657803d01a6122478388d5080e11246cc8d9b040e3c5c1ea81290fca1f441fd85b9004601747e88d8f06a617f2069cd97093e034c07c80ed01ee04d467a8d4f09961314041814f1a66363c26b84d91de63a646d18d9906a6364c22c8f171ac239bc83440d1890e042c068862513fe02ec6cb849f09123c1c46a8407089236646d18d9b1e2e0f543f287ef084e10a407085151a6e065c60c40d181f2043202ec9ff1b2e042c24f8c7d0d4602b408e8caf00ba04cc07c80ed01ee04d46b88cf51a9e132c2628083029e34cc6c784db09b23bcc1a8834d01fa36646c980d11b3504ce00789ff0176042c24f8c7d09123c1c46a8407089236646cd82071e2e04a43f580231c760d0411590c31fa2363c27b816906a20d4c2cd8d931ac2456c531411d9bb23062085c50f11863682078c03f0e4502b607889e30216003c2d380ad004a00444e081610425042e08580f113c604740b889e6823b02b40048024815b05f4056811d004e274a08ec11d01f627a208ec34101e2278c1c1861913c205fc4d8865302ea0c1c09c800e81e303c408e8011138205d4109411d81e21894000800f13d2042c30c8009189a2784170802507361c14303811c8217004410989c081e305f4056c9e7072e26c4056800f019b015c01140ad93ce0e5c09289b0814b02b407440778c3a092203ac495215628da039c627001d01965439294806f00fc748400f801e29340088036801f01cc00780091765003e039830f0cae24d410c800f175e011c7488869102231245c380750dca01dc2a0806517423a248cb83a90756084203bc8671b52086471088e70736222c5ca407580e6195c6248b87222a01d45ca813316f101d625c80651741003e18790cd053601d437286ef001e2af432e867d014a01dc302827102b636ba052c0ed019a101a03ac30f0536433403c8f8f1f86057413881931ffd01ce0528b3100e6009c5d9407380e62e1c0528b3100222b2410c86ff00ea2e5490089df01470dcc0854075814a33745984073814a2cc410c802500e6))) (q (q (ReplayFast.packedGroup 6 0x195c8dd802f8aa615942b38569031e14e4089832d07c9001e00081250002001c38a83ad254e498c3a6803901d2019c11b81ef008500661c1801880532b1c92f857c803700fc07887011d2200a402b801b06b200bc54f8011046900be014801b06b200fc39384f71d2200bc02b88d3055900be014801b06b200fc74880c0803700bc02b803f1d22006c01880290b4a4a02018c02f007e03c43808e91177900be02b802e805303c4380804b00520504018804900220ecc0bd8061008a0e5c45f404980960122018c04b007e1c9c748871f01aa2282014c04b007e1c9c748871f00520044018839701aa26ca025c03f1d2215fc393821f007e1c9c27b83730359006e007801b14ad012601f87271d222032022c03f00de1c9a006c00d015d00f692f8ace80730eb4098402b805600e40928001173d00e65cf80fb173900de41188530b02075c35882f5222d00ae937802a805f15fc025402b80222b12010c00d02ad007e1488354801b007c0108039007a011c006804523fe241a006c01f007a011c015800d0042008c0248037005e268201ec01f02e200e4007402b807200ac01e8044805f06bc0174045803e008401b803f001a00e44cb81af00a500f6107801f0042003406b802e801b003400f8021007226540118037134e02040e940398022003401c88ef003e04944624039807a007c30e80771606049401c8055008e00fc0ce80e51b76370c4b08939162a011202ac077003e049401c8b030c3a02240418087184a33840ee8cf0801b007c010805501e21a8c005801f00420154391860b1272004446c800d12a1015600f870112721bfc38186d3007a0214044808700aa241448a8181075a15048c2851f0cba1a2402392f91215015602a801e807b007c02d8023007a0084040805f132a243437b870300da4894031898b1272001c30985a50e4a088411985cb09f208a41fe897080db007c328810080c7007c02d803d00be2434381802103121c8a02fc01f0042017c0ca893880bf007c02d803d0102129c38c805f001a001c2d2823305fa03bc2ac405f8016007a02dc021003e00fc39180558e02007449c40538e461c0449c402f8e1a24e2015c02f003d008643488410056014c02a8021007b004404080850112020c0438539031e0e1439b8c6b237600f43728c6f18da11a4077888b104e0dec15a8a82804321a4408801f010a022402d8223004600844bc405b90d22044420801f00b6067c042808712f2264c4aa8db30dae423a02dc64f1891015600f899502e2060a029c01f004a049400f871f009b0a0c052823a8073001c00f4035850604ba015c869003e00e4011804d00a600ac01a862710220154960897c80ab02140448f6d01a625b201ac299125602044c983ad006a0a441c88199028500ae434804d00a6007c01188671b521fd4044808300aa241c4c989970e060a4402d839b005626147bd895480b71cfc8d6865d0c3624e202ac01f024a0132029c01f0046210404480871f7e18cc8fd83110dae24e432e8c99132e196437b8811010a022428e91151305013600f802310d221040448087009a3efc8fd8311127219740298c99132d014e00f8007041e004442083110cba021c8fd893901123efc0298c9911a1014e42083110fea1eec0448083010e0abc354839708862372026c01f0046013445e892b0dee014c45c88ad0112021443488111eda22cc3fa8f851ff222ea029c6f710d21fd44568f85244a22ea026c3970022236201cc869108200e47c0804d072e004406f404d90d2210401c8f8110220214044804d008233744be8f6d000a25b2026c01f02e2230201cc01110d2013402980df10d2013437b881100820e5c49588c100aa2624912803880ab01043fa80b280a7210400f8087057a0c440e38938809b21040208993009a0c446198996809b007c04480871efe00da024d09f1fd63e0201cc085011225f47b6851b12da150402b814c806734ec6b240219eda259a00fc01f004200441c2877e8043007c0408021007200cc4ce84bf0dc20ac4016c653052200b2019c03900420e6c00f853d03e6022404383ad07560e9c1d489a9121e1c1c8da89a3224a195c18786e5022a084404d87c900921b2a010c021003e3a241838032805712fc3728f8e803f007c015804d00aa22741a1801f005601340108089010a007c015804d1302014c4ba8f6d102e22144d4805b00aa2274051890f0e0e1cf432e8a8f073607ac019862f126e267480789a280b7007c015804d130215042a18f971351015600f802b009a260400888f300aa014c4ba4055823213ec7d84053802200ac00f804d11e60014019404d80220fc4493804d1d3e140c490404d91b202240428f6d1026202494a80ac8057007c4c789771d3e13dc008850307e22b1c035889702323ec200fc01f00550116044808319de337a015c045133a004429c898f2582021404480e9031e044c196802b1346449408186e518de281423483e4805726a4015895c808b0044479808101de063c1cb88c905222c147e181fb00a20d9a01ec18f0a72020404280890106021c39b91bb0dca31b46378c6b08d2030c88380eb01da1b2a01cc01111e600ce1cb88c88057022404180871f6e3dea010c01111e5007e37a8011070a445200dc0230532012a00cc14714d6088c121814b024602fc2008e9f1186) (ReplayFast.packedGroup 5 0x3c0af800b00ba001401280011d3e0e5c52b88a5148a00841f98503148d003600386510c29001e00280070c0a4112003c15f000e0094005c0050c320e0c00c80ab0159001e00386a30c4a001474f84f7002218641c1800b000205dc170839714ae3ffc08281d70076141c5d5400b800a0e0c30c8aa70c3e1c2c1708164800f1a8c31280050cc2001c00786190706187c0b2400782be001c00880050c322ccc5658707072e048409b8a4e800f16e43518625000a001c1cd8c4d0cb5001e3828120800b003400280070c9e1944020800a800f001c006802f000a05c40064007801a001c37f800502e2003c02682b3004a004c1cb8a4b003629242a1801d014e37ba00ec005001a05c400782b31496238c27f8e0b0159006e002800d02e218d40074013800a00340b8800f0dee44540038011000a00340b8800f009a0acc0098e1710e220a45638025158a150c014400780220014006800715a60e5c0b8807314ad0016002800d003e008c2dc8001002205dc1cb805714ad001600e800d0022007c011801b10ce36a44348841000a0ca48098acb105e011c86886ff10de1d8c56080e3161e00c200ec01f000a00341cb80230036219c6d4886910820ca48098035003a293a01ac00d019a007a018c0590049001600686ff003e008c0088acd072e294466e8b99000a028c5c592010159007e006801f01d200be092800e805b00f4563401f801e00340088047050600940168acd000e007a016c00f050600941cb802d005e0e5c0068047000e07cc4b48a56805f0494006402d8dee043c528401f83e609aa006c02d001a03a45e0802f00022f245d48031004a2e0494780391739003601780011792003c0188025005a2ea40088ad1129a252495f829905222c1432984b3041e007c0068bba805f0044568802f1782189c95f402f805a2ea401880250c4a03a432c8b81061600fc0178b9d025200d494790bf10222f245dd83ad0e2602f43a685410cba00da017c02d0c4a03a40188025005e14e40dc87f31e96058c5e4403f805a18940748847102e00d401cc02f132100d60168ba9170218940188025173a04a49478bc9189248a424a8b8e805b004456892bf107a2ce401a83ad17921c1c1cd8031004a097c007802d00ba2664090820f160a2f02016c299075a2f24383803107360044568831d004a25345dd802d1782198408d91b303fa0b4c69e8286805b00b42d682b0806b3a240088ad1060e4afa018c223012e00e459c803500022f243838031173a0ccc18e803f171e2394048809f00e900e601c8035001e167c2ce8bc100f22eea01fc1c3007100d601a803980221e1a018c097257e)) (q (ReplayFast.packedGroup 4 0x1437a8011222a2b4c015802718921dfc59d8b91175612543848805252a0052001c003000e004456980051d3e13dc005800f0b3a000437a9115189200ac5c88093092a451c40280270e122cea005c6270015000e00480250cca002c00191ad10fe20bc313800f1bee0aa404e40038032002400580070baa0e6c2b980050522000c31780b50722032c1728fa7219a0a6c028818d03f1006600c80050016094c0074019800a3a7c0048507000e2ddc0128011158e001474f84f70baa0fc428180ad02920464038401587e202b2004c0050012002e005800d002a00141c1800f0022236c00086f51e02013c25c82ff090e00b40718d76802b4b6c002400da3120012005c00507e200141c180ad0032002c09d800e801700941cb800714ae00141c18e9f09ee000400a8c49066a29140388a46800f03ec00240018e6a00140af80070016348c3298659166a00040078bc3001a18645db400d96fa24f40128299000a3a7c27b805d0cca00841c18fff2182075c5c5803b0a1a2e92005c00702be001474f84f7002218641c1800b004a00345668a1f15961944560800f02ee054c00a86650026121c5638247007630446c582a103ae18ec0194013893a0012006c0050c32066c006800f0002057c0058025000a0e0c00880131676042400a4013801a) (ReplayFast.packedGroup 3 0x26057c002861900062ccc003800d00062e240088acb000a3a7c27b8bbd17461c1c00086f5222a2e5c2a183f1015a046403292950a2e02dc1cd8805072e10840eb8da9149e02d449b81508007057c00280010efe003c0018009004a002c00a8011189200645be8b7516ee2b045b985a10a86125400b91de8033001474f84f7000e000c2ea82e10d2e0094005801917322e942a1927d00d100660088487004a001400c8b930d860e0c6c540198b424a3c0d08ac700d6210c24a8844802b00044da8004801f000c00480250016000400286f5166a2ca43bf8b2f251e4454596400b800e000c5e185a10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29836 : (runProg 6 (evenMask 217) (s29836,get4 s29836 0) p29836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h78 h84 h93 h96 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29836 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4883,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5775,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2664⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨(R u84 Z1021 84),Z5291,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2055 u36 36),Z6729,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2857⟩,⟨⟨(R u1 Z398 1),(R Z4325 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,Z5397,Z1212,Z1212⟩,⟨(R u107 Z2269 107),(R Z7097 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u57 Z3020 57)⟩,⟨⟨Z599,Z4643,Z599,Z599⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R (R Z5661 u36 36) u100 100) u102 102),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7757 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z5197 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,(R u84 Z2710 84)⟩,⟨⟨(R u7 Z304 7),Z4190,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1081 30),Z5307,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2115 121),(R Z6845 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2877⟩,⟨⟨(R u78 Z477 78),(R (R Z4475 u36 36) u100 100),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1265 121),Z5414,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2325,(R Z7252 u28 28),Z2325,Z2325⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u78 Z696 78),Z4719,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5687 u36 36) u100 100),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u57 Z2518 57),Z7851,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5220,Z932,Z932⟩,⟨(R (R Z1945 u46 46) u54 54),Z5844,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2758⟩,⟨⟨(R u71 Z325 71),Z4239,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5352 u36 36) u100 100) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2166,Z6892,Z2166,Z2166⟩,Z2916⟩,⟨⟨(R u107 Z529 107),(R (R Z4500 u36 36) u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1341,(R Z5463 u102 102),Z1341,Z1341⟩,⟨Z2401,(R Z7448 u28 28),Z2401,Z2401⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z725 7),(R (R Z4787 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1637 96),(R (R Z5703 u36 36) u100 100),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R (R Z2585 u54 54) u58 58),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5265 u102 102),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2010 71),Z5868,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2827⟩,⟨⟨(R u7 Z342 7),Z4274,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5372 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2230 107),Z6980,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u121 Z2951 121)⟩,⟨⟨Z577,Z4562,Z577,Z577⟩,⟨Z1390,Z5493,Z1390,Z1390⟩,⟨Z2435,Z7632,Z2435,Z2435⟩,Z3328⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4844 u36 36) u100 100),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u65 Z1695 65),(R Z5737 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2642,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z4888,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u102 102),Z5780,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2668⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3947,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5295,Z1046,Z1046⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6754 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z2862⟩,⟨⟨(R u65 Z422 65),Z4353,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),Z5401,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2275 107),(R Z7132 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u78 Z629 78),Z4659,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u93 Z1485 93),(R (R Z5667 u36 36) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2489,(R Z7761 u28 28),Z2489,Z2489⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),Z5205,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1897,Z5825,Z1897,Z1897⟩,Z2735⟩,⟨⟨(R u7 Z310 7),(R (R Z4207 u36 36) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1088,Z5311,Z1088,Z1088⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6876,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z2888⟩,⟨⟨(R u78 Z483 78),(R (R Z4486 u36 36) u100 100),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5443 u36 36) u100 100) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2336,(R Z7256 u28 28),Z2336,Z2336⟩,Z3117⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4731,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5691 u36 36) u100 100),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,(R u121 Z2541 121),Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3822,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),(R (R Z5250 u36 36) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,Z5848,Z1977,Z1977⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 Z329 71),Z4247,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R (R Z5357 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2186,Z6896,Z2186,Z2186⟩,(R Z2926 u128 128)⟩,⟨⟨Z547,(R (R Z4505 u36 36) u100 100),Z547,Z547⟩,⟨(R Z1365 u28 28),Z5468,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2415,(R Z7452 u28 28),Z2415,Z2415⟩,Z3257⟩,⟨⟨(R u71 Z740 71),Z4792,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5707 u36 36) u100 100),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,Z2605,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),Z5270,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2018 71),Z6030,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2834⟩,⟨⟨(R u71 Z362 71),Z4299,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5377,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2235 107),(R Z6995 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u121 Z2956 121)⟩,⟨⟨Z582,Z4570,Z582,Z582⟩,⟨(R u96 Z1421 96),Z5502,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u107 Z2440 107),(R Z7692 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3341⟩,⟨⟨(R u96 Z794 96),(R (R Z4848 u36 36) u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u65 Z1703 65),(R Z5750 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2649,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z871,Z4893,Z871,Z871⟩,⟨(R Z1788 u36 36),Z5785,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2693⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4004 u36 36) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1058 93),Z5299,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6789,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z2866⟩,⟨⟨(R u65 Z430 65),Z4364,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z5405,Z1224,Z1224⟩,⟨Z2295,Z7169,Z2295,Z2295⟩,(R u121 Z3048 121)⟩,⟨⟨(R u78 Z679 78),Z4671,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5671 u36 36) u100 100),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2501 u128 128),Z7792,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),(R Z5211 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1920 u102 102),Z5832,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z316 7),Z4214,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z5317,Z1103,Z1103⟩,⟨Z2136,Z6884,Z2136,Z2136⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z493,(R (R Z4490 u36 36) u100 100),Z493,Z493⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5448 u36 36) u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2346 u125 125),Z7288,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z710 7),(R (R Z4772 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1585 96),(R (R Z5695 u36 36) u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u121 Z2548 121),Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),(R (R Z5254 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),Z5857,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z333 71),Z4251,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R (R Z5361 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2219 107),Z6900,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u57 Z2939 57)⟩,⟨⟨Z553,(R (R Z4511 u36 36) u100 100),Z553,Z553⟩,⟨Z1373,Z5472,Z1373,Z1373⟩,⟨(R Z2427 u43 43),Z7510,(R Z2427 u43 43),(R Z2427 u43 43)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4798,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5714 u102 102),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,Z2611,Z3598⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3863,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1011 84),Z5274,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2023 71),(R Z6534 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2848⟩,⟨⟨(R u71 Z366 71),Z4306,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5381,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2239 107),Z7025,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u121 Z2963 121)⟩,⟨⟨Z590,Z4579,Z590,Z590⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5507,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2451,Z7732,Z2451,Z2451⟩,Z3355⟩,⟨⟨(R u78 Z799 78),Z4862,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1720,Z5764,Z1720,Z1720⟩,Z2656,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3753,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,Z4902,Z884,Z884⟩,⟨(R u107 Z1802 107),Z5817,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u84 Z2701 84)⟩,⟨⟨Z270,Z4038,Z270,Z270⟩,⟨Z1076,Z5303,Z1076,Z1076⟩,⟨(R u57 Z2093 57),(R Z6840 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2873⟩,⟨⟨Z456,(R (R (R Z4470 u36 36) u100 100) u102 102),Z456,Z456⟩,⟨(R u96 Z1228 96),Z5410,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7217 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u78 Z687 78),Z4706,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32),(R (R Z5683 u36 36) u100 100),(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32),(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32)⟩,⟨(R Z2506 u128 128),Z7832,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,Z5216,Z909,Z909⟩,⟨Z1925,Z5836,Z1925,Z1925⟩,Z2748⟩,⟨⟨(R u71 Z320 71),Z4223,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1115,Z5323,Z1115,Z1115⟩,⟨(R (R Z2159 u46 46) u58 58),Z6888,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z2908⟩,⟨⟨(R Z515 u43 43),(R (R Z4495 u36 36) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1336 u94 94),(R (R Z5452 u36 36) u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7413 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3211⟩,⟨⟨(R u7 Z719 7),Z4779,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1590 93),(R (R Z5699 u36 36) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2560,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R Z5258 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),Z5862,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z4267 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5366 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2224 107),Z6951,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u57 Z2946 57)⟩,⟨⟨Z564,(R Z4533 u102 102),Z564,Z564⟩,⟨Z1379,Z5487,Z1379,Z1379⟩,⟨Z2431,(R Z7589 u28 28),Z2431,Z2431⟩,Z3319⟩,⟨⟨Z765,(R (R (R Z4838 u36 36) u100 100) u102 102),Z765,Z765⟩,⟨(R u1 Z1672 1),(R Z5730 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2620,Z3612⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3875,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1016 84),Z5286,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2044,(R Z6562 u28 28),Z2044,Z2044⟩,Z2853⟩,⟨⟨(R u71 Z370 71),Z4311,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),Z5393,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2254,Z7049,Z2254,Z2254⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z594,Z4627,Z594,Z594⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R (R Z5657 u36 36) u100 100) u102 102),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2463,(R Z7744 u28 28),Z2463,Z2463⟩,Z3373⟩,⟨⟨(R u1 Z814 1),Z4877,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u36 36),Z5770,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2660,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4884,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5776,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2665⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1022 84),Z5292,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2064,(R Z6738 u28 28),Z2064,Z2064⟩,Z2858⟩,⟨⟨(R u1 Z402 1),Z4337,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5398,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u107 Z2271 107),Z7116,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4647,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R (R Z5662 u36 36) u100 100) u102 102),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7758 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z5198,Z895,Z895⟩,⟨Z1879,Z5822,Z1879,Z1879⟩,(R Z2713 u100 100)⟩,⟨⟨(R u7 Z305 7),Z4195,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5308,Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z6847 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2878⟩,⟨⟨(R u78 Z478 78),(R (R Z4476 u36 36) u100 100),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5415,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2330,(R Z7253 u28 28),Z2330,Z2330⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4723,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1578 u32 32),(R (R Z5688 u36 36) u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2525 57),Z7852,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z5221,Z935,Z935⟩,⟨(R (R Z1948 u46 46) u54 54),Z5845,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2761⟩,⟨⟨(R u71 Z326 71),Z4241,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u94 94),(R (R Z5353 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,Z6893,Z2177,Z2177⟩,Z2917⟩,⟨⟨(R u107 Z535 107),(R (R Z4502 u36 36) u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1358,Z5465,Z1358,Z1358⟩,⟨Z2404,(R Z7449 u28 28),Z2404,Z2404⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z733 71),(R Z4788 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1638 96),(R (R Z5704 u36 36) u100 100),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R (R Z2586 u54 54) u58 58),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5266 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2012 71),Z5869,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2828⟩,⟨⟨(R u7 Z343 7),Z4282,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z5374,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2232 107),Z6987,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u121 Z2952 121)⟩,⟨⟨Z578,Z4563,Z578,Z578⟩,⟨Z1391,Z5494,Z1391,Z1391⟩,⟨Z2437,Z7641,Z2437,Z2437⟩,Z3335⟩,⟨⟨(R Z783 u32 32),(R (R Z4845 u36 36) u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1698 65),(R Z5740 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2645,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z4890,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5782,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,Z2671⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3982,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u29 29),Z5296,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6760,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z2863⟩,⟨⟨(R u65 Z424 65),Z4355,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),Z5402,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2278 107),(R Z7133 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4663,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1487 93),(R (R Z5668 u36 36) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2491,(R Z7762 u28 28),Z2491,Z2491⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),Z5206,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1908,Z5826,Z1908,Z1908⟩,Z2738⟩,⟨⟨(R u7 Z312 7),(R (R Z4208 u36 36) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u30 Z1090 30),Z5312,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6877,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z2897⟩,⟨⟨(R u78 Z484 78),(R (R Z4487 u36 36) u100 100),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1276 121),(R (R Z5444 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),Z7276,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R Z3118 u128 128)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4732,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5692 u36 36) u100 100),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R u121 Z2542 121),Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R (R Z5251 u36 36) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),Z5849,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z330 71),Z4248,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z5358 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6897,Z2187,Z2187⟩,(R Z2928 u128 128)⟩,⟨⟨Z548,(R (R Z4506 u36 36) u100 100),Z548,Z548⟩,⟨Z1369,Z5469,Z1369,Z1369⟩,⟨(R Z2423 u43 43),Z7477,(R Z2423 u43 43),(R Z2423 u43 43)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4793,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5711 u102 102),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,Z2607,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z5271,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),Z6038,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2836⟩,⟨⟨(R u71 Z363 71),Z4301,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5378,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2236 107),(R Z6996 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u121 Z2957 121)⟩,⟨⟨Z583,Z4573,Z583,Z583⟩,⟨(R u84 Z1422 84),Z5503,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2443,(R Z7695 u28 28),Z2443,Z2443⟩,Z3351⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4857 u102 102),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u65 Z1704 65),(R Z5752 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2651,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z4895,Z873,Z873⟩,⟨(R (R Z1789 u36 36) u43 43),Z5786,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u84 Z2696 84)⟩,⟨⟨Z247,Z4010,Z247,Z247⟩,⟨(R u93 Z1064 93),Z5300,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2083,Z6791,Z2083,Z2083⟩,Z2868⟩,⟨⟨(R u65 Z431 65),Z4365,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5406,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2306,(R Z7192 u28 28),Z2306,Z2306⟩,(R u121 Z3055 121)⟩,⟨⟨(R u78 Z680 78),Z4679,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5680 u36 36) u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2503 u128 128),Z7796,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),Z5212,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u102 102),Z5833,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z317 7),Z4215,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z5320,Z1105,Z1105⟩,⟨Z2140,Z6885,Z2140,Z2140⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z496,(R (R Z4491 u36 36) u100 100),Z496,Z496⟩,⟨Z1288,(R (R Z5449 u36 36) u100 100),Z1288,Z1288⟩,⟨(R Z2347 u125 125),Z7292,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z713 7),Z4774,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1586 96),(R (R Z5696 u36 36) u100 100),(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R u121 Z2550 121),Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R (R Z5255 u36 36) u100 100),Z969,Z969⟩,⟨(R u7 Z1990 7),Z5858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2807 126)⟩,⟨⟨Z334,Z4252,Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R Z5362 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2220 107),Z6915,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u57 Z2940 57)⟩,⟨⟨Z555,(R (R Z4512 u36 36) u100 100),Z555,Z555⟩,⟨Z1375,Z5482,Z1375,Z1375⟩,⟨(R u107 Z2428 107),Z7520,(R u107 Z2428 107),(R u107 Z2428 107)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z749 71),(R (R Z4801 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,(R Z5715 u102 102),Z1659,Z1659⟩,Z2612,Z3609⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3864,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1013 84),Z5275,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2024,(R Z6550 u28 28),Z2024,Z2024⟩,Z2849⟩,⟨⟨(R u71 Z367 71),Z4307,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1177,Z5390,Z1177,Z1177⟩,⟨(R u107 Z2240 107),Z7032,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z591,Z4582,Z591,Z591⟩,⟨(R u96 Z1426 96),(R (R (R Z5653 u36 36) u100 100) u102 102),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2454,(R Z7736 u28 28),Z2454,Z2454⟩,Z3357⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4864,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1729,Z5766,Z1729,Z1729⟩,Z2657,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z4903,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1805 107),Z5818,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2703⟩,⟨⟨(R u78 Z287 78),Z4042,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1077,Z5304,Z1077,Z1077⟩,⟨(R u57 Z2100 57),(R Z6841 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2874⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4471 u36 36) u100 100) u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1235,Z5411,Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7248 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z689 78),Z4711,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1553,(R (R Z5684 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2507,Z7842,Z2507,Z2507⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,Z5217,Z910,Z910⟩,⟨Z1928,Z5837,Z1928,Z1928⟩,Z2749⟩,⟨⟨(R u71 Z321 71),Z4227,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,Z5324,Z1118,Z1118⟩,⟨(R Z2160 u58 58),Z6889,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z2910⟩,⟨⟨(R Z518 u43 43),(R (R Z4496 u36 36) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1337 u94 94),(R (R Z5453 u36 36) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2386 126),(R Z7424 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3231⟩,⟨⟨(R u7 Z720 7),Z4780,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1592 93),(R (R Z5700 u36 36) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2576,Z3528⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨(R u84 Z1000 84),(R Z5260 u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1996 7),Z5864,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2821 u102 102)⟩,⟨⟨(R u7 Z339 7),(R (R Z4268 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5369 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2225 107),Z6957,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z569 u28 28),(R Z4539 u102 102),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1384,Z5488,Z1384,Z1384⟩,⟨(R u107 Z2432 107),(R Z7590 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3321⟩,⟨⟨Z776,(R (R Z4839 u36 36) u100 100),Z776,Z776⟩,⟨(R u65 Z1689 65),(R Z5731 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2623,Z3613⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3880,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1017 84),Z5288,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2050,(R Z6566 u28 28),Z2050,Z2050⟩,Z2854⟩,⟨⟨Z386,(R (R Z4321 u36 36) u100 100),Z386,Z386⟩,⟨(R (R Z1207 u20 20) u32 32),Z5394,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2255,Z7051,Z2255,Z2255⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z595,Z4634,Z595,Z595⟩,⟨(R u96 Z1432 96),(R (R (R Z5658 u36 36) u100 100) u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2472,(R Z7746 u28 28),Z2472,Z2472⟩,Z3376⟩,⟨⟨(R u1 Z817 1),Z4879,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1736 u36 36),Z5771,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2661,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4885,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5777,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2666⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5293,Z1023,Z1023⟩,⟨Z2076,Z6744,Z2076,Z2076⟩,Z2859⟩,⟨⟨(R u65 Z415 65),Z4339,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1217 96),Z5399,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2272 107),Z7126,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z625 u29 29),Z4651,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u96 Z1439 96),(R (R Z5665 u36 36) u100 100),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2482,(R Z7759 u28 28),Z2482,Z2482⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z5200,Z897,Z897⟩,⟨Z1885,Z5823,Z1885,Z1885⟩,Z2719⟩,⟨⟨(R u7 Z306 7),(R (R Z4205 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1084 30),Z5309,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2119 121),Z6867,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2884⟩,⟨⟨(R u78 Z479 78),(R (R Z4482 u36 36) u100 100),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1270 121),Z5416,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2332,(R Z7254 u28 28),Z2332,Z2332⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4724,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1579 u29 29),(R (R Z5689 u36 36) u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u121 Z2535 121),Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5247 u36 36) u100 100) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5846,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2764⟩,⟨⟨(R u71 Z327 71),Z4243,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),(R (R Z5355 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,Z6894,Z2183,Z2183⟩,Z2920⟩,⟨⟨Z540,(R (R Z4503 u36 36) u100 100),Z540,Z540⟩,⟨(R Z1363 u28 28),Z5466,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,(R Z7450 u28 28),Z2409,Z2409⟩,(R Z3237 u61 61)⟩,⟨⟨(R u71 Z736 71),Z4789,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1640 96),(R (R Z5705 u36 36) u100 100),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2598,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1005 84),(R Z5267 u102 102),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2013 71),Z5871,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2830⟩,⟨⟨(R u7 Z344 7),Z4286,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5375,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2233 107),Z6990,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u121 Z2953 121)⟩,⟨⟨Z580,Z4564,Z580,Z580⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨(R u107 Z2438 107),(R Z7647 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3337⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R Z4846 u36 36) u100 100),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u65 Z1700 65),(R Z5741 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2646,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z4891,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5783,Z1765,Z1765⟩,Z2677⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3983,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1051 93),Z5297,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2080 u102 102),Z6762,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z2864⟩,⟨⟨(R u65 Z427 65),Z4359,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1222 96),Z5403,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2280,(R Z7135 u28 28),Z2280,Z2280⟩,(R u121 Z3046 121)⟩,⟨⟨(R u78 Z632 78),Z4666,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5669 u36 36) u100 100),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2495,(R Z7764 u28 28),Z2495,Z2495⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5207,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1914,Z5827,Z1914,Z1914⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z314 7),(R Z4211 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1093 30),(R (R Z5315 u36 36) u100 100),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2126 121),Z6879,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u78 Z485 78),(R (R Z4488 u36 36) u100 100),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1277 121),(R (R Z5446 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),Z7281,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R Z3119 u128 128)⟩,⟨⟨Z705,Z4768,Z705,Z705⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5693 u36 36) u100 100),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,(R u121 Z2544 121),Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R (R Z5252 u36 36) u100 100),Z943,Z943⟩,⟨(R u7 Z1984 7),Z5851,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z331 71),Z4249,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5359 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z6898,Z2188,Z2188⟩,(R Z2929 u128 128)⟩,⟨⟨Z550,(R (R Z4508 u36 36) u100 100),Z550,Z550⟩,⟨Z1370,Z5470,Z1370,Z1370⟩,⟨Z2425,Z7484,Z2425,Z2425⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4795,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5712 u102 102),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,Z2608,Z3575⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u84 Z1009 84),Z5272,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2021 71),Z6246,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2839⟩,⟨⟨(R u71 Z364 71),Z4302,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5379,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2237 107),(R Z6999 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u121 Z2961 121)⟩,⟨⟨Z588,Z4575,Z588,Z588⟩,⟨Z1423,Z5504,Z1423,Z1423⟩,⟨(R u107 Z2444 107),Z7723,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3352⟩,⟨⟨(R u78 Z797 78),(R Z4858 u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1706,Z5762,Z1706,Z1706⟩,Z2652,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,Z4899,Z882,Z882⟩,⟨(R (R Z1790 u36 36) u43 43),Z5787,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,Z2697⟩,⟨⟨(R Z268 u14 14),Z4022,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1067 93),Z5301,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2089 57),(R Z6808 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2869⟩,⟨⟨Z436,Z4367,Z436,Z436⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5407,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2310,Z7198,Z2310,Z2310⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u78 Z682 78),Z4683,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5681 u36 36) u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2504 u128 128),Z7808,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3782,Z35,Z35⟩,⟨Z907,Z5214,Z907,Z907⟩,⟨(R Z1922 u102 102),Z5834,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2745 u61 61)⟩,⟨⟨(R u71 Z318 71),Z4221,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,Z5321,Z1108,Z1108⟩,⟨Z2145,Z6886,Z2145,Z2145⟩,Z2905⟩,⟨⟨Z499,(R (R Z4492 u36 36) u100 100),Z499,Z499⟩,⟨(R u30 Z1305 30),(R (R Z5450 u36 36) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2377 126),(R Z7357 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z714 7),Z4777,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1588 96),(R (R Z5697 u36 36) u100 100),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u121 Z2551 121),Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),(R (R Z5256 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z5859,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z335 7),Z4254,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5363 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2221 107),Z6920,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u57 Z2941 57)⟩,⟨⟨Z557,(R Z4531 u102 102),Z557,Z557⟩,⟨Z1376,Z5484,Z1376,Z1376⟩,⟨Z2429,(R Z7526 u28 28),Z2429,Z2429⟩,Z3317⟩,⟨⟨(R u71 Z751 71),Z4803,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R Z5728 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613,Z3610⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3866,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1014 84),Z5276,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2030,(R Z6554 u28 28),Z2030,Z2030⟩,Z2850⟩,⟨⟨(R u71 Z368 71),Z4309,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z5391,Z1182,Z1182⟩,⟨(R u107 Z2241 107),Z7036,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z592,Z4583,Z592,Z592⟩,⟨(R u96 Z1427 96),(R (R (R Z5655 u36 36) u100 100) u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2459,(R Z7742 u28 28),Z2459,Z2459⟩,Z3359⟩,⟨⟨(R u96 Z804 96),Z4865,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1732,Z5768,Z1732,Z1732⟩,Z2658,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z5193,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u107 Z1808 107),Z5819,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u84 Z2705 84)⟩,⟨⟨(R u78 Z290 78),Z4043,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u30 Z1078 30),Z5305,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2102 57),(R Z6843 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2875⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4472 u36 36) u100 100) u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1239 57),Z5412,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7249 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u78 Z691 78),Z4715,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1571,(R (R Z5685 u36 36) u100 100),Z1571,Z1571⟩,⟨(R u57 Z2509 57),Z7845,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,Z5218,Z915,Z915⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,Z2755⟩,⟨⟨(R u71 Z322 71),Z4231,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,Z5325,Z1121,Z1121⟩,⟨(R (R Z2161 u46 46) u58 58),Z6890,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z2911⟩,⟨⟨(R Z519 u43 43),(R (R Z4497 u36 36) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1339 u94 94),(R Z5460 u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7440,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z722 7),Z4782,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1594 93),(R (R Z5701 u36 36) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2581 u54 54) u58 58),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5261 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1997 7),Z5866,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2825⟩,⟨⟨(R u7 Z340 7),(R Z4271 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5370 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2226 107),(R Z6961 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z573,(R Z4547 u102 102),Z573,Z573⟩,⟨Z1388,Z5490,Z1388,Z1388⟩,⟨(R u107 Z2433 107),(R Z7592 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3322⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4842 u36 36) u100 100),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u65 Z1692 65),(R Z5733 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2632,Z3632⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3881,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1018 84),Z5289,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2052 u36 36),Z6710,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2855⟩,⟨⟨Z387,(R (R Z4322 u36 36) u100 100),Z387,Z387⟩,⟨(R (R Z1208 u20 20) u32 32),Z5395,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2258,(R Z7072 u28 28),Z2258,Z2258⟩,Z3018⟩,⟨⟨Z597,Z4635,Z597,Z597⟩,⟨(R u96 Z1433 96),(R (R (R Z5659 u36 36) u100 100) u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7752 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3382⟩,⟨⟨(R u1 Z823 1),Z4881,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5772,Z1746,Z1746⟩,Z2662,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4886,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),Z5778,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2667⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3927 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1044 u29 29),Z5294,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6746,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z2860⟩,⟨⟨(R u65 Z418 65),Z4347,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5400,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u107 Z2274 107),(R Z7128 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4658,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u93 Z1484 93),(R (R Z5666 u36 36) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2485,(R Z7760 u28 28),Z2485,Z2485⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,Z5201,Z899,Z899⟩,⟨Z1894,Z5824,Z1894,Z1894⟩,Z2731⟩,⟨⟨(R u7 Z309 7),(R (R Z4206 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u30 Z1087 30),Z5310,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6872,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z2885⟩,⟨⟨Z482,(R (R Z4483 u36 36) u100 100),Z482,Z482⟩,⟨(R u121 Z1271 121),Z5417,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,(R Z7255 u28 28),Z2334,Z2334⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4727,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5690 u36 36) u100 100),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R u121 Z2538 121),Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R (R Z5248 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5847,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z328 71),Z4246,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u94 94),(R (R Z5356 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2185,Z6895,Z2185,Z2185⟩,(R Z2925 u128 128)⟩,⟨⟨Z546,(R (R Z4504 u36 36) u100 100),Z546,Z546⟩,⟨(R Z1364 u28 28),Z5467,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2411,(R Z7451 u28 28),Z2411,Z2411⟩,Z3255⟩,⟨⟨(R u71 Z739 71),Z4791,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1649 96),(R (R Z5706 u36 36) u100 100),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2602,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1006 84),Z5269,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2016 71),Z5872,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2833⟩,⟨⟨(R u71 Z361 71),Z4297,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5376,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2234 107),(R Z6993 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u121 Z2955 121)⟩,⟨⟨Z581,Z4567,Z581,Z581⟩,⟨Z1393,Z5498,Z1393,Z1393⟩,⟨(R u107 Z2439 107),Z7683,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3339⟩,⟨⟨(R u78 Z788 78),(R (R Z4847 u36 36) u100 100),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1701 65),(R Z5746 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2647,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z4892,Z864,Z864⟩,⟨(R (R Z1787 u36 36) u43 43),Z5784,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4002 u36 36) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1054 93),Z5298,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2081 u100 100),(R Z6783 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2865⟩,⟨⟨(R u65 Z428 65),Z4363,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1223 96),Z5404,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2294 u100 100),Z7158,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4667,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5670 u36 36) u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2498,(R Z7768 u28 28),Z2498,Z2498⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R (R Z5210 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1919 u102 102),Z5829,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z315 7),Z4213,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1099 u54 54),(R Z5316 u102 102),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2128 121),Z6883,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z490,(R (R Z4489 u36 36) u100 100),Z490,Z490⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5447 u36 36) u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2345 u125 125),Z7285,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z707 7),Z4769,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1584 96),(R (R Z5694 u36 36) u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u121 Z2547 121),Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R (R Z5253 u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1986 7),Z5852,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z332 71),Z4250,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5360 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2216 107),Z6899,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R Z2930 u128 128)⟩,⟨⟨Z551,(R (R Z4510 u36 36) u100 100),Z551,Z551⟩,⟨Z1372,Z5471,Z1372,Z1372⟩,⟨(R Z2426 u43 43),Z7488,(R Z2426 u43 43),(R Z2426 u43 43)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4796,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5713 u102 102),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,Z2610,Z3579⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1010 84),Z5273,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2022 71),Z6270,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2840⟩,⟨⟨(R u71 Z365 71),Z4303,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z5380,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2238 107),Z7016,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u121 Z2962 121)⟩,⟨⟨Z589,Z4578,Z589,Z589⟩,⟨Z1424,Z5505,Z1424,Z1424⟩,⟨(R u107 Z2446 107),Z7728,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3353⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4860,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1712,Z5763,Z1712,Z1712⟩,Z2655,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4900,Z883,Z883⟩,⟨(R Z1791 u43 43),Z5788,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u84 Z2699 84)⟩,⟨⟨(R Z269 u14 14),Z4023,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1072,Z5302,Z1072,Z1072⟩,⟨(R u57 Z2091 57),(R Z6839 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z2872⟩,⟨⟨Z440,(R (R (R Z4469 u36 36) u100 100) u102 102),Z440,Z440⟩,⟨(R u84 Z1227 84),Z5409,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7200,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u78 Z683 78),Z4691,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5682 u36 36) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2505 u128 128),Z7817,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z5215,Z908,Z908⟩,⟨Z1923,Z5835,Z1923,Z1923⟩,Z2746⟩,⟨⟨(R u71 Z319 71),Z4222,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,Z5322,Z1112,Z1112⟩,⟨(R (R Z2157 u46 46) u58 58),Z6887,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z2907⟩,⟨⟨Z514,(R (R Z4494 u36 36) u100 100),Z514,Z514⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5451 u36 36) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2380 126),Z7397,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z716 7),Z4778,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1589 96),(R (R Z5698 u36 36) u100 100),(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2556,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),(R (R Z5257 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1993 7),Z5860,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z4266 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5365 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2222 107),Z6926,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u57 Z2945 57)⟩,⟨⟨Z561,(R Z4532 u102 102),Z561,Z561⟩,⟨Z1377,Z5485,Z1377,Z1377⟩,⟨Z2430,Z7543,Z2430,Z2430⟩,Z3318⟩,⟨⟨Z758,Z4807,Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5729 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2619,Z3611⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3868,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1015 84),Z5285,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2038,(R Z6558 u28 28),Z2038,Z2038⟩,Z2852⟩,⟨⟨(R u71 Z369 71),Z4310,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5392,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2242,(R Z7043 u28 28),Z2242,Z2242⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z593,Z4623,Z593,Z593⟩,⟨(R u84 Z1428 84),(R (R (R Z5656 u36 36) u100 100) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2461,(R Z7743 u28 28),Z2461,Z2461⟩,Z3372⟩,⟨⟨Z811,Z4867,Z811,Z811⟩,⟨(R Z1734 u36 36),Z5769,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2659,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R (R Z5196 u36 36) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1814 u100 100),Z5820,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u84 Z2707 84)⟩,⟨⟨(R Z296 u102 102),Z4046,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1079,Z5306,Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6844 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z2876⟩,⟨⟨(R u78 Z473 78),(R (R Z4474 u36 36) u100 100),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1251 57),Z5413,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2321 u61 61),(R Z7250 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3071⟩,⟨⟨(R u78 Z693 78),Z4716,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1572,(R (R Z5686 u36 36) u100 100),Z1572,Z1572⟩,⟨(R u57 Z2512 57),Z7848,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5219,Z917,Z917⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,Z2757⟩,⟨⟨(R u71 Z324 71),Z4236,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),Z5326,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6891 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z2914⟩,⟨⟨(R u107 Z526 107),(R (R Z4499 u36 36) u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1340 u94 94),(R Z5461 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7446 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4783,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1595 93),(R (R Z5702 u36 36) u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2582 u54 54) u58 58),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5264 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2007 71),Z5867,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2826⟩,⟨⟨(R u7 Z341 7),(R Z4272 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z5371 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2228 107),Z6965,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u121 Z2949 121)⟩,⟨⟨Z575,Z4561,Z575,Z575⟩,⟨Z1389,Z5491,Z1389,Z1389⟩,⟨(R u107 Z2434 107),Z7628,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3326⟩,⟨⟨(R Z780 u14 14),(R (R Z4843 u36 36) u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1694 65),(R Z5736 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2635,Z3633⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3882,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1019 84),Z5290,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2053 u36 36),Z6713,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2856⟩,⟨⟨(R u1 Z389 1),(R (R Z4323 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1210 96),Z5396,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2261,Z7078,Z2261,Z2261⟩,(R u57 Z3019 57)⟩,⟨⟨Z598,Z4642,Z598,Z598⟩,⟨(R u84 Z1434 84),(R (R (R Z5660 u36 36) u100 100) u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7754 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3384⟩,⟨⟨(R u65 Z840 65),Z4882,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,Z5773,Z1758,Z1758⟩,Z2663,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29836 ok29836)
