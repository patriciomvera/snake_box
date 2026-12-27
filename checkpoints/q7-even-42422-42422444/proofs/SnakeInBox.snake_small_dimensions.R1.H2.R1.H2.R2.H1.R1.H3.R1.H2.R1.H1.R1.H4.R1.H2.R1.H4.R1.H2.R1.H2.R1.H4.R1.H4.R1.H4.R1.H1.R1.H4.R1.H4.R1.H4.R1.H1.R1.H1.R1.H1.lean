import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s41359 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8781541974282720559126) (lf 90117)) (node (lf 1297089471455674392) (lf 126453166358630) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 15369609413) (lf 8634103149472806371386) (lf 15369609413) (lf 15369609413)) (node (lf 15369789635) (lf 1130514570298343492) (lf 15369789635) (lf 15369789635))) (node (node (lf 1253513) (lf 3260777) (lf 828752495148138532) (lf 1253513)) (node (lf 101166211170440) (lf 8634085116382599184408) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886871693) (lf 1035945570495938646) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444022773874507946) (lf 7453250292487068925960) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 46731190542357) (lf 963856091493089308) (lf 936859778536783920) (lf 46731190542357)) (node (lf 31339638464533) (lf 7896026213243641315372) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 6272640659568023879692) (lf 8523800663) (lf 8523800663))) (node (node (lf 101715094446217) (lf 981886982408585274) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 963869284760207412) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 1130514567882424352) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 6789149498030877360148) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597573) (lf 3211591) (lf 7453232287984164061210) (lf 1597573)) (node (lf 3422871587) (lf 6641602569237720039448) (lf 3422871587) (lf 3422871587)) (node (lf 14430036163) (lf 9150566957436944203852) (lf 14430036163) (lf 14430036163)) (node (lf 1099008066820260036) (lf 138002266128458) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 86321394720901) (lf 3424627) (lf 6789167522324991524902) (lf 86321394720901)) (node (lf 102815948431523) (lf 8486276978811053899804) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 8634103170363527299168) (lf 5302214727) (lf 5302214727)) (node (lf 1648386740300103758) (lf 8781559980984648679432) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 7822122132367603810436) (lf 963864887586111532) (lf 8781587028970692018232) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 9150503889449974857772) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1130491477332590612) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 909804095509233676) (lf 2056411) (lf 2056411))) (node (node (lf 102814874558611) (lf 1035940073810214988) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224227823600260169882) (lf 1053941277307781172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832803997) (lf 1130512369261789222) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 7453313349478921994260) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 8781559990880253329434) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 9150404799263056248856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613961) (lf 8265105231896812109908) (lf 1613961) (lf 1613961)) (node (lf 135805726941383) (lf 7453115184498247565320) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 702645106632753163) (lf 7453367402570055188518) (lf 1187975)) (node (lf 95119165653132) (lf 8043618171436002656284) (lf 95119165653132) (lf 95119165653132)) (node (lf 8781650092566125297862) (lf 1117021358905032810) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931))) (node (node (lf 819738705199775878) (lf 954862082686615563) (lf 8191291228506517274698) (lf 819738705199775878)) (node (lf 100617327796375) (lf 8634103141776224976940) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1130491477466808342) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 909804097522712588) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635340) (lf 981902372551442443) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12752191648) (lf 9150548930943806783542) (lf 12752191648) (lf 12752191648)) (node (lf 123710025195735) (lf 138001057775664) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227943) (lf 8781559987581718446100) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 7674755349754201849888) (lf 7231862348606289805445)) (node (lf 1324087979878400006) (lf 8486457120597125791768) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8634058124478226456714) (lf 9150639019429028773972) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1925227) (lf 7453178234893030866952) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 1026904284635267083) (lf 828755796904312874) (lf 1204243)) (node (lf 3691421747) (lf 9150593952646429409308) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 1130507969201946632) (lf 14027432081) (lf 14027432081)) (node (lf 2056403) (lf 7453178237092054122508) (lf 2056403) (lf 2056403))) (node (node (lf 84626873552489231146975240) (lf 954863182198259723) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1405154423445291032) (lf 8264979113515059462196) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2040033) (lf 1130494776270176282) (lf 2040033) (lf 2040033)) (node (lf 3227913) (lf 7305604288900155785236) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 1117015861950873696) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1116992771602710582) (lf 14161633475) (lf 14161633475)) (node (lf 15101321377) (lf 1103492971728814136) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 6789149499130388987926) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286727) (lf 3522875) (lf 8781559988681230073878) (lf 286727)) (node (lf 10805813393) (lf 128651317035019) (lf 10805813393) (lf 10805813393)) (node (lf 125908377247941) (lf 1035930177333149754) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 1103492972668338246) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3441003) (lf 7305739405685070168100) (lf 352267)) (node (lf 12349390984) (lf 1026904286380720152) (lf 12349390984) (lf 12349390984)) (node (lf 121509793800333) (lf 8412724223781565628506) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726061) (lf 7453313342881852227592) (lf 15906726061) (lf 15906726061))) (node (node (lf 83418980732527781374738436) (lf 1026906486276390940) (lf 7453340390867895566392) (lf 83418980732527781374738436)) (node (lf 1387137825643986964) (lf 9150404810258172526636) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 1130504670935449612) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 747674510937079820) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780617) (lf 1026922976333217803) (lf 10805780617) (lf 10805780617)) (node (lf 1414164371814629418) (lf 9150566944242804670516) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675162) (lf 137999715532836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 747678908983590932) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3342663) (lf 7010528444612839030810) (lf 1597575)) (node (lf 12013838499) (lf 9150359763266782461976) (lf 12013838499) (lf 12013838499)) (node (lf 15503909063) (lf 8634085144969901506636) (lf 15503909063) (lf 15503909063)) (node (lf 1099008066820014244) (lf 1103512764549021776) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95118293049477) (lf 3252619) (lf 828753594659766310) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 7527082315773431414812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 1035951068054077536) (lf 7449731143) (lf 7449731143)) (node (lf 16040943823) (lf 6051198665889813790732) (lf 16040943823) (lf 16040943823))) (node (node (lf 7822230220957885309060) (lf 1035922481624170540) (lf 7674737351848366751806) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 954857687458938924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038163) (lf 134700106907668) (lf 14967038163) (lf 14967038163)) (node (lf 2007277) (lf 7453313345080875483148) (lf 2007277) (lf 2007277))) (node (node (lf 837755303000948874) (lf 1117004867103031372) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 69823216705567) (lf 8633913996089433210934) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034775) (lf 1130525563401519142) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 7453340371076686266388) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 6789149504627947126816) (lf 2483200005)) (node (lf 125905692565667) (lf 8633913979596758794264) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829174317131) (lf 8412697198885266473044) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108016365720846534) (lf 7305577260705321746440) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695883) (lf 819738698689216523) (lf 7674755353052736733222) (lf 1695883)) (node (lf 11745452199) (lf 918820094346887196) (lf 11745452199) (lf 11745452199)) (node (lf 184723389923404) (lf 1103464381204840456) (lf 184723389923404) (lf 184723389923404)) (node (lf 679987) (lf 7231799293808627335180) (lf 679987) (lf 679987))) (node (node (lf 963870385950048390) (lf 981883684142137396) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968320663) (lf 9150620983040286703660) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711868629) (lf 137998776008726) (lf 16711868629) (lf 16711868629)) (node (lf 3227907) (lf 5903633724897170210836) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 1008926169741606923) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 9150566945342316298294) (lf 1597507) (lf 1597507)) (node (lf 123160269373654) (lf 134703462531120) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162411) (lf 6125012669280108625942) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3318163) (lf 6272640672762163413028) (lf 581639)) (node (lf 12282290339) (lf 8043744270026546003992) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 8412697199984778100822) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545428901930) (lf 738665108900970504) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10134659219) (lf 1116976279800709144) (lf 7453376411968333201450) (lf 10134659219)) (node (lf 3959840787) (lf 9150620974244193681436) (lf 3959840787) (lf 3959840787)) (node (lf 15101206673) (lf 1103492968507588616) (lf 15101206673) (lf 15101206673)) (node (lf 1728691) (lf 6272613637970259607564) (lf 1728691) (lf 1728691))) (node (node (lf 84122774184073) (lf 1008906378532012043) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 8265060178308352278580) (lf 101717107974297) (lf 101717107974297)) (node (lf 1117015867253227672) (lf 1130507970409906202) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3178765) (lf 6272613642368306118676) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 123153758814219) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128323) (lf 9150539925943575281722) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890896033) (lf 1103489673596534846) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326257) (lf 7453250300183650320406) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286739) (lf 3309887) (lf 720660605996105754) (lf 286739)) (node (lf 123705863905425) (lf 136348771008632) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630151012419) (lf 8265096220299510841420) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731139264581) (lf 1130525565549002822) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1400971) (lf 3162479) (lf 7453340379872779288612) (lf 1400971)) (node (lf 58827831877675) (lf 1053925884144992280) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707800064226900869260) (lf 9150612001129799385178) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 7305793433487435923464) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670547) (lf 85770362912779) (lf 7453376419664914595896) (lf 117108525670547)) (node (lf 1098979476296319140) (lf 8486340038001930223660) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 186922681532436) (lf 1130512367516958732) (lf 186922681532436) (lf 186922681532436)) (node (lf 16577781975) (lf 7231889365801174908940) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437673631771) (lf 1116994970222805003) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276715) (lf 8634085131775761973300) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 1130525563267301412) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 7231889370199221420052) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3293515) (lf 7453313352777456877594) (lf 1335443)) (node (lf 15235080355) (lf 8486313005409049673752) (lf 15235080355) (lf 15235080355)) (node (lf 14027382981) (lf 9150611993433217990732) (lf 14027382981) (lf 14027382981)) (node (lf 61029942616103) (lf 1130534363252768862) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 7231952430489609371686) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 8486313007608072929308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966989007) (lf 9150621013826612281444) (lf 14966989007) (lf 14966989007)) (node (lf 1076488969238724782) (lf 6789068428839538032652) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 47832447000599) (lf 1116987274916986924) (lf 7453376426261984362564) (lf 47832447000599)) (node (lf 101717107957911) (lf 8265123224305089069100) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430036119) (lf 1103489670777962516) (lf 14430036119) (lf 14430036119)) (node (lf 8523735135) (lf 7453340366678639755276) (lf 8523735135) (lf 8523735135))) (node (node (lf 981886983751221386) (lf 1008922871206674443) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11732696719070832541726) (lf 8412634131997808754742) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 69825498701903) (lf 1103490771766001706) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244321) (lf 8191237155624174780436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 7453250305681208459296) (lf 10000343173)) (node (lf 15369347237) (lf 8265060162915189489688) (lf 15369347237) (lf 15369347237)) (node (lf 99740291179273090748661770) (lf 8486511196778003169364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720617126) (lf 6124994647185017716744) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 927837190414745734) (lf 918817891967762443) (lf 855777391849898026) (lf 927837190414745734)) (node (lf 16040452263) (lf 8486457122796149047324) (lf 16040452263) (lf 16040452263)) (node (lf 14027448525) (lf 1130493675550572552) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 5903651734897633214476) (lf 2007267) (lf 2007267))) (node (node (lf 31337759301653) (lf 1026919680415924276) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 1116987274044571692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040023) (lf 1103492969447112726) (lf 2040023) (lf 2040023)) (node (lf 3318163) (lf 7010438369321756573716) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 1117012563684425818) (lf 121506840682645) (lf 121506840682645)) (node (lf 97322144410151951708749891) (lf 9150593966940080570422) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843297) (lf 138002668585008) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 6051252714582900473878) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3375461) (lf 8191102056431446442020) (lf 1630343)) (node (lf 15503646887) (lf 9150548914451132366872) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920104516) (lf 8412724221582542372950) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407546245291) (lf 6789149491433807593480) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10403111059) (lf 810733704162213916) (lf 909820590197129258) (lf 10403111059)) (node (lf 12148170899) (lf 1116978477951549468) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 1130525561388253192) (lf 5704933443) (lf 5704933443)) (node (lf 2007253) (lf 7453205258689818394636) (lf 2007253) (lf 2007253))) (node (node (lf 101715631349911) (lf 1053942375476805643) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416639129) (lf 8265096207105371308084) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224275530) (lf 1130514567479771162) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 7453205263087864905748) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 1117018059967332363) (lf 6375596055) (lf 6375596055)) (node (lf 11953940561512599404548) (lf 9150548933142830039098) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 1103492972131467326) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 7453313350578433622038) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 738675004505620506) (lf 1106053)) (node (lf 1335331) (lf 8486204919017992585240) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 8412679180088710447180) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603336999258325028) (lf 1103496271471706186) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887652997285959254020) (lf 3342703) (lf 7674755351953225105444) (lf 9887652997285959254020)) (node (lf 10994736881380184383498) (lf 7527046286976412385308) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5436465227) (lf 9150639022727563657306) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 8191246156226359771144) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516339626117) (lf 819749699509993516) (lf 7674755362948341383224) (lf 99516339626117)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 1130525561656688652) (lf 14832803989) (lf 14832803989)) (node (lf 8121032761) (lf 8191120057635816423436) (lf 8121032761) (lf 8121032761))) (node (node (lf 50031738707987) (lf 963882479772155980) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078634) (lf 1026919679543509044) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305045) (lf 1103483074916057126) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 855765297221992468) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3457357) (lf 7674737332057157451802) (lf 1089541)) (node (lf 1351717) (lf 7527091320773662916632) (lf 1351717) (lf 1351717)) (node (lf 14027382921) (lf 9150639015030982262860) (lf 14027382921) (lf 14027382921)) (node (lf 108203214782563297027211302) (lf 6124949611188743929864) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 647179) (lf 3416479) (lf 8191183122324250886182) (lf 647179)) (node (lf 24741897609229) (lf 7896026204447548293148) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1117018060370149476) (lf 16040714443) (lf 16040714443)) (node (lf 15973843152) (lf 7453151215494289850380) (lf 15973843152) (lf 15973843152))) (node (node (lf 84023517546408279848181766) (lf 819754097556504628) (lf 909835983359918150) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 8412724198492798189612) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1130517865612050452) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884494345342271550) (lf 7674737324360576057356) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15944730714125) (lf 1117009265149542484) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 8265096208204882935862) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451407) (lf 1130517867088445482) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195173) (lf 7674737328758622568468) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 7453340377673756033056) (lf 13221601413)) (node (lf 125905692565637) (lf 918817895323631640) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416439491) (lf 9150611997831264501844) (lf 120410416439491) (lf 120410416439491)) (node (lf 197919140266084) (lf 8191029983444245594120) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10805715081) (lf 963853888912556043) (lf 1071950177184907306) (lf 10805715081)) (node (lf 20401496108) (lf 9150548916650155622428) (lf 20401496108) (lf 20401496108)) (node (lf 15101206733) (lf 137997836484616) (lf 15101206733) (lf 15101206733)) (node (lf 2023651) (lf 693631311650439180) (lf 2023651) (lf 2023651))) (node (node (lf 18143619751945) (lf 98964502642699) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772813337) (lf 8633895980591412068404) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101239449) (lf 134700241584150) (lf 15101239449) (lf 15101239449)) (node (lf 3514795) (lf 6051225691885624573972) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084564) (lf 1026943869671735392) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235326147) (lf 9150620988537844842550) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457250336) (lf 16845176880) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457325) (lf 6272631657866327261206) (lf 3457325) (lf 3457325)))) (node (node (node (lf 145136138895364) (lf 3506533) (lf 7305676355290286866468) (lf 145136138895364)) (node (lf 12416508069) (lf 9150566928849641881624) (lf 12416508069) (lf 12416508069)) (node (lf 130306155323595) (lf 1008923972731666518) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234498250) (lf 8191102041038283653128) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14161240211) (lf 918820095219302428) (lf 101162049536048) (lf 14161240211)) (node (lf 12550824099) (lf 8412526040109193527340) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 1130484879725854732) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7010501415318493364236) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 100064014286859) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 954862085505450036) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350219) (lf 1130534358689366042) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 7231862348601457147924) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777241) (lf 1053968765970890854) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295802051) (lf 9150566947541339553850) (lf 14295802051) (lf 14295802051)) (node (lf 6913024067) (lf 134702925938750) (lf 6913024067) (lf 6913024067)) (node (lf 3408183) (lf 7674728322658879438870) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 7674755344256643710998) (lf 155653)) (node (lf 1297089471455658008) (lf 1117021358502264843) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 15369674949) (lf 9150611983537613340730) (lf 15369674949) (lf 15369674949)) (node (lf 15369789603) (lf 1130517868833275972) (lf 15369789603) (lf 15369789603))) (node (node (lf 1138699) (lf 3309929) (lf 855774093315014692) (lf 1138699)) (node (lf 12349391012) (lf 9150593950447406153752) (lf 12349391012) (lf 12349391012)) (node (lf 114912724033677) (lf 9150639020528540401750) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941739) (lf 8191120055436793167880) (lf 1941739) (lf 1941739))) (node (node (lf 46732801155093) (lf 981870490002604060) (lf 999910174259494960) (lf 46732801155093)) (node (lf 1387139475112869924) (lf 8043600165833586163756) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569923) (lf 1103475376589717516) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 6789149493632830849036) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876937) (lf 981886979388424203) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 8265123228703135580212) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1130525562998865952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 7453232284685629177876) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138823) (lf 3227975) (lf 7674593216869081333786) (lf 1138823)) (node (lf 6644097059) (lf 7527046284777389129752) (lf 6644097059) (lf 6644097059)) (node (lf 15503777987) (lf 981896877409255500) (lf 15503777987) (lf 15503777987)) (node (lf 1099008066820260004) (lf 1130534361910591562) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95118293082253) (lf 3473779) (lf 7231889380094826070054) (lf 95118293082253)) (node (lf 129205167038635) (lf 9150359765465805717532) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 1648386740300070990) (lf 5534689831825006821388) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 7822230220957885309074) (lf 981879286095626284) (lf 999900279326097464) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 918828890439909420) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 1130494775867523092) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056379) (lf 999876089398820876) (lf 2056379) (lf 2056379))) (node (node (lf 120407060603027) (lf 1053954470104891403) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 1116991672091082804) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1103492970520854566) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 7674674278363839266836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 936833391868379162) (lf 1409392645)) (node (lf 11611185315) (lf 819738703521300504) (lf 11611185315) (lf 11611185315)) (node (lf 1712265) (lf 9150548947436481200212) (lf 1712265) (lf 1712265)) (node (lf 135805726941351) (lf 7674476113383164837896) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 702645114081869848) (lf 7674728331454972461094) (lf 1433745)) (node (lf 129753983303844) (lf 9150422815860589019164) (lf 129753983303844) (lf 129753983303844)) (node (lf 1712209) (lf 1130480481410842632) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 5682272791614206427148) (lf 974899) (lf 974899))) (node (node (lf 963853893275631750) (lf 954862086377865268) (lf 936859780147445834) (lf 963853893275631750)) (node (lf 105015642742935) (lf 9150611975841031946284) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1130494776001740822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 8781559983183671934988) (lf 3187075) (lf 3187075))) (node (node (lf 1279038238836817932) (lf 1008923970718318603) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1556640) (lf 963870384271835190) (lf 1556640) (lf 1556640)) (node (lf 123710025195727) (lf 134702925594672) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 936830093333495828) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73735) (lf 3473755) (lf 8191264183819008819232) (lf 73735)) (node (lf 1324114368157466630) (lf 8634031073187070640152) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8634058123378647646346) (lf 1053958869493825620) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076604459) (lf 6051252706886319079432) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1543675923) (lf 1026904287253135384) (lf 7453340383171314171946) (lf 1543675923)) (node (lf 3959857203) (lf 1008892086894460956) (lf 3959857203) (lf 3959857203)) (node (lf 1843409) (lf 1103489669972656136) (lf 1843409) (lf 1843409)) (node (lf 2056371) (lf 693631315408535564) (lf 2056371) (lf 2056371))) (node (node (lf 10330320810210796666888) (lf 963870381587218443) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1405189058262908980) (lf 8633913994989921583156) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1843353) (lf 1130496975293464602) (lf 1843353) (lf 1843353)) (node (lf 3260681) (lf 7453178241490100633620) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 1117015860944044043) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 8043699252721969889338) (lf 15235375299) (lf 15235375299)) (node (lf 123710025113761) (lf 1130514569493037112) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 7453232285785140805654) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3211583) (lf 6051252716781923729434) (lf 155659)) (node (lf 123705863938193) (lf 128652189614186) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182341) (lf 9150639005135377612858) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 1130514570432561222) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 3457387) (lf 7453313358275015016484) (lf 614411)) (node (lf 12349374600) (lf 9150620972045170425880) (lf 12349374600) (lf 12349374600)) (node (lf 130305886822541) (lf 8486511200076538052698) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941733) (lf 7305766411889671651336) (lf 1941733) (lf 1941733))) (node (node (lf 83418980840614172431630340) (lf 1053928084040663068) (lf 7674728341350577111096) (lf 83418980840614172431630340)) (node (lf 1387139475112755220) (lf 819749698637578284) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 186922681647172) (lf 1130507969470382092) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130791) (lf 8781397853597086302220) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458905) (lf 1035930178205564986) (lf 12416458905) (lf 12416458905)) (node (lf 1414164371814629402) (lf 981883683269722164) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029609626) (lf 1130507971080994852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 765693303735009300) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3162443) (lf 7453250302382673575962) (lf 1204363)) (node (lf 15235063971) (lf 774702707247513624) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 9150593979034708475980) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 1130534362313244752) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3375481) (lf 891803990382477350) (lf 112711552966797)) (node (lf 8633859947400709554314) (lf 7896017197248293535772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 9150639026026098540640) (lf 7449862223) (lf 7449862223)) (node (lf 16040943791) (lf 6124985642184786214924) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 1053936877918584843) (lf 7674755366246876266558) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 8265105209906579554348) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134423) (lf 137998641790996) (lf 14430134423) (lf 14430134423)) (node (lf 2007261) (lf 8191183108030599725068) (lf 2007261) (lf 2007261))) (node (node (lf 981870491076804746) (lf 112159515197516) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1432179320012849182) (lf 9150422830154240180278) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 53332690034767) (lf 1130534359494672422) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522845) (lf 7674701299961603538964) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 7453232291282698944544) (lf 4630683653)) (node (lf 125906229436579) (lf 9150422813661565763608) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 9150566961834990714964) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720846502) (lf 7453151213295266594824) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433735) (lf 819738704393715736) (lf 8191264187117543702566) (lf 1433735)) (node (lf 12819226795) (lf 8043735265026314502172) (lf 12819226795) (lf 12819226795)) (node (lf 1513262256791076940) (lf 1130485978969063432) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1666396739890462770) (lf 7305586270103599759372) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1253401) (lf 1008905279020367883) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 1035922480751755308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843415) (lf 1130504671606538262) (lf 1843415) (lf 1843415)) (node (lf 3252619) (lf 6124994653782087483412) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682651) (lf 1008926172627337306) (lf 121506840682651) (lf 121506840682651)) (node (lf 4765294659) (lf 981884782781349942) (lf 4765294659) (lf 4765294659)) (node (lf 123160269373646) (lf 138001997414448) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195179) (lf 6272586621870053474326) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 3342687) (lf 6789149506826970382372) (lf 1122439)) (node (lf 15503515811) (lf 8265105198911463276568) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 8486484176279750525014) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630361895557480490) (lf 7453223270889304653832) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10403094675) (lf 83571339624459) (lf 7674737340853250474026) (lf 10403094675)) (node (lf 12282405043) (lf 1035913684658733084) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1130514566271811592) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 7010483400919983849484) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715094462613) (lf 1008906381418037302) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515703) (lf 8486421107193269551156) (lf 1515703) (lf 1515703)) (node (lf 1794139) (lf 1130511268944838682) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7010483405318030360596) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 123154631475296) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 954865384040333370) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101206689) (lf 1130511271360757822) (lf 15101206689) (lf 15101206689)) (node (lf 3375413) (lf 8191120063133374562326) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 7305631313796454940698) (lf 548883)) (node (lf 15100813465) (lf 6346382606463792283672) (lf 15100813465) (lf 15100813465)) (node (lf 56630687883331) (lf 9150539935839179931724) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731139018789) (lf 134703462809670) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 3244399) (lf 7674728330355460833316) (lf 1663115)) (node (lf 58827831861283) (lf 1116976278928293912) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854109071898132620) (lf 1026940570264436826) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 7453367386077380771848) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339658901) (lf 85771236130844) (lf 7674737348549831868472) (lf 99516339658901)) (node (lf 1098979476296319124) (lf 8633913990591875072044) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14295916741) (lf 1103492968776024076) (lf 14295916741) (lf 14295916741)) (node (lf 16577781943) (lf 7305676342096147333132) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 1116994971498381370) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 9150593965840568942644) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 1130496976098770982) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 7305676346494193844244) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3342667) (lf 7453340374375221149722) (lf 1597587)) (node (lf 12013887651) (lf 8633886957998994522136) (lf 12013887651) (lf 12013887651)) (node (lf 1630405) (lf 1026932873683042380) (lf 1630405) (lf 1630405)) (node (lf 65427989127207) (lf 5460866824533992112136) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7527046286980976582794) (lf 3539321) (lf 7305739406784581795878) (lf 7527046286980976582794)) (node (lf 1417261) (lf 9150395794262824747036) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 1035953267077333092) (lf 16040730831) (lf 16040730831)) (node (lf 16040960209) (lf 7010429357724455305228) (lf 16040960209) (lf 16040960209))) (node (node (lf 84022336846697872777953286) (lf 94566456066059) (lf 7674755369545411149892) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 8412697176895033917484) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650839) (lf 1130512368053829652) (lf 16577650839) (lf 16577650839)) (node (lf 8523735103) (lf 7305793435686459179020) (lf 8523735103) (lf 8523735103))) (node (node (lf 1286173) (lf 1008922874092453972) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 9150503894947532996662) (lf 12819325111) (lf 12819325111)) (node (lf 69825498701855) (lf 1130512369530224682) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277089) (lf 882786897804951572) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 891800691847594016) (lf 11074084997)) (node (lf 12148056197) (lf 8412634115505134338072) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385788735498) (lf 8634085149367948017748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870067985174806694) (lf 6272568599774962565128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 918817896196046872) (lf 891806189405732906) (lf 9731940489)) (node (lf 16040583343) (lf 8634031075386093895708) (lf 16040583343) (lf 16040583343)) (node (lf 15101206735) (lf 1103473177297993736) (lf 15101206735) (lf 15101206735)) (node (lf 2007251) (lf 6051225687487578062860) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768329) (lf 1053941275965161483) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 7896026217641687826484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761433) (lf 1130514567211335702) (lf 1761433) (lf 1761433)) (node (lf 3350935) (lf 7453160227091591118868) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 119855223881735) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 1008906380545622070) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 134705073340464) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326251) (lf 6125039690877872898070) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3391845) (lf 765702099828031524) (lf 1122313)) (node (lf 127005875298467) (lf 963853891597418520) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 8486511197877514797142) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962059) (lf 7010510420318724866056) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013723795) (lf 819740897712504843) (lf 8781559999676346351658) (lf 12013723795)) (node (lf 12550856883) (lf 7527082324569524437036) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 134699302060040) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 8191075021639542636556) (lf 2007221) (lf 2007221))) (node (node (lf 10805780631) (lf 1053942377691824182) (lf 10805780631) (lf 10805780631)) (node (lf 1515701) (lf 8412670159695316156468) (lf 1515701) (lf 1515701)) (node (lf 1558297154224275482) (lf 1130517866014703642) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 7674566191972782178324) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 1117018061242564708) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565910645915652) (lf 8265123232001670463546) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181475939) (lf 1130514569895690302) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 828744801788035094) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 7453223280784909303834) (lf 1138821)) (node (lf 2617548835) (lf 8633778871607937433624) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504384708614) (lf 9150548943038434689100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1603338648727093284) (lf 1130517869235929162) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 9887797112474035109892) (lf 3482023) (lf 8191264186018032074788) (lf 9887797112474035109892)) (node (lf 10994736881380117200906) (lf 7822194192156302082076) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465223) (lf 1053962168028708954) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291535) (lf 8781541966586139164680) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108525670533) (lf 837764098019508268) (lf 8191264197013148352568) (lf 117108525670533)) (node (lf 31339772796967) (lf 8043699245025388494892) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295802005) (lf 1130534357749841932) (lf 14295802005) (lf 14295802005)) (node (lf 1693419988264484920) (lf 765688909446594572) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 85231410240267290920763402) (lf 1008918476045942860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004372998078618) (lf 9150620987438333214772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305037) (lf 1130504672680280102) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 882786895388868628) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3490125) (lf 7674755346455666966554) (lf 872488965)) (node (lf 55528894341157) (lf 8264961083723387158552) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630345) (lf 1053954471447314508) (lf 1630345) (lf 1630345)) (node (lf 131407143526599) (lf 6272523563778688778248) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 3359103) (lf 828753597881057318) (lf 647199)) (node (lf 26941055082509) (lf 8264961085922410414108) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 9150639029324633423974) (lf 14966972615) (lf 14966972615)) (node (lf 1949904) (lf 7674512144379207122956) (lf 1949904) (lf 1949904))) (node (node (lf 84023517546408279781031942) (lf 837768496066019380) (lf 8781560015069509140550) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 8634085127377715462188) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 1130525562193559572) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040505) (lf 891789699013197836) (lf 1040505) (lf 1040505))) (node (node (lf 18143888187405) (lf 116556688949259) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844192430) (lf 9150539923744552026166) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364418639) (lf 1130525563669954602) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 7674755343157132083220) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 7453367399271520305184) (lf 11074183301)) (node (lf 125906229436549) (lf 8043735262827291246616) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314768067) (lf 1026937271729553492) (lf 129207314768067) (lf 129207314768067)) (node (lf 1621361843598311524) (lf 6125012661583527231496) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 14026940553) (lf 981868287690473483) (lf 7305739408983605051434) (lf 14026940553)) (node (lf 20401496108) (lf 9150566931048665137180) (lf 20401496108) (lf 20401496108)) (node (lf 1712333) (lf 1103483072902791176) (lf 1712333) (lf 1712333)) (node (lf 2023635) (lf 6789095450437302304780) (lf 2023635) (lf 2023635))) (node (node (lf 31338296188949) (lf 98965375664180) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524279136309) (lf 9150404814656219037748) (lf 66524279136309) (lf 66524279136309)) (node (lf 2040021) (lf 1130534358420930582) (lf 2040021) (lf 2040021)) (node (lf 3383707) (lf 6125012668180596998164) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489084556) (lf 1035951066443415563) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624729795) (lf 1035927978309894198) (lf 13624729795) (lf 13624729795)) (node (lf 15101321437) (lf 1130507972423172152) (lf 15101321437) (lf 15101321437)) (node (lf 3506477) (lf 7305649325995941199894) (lf 3506477) (lf 3506477)))) (node (node (node (lf 145137145552902) (lf 3539301) (lf 7453250307880231714852) (lf 145137145552902)) (node (lf 11208532105) (lf 981868290106933272) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082829) (lf 9150611998930776129622) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234498218) (lf 8781397851398063046664) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7748434236364146507923) (lf 954848888546885643) (lf 909831583300042800) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 8486313016404165951532) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 1130485979237498892) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7453223273088327909388) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954912905) (lf 954865381221548043) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614280857) (lf 8043744285419708792884) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610379350171) (lf 1130496975696117792) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 7453223277486374420500) (lf 3260687) (lf 3260687))) (node (node (lf 1297054836638056472) (lf 1117019159478976523) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 15369543875) (lf 981886981804605498) (lf 15369543875) (lf 15369543875)) (node (lf 6913024035) (lf 138001460822078) (lf 6913024035) (lf 6913024035)) (node (lf 3424567) (lf 7453376400973216923670) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 8191264178321450680342) (lf 286725)) (node (lf 88521223381137) (lf 1117021359777448042) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295801989) (lf 1026922978078392378) (lf 14295801989) (lf 14295801989)) (node (lf 15772475619) (lf 1103503967650562116) (lf 15772475619) (lf 15772475619))) (node (node (lf 106507) (lf 3342697) (lf 909817289648767012) (lf 106507)) (node (lf 11141415048) (lf 1008889887871205400) (lf 11141415048) (lf 11141415048)) (node (lf 121510062301325) (lf 1053959969005453398) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726117) (lf 909801896485978120) (lf 15906726117) (lf 15906726117))) (node (node (lf 46732801187861) (lf 1008892084880637963) (lf 111057654333488) (lf 46732801187861)) (node (lf 1387139475112869908) (lf 8264961094718503436332) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569875) (lf 1130496974353940492) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7305658327697637818380) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 981886982677020730) (lf 12416393365) (lf 12416393365)) (node (lf 34638576050203) (lf 8412697181293080428596) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1130534359092019232) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 7674593213570546450452) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3260743) (lf 765696602269892634) (lf 1204359)) (node (lf 11208532131) (lf 7822194189957278826520) (lf 11208532131) (lf 11208532131)) (node (lf 14430101703) (lf 8412724216084984234060) (lf 14430101703) (lf 14430101703)) (node (lf 1099004218327990436) (lf 1130525566220091472) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112710479126669) (lf 3506547) (lf 7305676356389798494246) (lf 112710479126669)) (node (lf 102816082649251) (lf 774704906270769180) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 1026943868799320160) (lf 7449731147) (lf 7449731147)) (node (lf 13503584176538450182222) (lf 5682263784414951669772) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7822230218758660702340) (lf 1008900880973791243) (lf 1071957873766760504) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 8265096202707324796972) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 1103475377126588436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056429) (lf 76972793659404) (lf 2056429) (lf 2056429))) (node (node (lf 120409073885339) (lf 1053954472319729740) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148511) (lf 8043618185729653817398) (lf 34638576148511) (lf 34638576148511)) (node (lf 8265136760400524181660) (lf 1130514568285077542) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391773) (lf 828743702276407316) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3260753) (lf 7231862355198526914592) (lf 2483134469)) (node (lf 12148056227) (lf 8043618169236979400728) (lf 12148056227) (lf 12148056227)) (node (lf 114362498449544) (lf 963886876946251860) (lf 114362498449544) (lf 114362498449544)) (node (lf 131407143297191) (lf 5682263782215928414216) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 774702708119928856) (lf 7453376409769309945894) (lf 1695889)) (node (lf 129753983303820) (lf 8265060165114212745244) (lf 129753983303820) (lf 129753983303820)) (node (lf 1513262256791076940) (lf 1103463281693196296) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 811091) (lf 6272568601973985820684) (lf 811091) (lf 811091))) (node (node (lf 7896026202252887867526) (lf 963869282075574283) (lf 8781587038866296668234) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 1026915281496997932) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101255893) (lf 1130496975025029142) (lf 15101255893) (lf 15101255893)) (node (lf 3195139) (lf 1071933684510949388) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305586188) (lf 1035945568885194763) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12752191648) (lf 8265123229802647207990) (lf 12752191648) (lf 12752191648)) (node (lf 122610245099727) (lf 138001460478000) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309863) (lf 5903651740395191353366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3490139) (lf 8781559994178788212768) (lf 188423)) (node (lf 1324114369164140550) (lf 9150539907251877609496) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8634058124478159274122) (lf 1117009264277127252) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545429098570) (lf 7453205256490795139080) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1812111379) (lf 1053925885017407512) (lf 7305793452179133595690) (lf 1812111379)) (node (lf 3959873587) (lf 9150611967044938924060) (lf 3959873587) (lf 3959873587)) (node (lf 15101206673) (lf 1103490769484300296) (lf 15101206673) (lf 15101206673)) (node (lf 1859795) (lf 8781343810401557757964) (lf 1859795) (lf 1859795))) (node (node (lf 10330428900450345598996) (lf 981884780365135883) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416639157) (lf 9150422829054728552500) (lf 12416639157) (lf 12416639157)) (node (lf 16711950489) (lf 137999044444186) (lf 16711950489) (lf 16711950489)) (node (lf 3293449) (lf 7674539170375017906196) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 1117015862219309152) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 9150503897146556252218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305041) (lf 1130517868027969592) (lf 15101305041) (lf 15101305041)) (node (lf 3260721) (lf 765694403246637078) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3244351) (lf 6125039693076896153626) (lf 286731)) (node (lf 15100813469) (lf 136348502573176) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172895966150788) (lf 1053944575842664506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 1103496271203270726) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 3506539) (lf 7674674287159932289060) (lf 1155211)) (node (lf 1400875) (lf 1035911485635477528) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 9150593986731289870426) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941709) (lf 7453340364479616499720) (lf 1941709) (lf 1941709))) (node (node (lf 99516071190675) (lf 1116978477548142603) (lf 8191237175415384080440) (lf 99516071190675)) (node (lf 99517816152213) (lf 7527109346167288709164) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922681647124) (lf 1103489670241091596) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130775) (lf 765688905688498188) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393353) (lf 1053944576446644282) (lf 12416393353) (lf 12416393353)) (node (lf 1414164371814563866) (lf 8412724202890844700724) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224362949183415074970) (lf 1130514568150859812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 6789167512429386874900) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3195211) (lf 909811792090628122) (lf 1335435)) (node (lf 11476983971) (lf 8264952076524132401176) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1008918475173527628) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273482311) (lf 134705073422430) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 909818389160394790) (lf 6346382602072256233604)) (node (lf 8633913991695816810634) (lf 8264952078723155656732) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 1053965466563592288) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 6272559594774731063308) (lf 16040911055) (lf 16040911055))) (node (node (lf 30238247673875) (lf 1053936880133685292) (lf 8191264200311683235902) (lf 30238247673875)) (node (lf 105015777091763) (lf 9150548925446248644652) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967038151) (lf 1130504671472320532) (lf 14967038151) (lf 14967038151)) (node (lf 1941725) (lf 828739304229896204) (lf 1941725) (lf 1941725))) (node (node (lf 981886983818403978) (lf 963886874261880843) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1432213954964701214) (lf 8043699250522946633782) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 69825498701915) (lf 138000118186026) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 8191210134026410508308) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 7674593220167616217120) (lf 4630814725)) (node (lf 12148121765) (lf 837753102030815256) (lf 12148121765) (lf 12148121765)) (node (lf 58829979639883) (lf 981901275455766612) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071983720075411622) (lf 5682272789415183171592) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695879) (lf 837753097467133963) (lf 8781559997477323096102) (lf 1695879)) (node (lf 16040452267) (lf 8265096193911231774748) (lf 16040452267) (lf 16040452267)) (node (lf 184724396580942) (lf 1130488177992351752) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023669) (lf 7453160222693544607756) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768341) (lf 1008905281906409524) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 9150638997438796218412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950551) (lf 1130507970141470742) (lf 16711950551) (lf 16711950551)) (node (lf 3285391) (lf 6272568606372032331796) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 1053962168901124186) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 8412724203990356328502) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340878) (lf 134703730999344) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244331) (lf 6789095455934860443670) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 3440993) (lf 7453232293481722200100) (lf 1237127)) (node (lf 12282355879) (lf 8412679151501408124952) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 9150566962934502342742) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245347) (lf 8191093033839028895752) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 12013707411) (lf 774704907143184412) (lf 7674755355251759988778) (lf 12013707411)) (node (lf 12550840499) (lf 9150638988642703196188) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1130517864806744072) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 7231844329804901122060) (lf 2040053) (lf 2040053))) (node (node (lf 10268893333) (lf 1026920779927552054) (lf 10268893333) (lf 10268893333)) (node (lf 12416639129) (lf 9150503893848021368884) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 1130512368456482842) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7231844334202947633172) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 1053967664244621323) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 8043744288718243676218) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714698912) (lf 1103490773108179006) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391797) (lf 891795194289455126) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 7453205266386399789082) (lf 548899)) (node (lf 15100813457) (lf 6715317487938654404632) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 954875279644983372) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603338648727339076) (lf 1103512763877933126) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1155085) (lf 3285391) (lf 7453376408669798318116) (lf 1155085)) (node (lf 10994520700901422022666) (lf 6641602571436743295004) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898083468) (lf 9150621008329054142554) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 7674728314962298044424) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525703317) (lf 810742494416699403) (lf 891813888269008952) (lf 117108525703317)) (node (lf 1098977826827436180) (lf 9150422824656682041388) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14295916693) (lf 1130514566540247052) (lf 14295916693) (lf 14295916693)) (node (lf 16577650871) (lf 7453250294686092181516) (lf 16577650871) (lf 16577650871))) (node (node (lf 32437673615379) (lf 102263037575179) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015911211163) (lf 1008905281033994292) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 134701314867238) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 7453250299084138692628) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597603) (lf 3375437) (lf 7453367395972985421850) (lf 1597603)) (node (lf 15235113123) (lf 9150395792063801491480) (lf 15235113123) (lf 15235113123)) (node (lf 13356277897) (lf 9150621000632472748108) (lf 13356277897) (lf 13356277897)) (node (lf 57731273252903) (lf 5534653800828964536328) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 7453313359374526644262) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 810733703289798684) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 9150639028225121796196) (lf 13893198023) (lf 13893198023)) (node (lf 15973843152) (lf 7231790286609372577804) (lf 15973843152) (lf 15973843152))) (node (node (lf 84023517438318590189256710) (lf 94567329153068) (lf 7674755370644922777670) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 9150566939844758159404) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631495) (lf 1103492969312894996) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523604031) (lf 7453367388276404027404) (lf 8523604031) (lf 8523604031))) (node (node (lf 18143888236565) (lf 1053958868151468043) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 918834387998048310) (lf 12819325103) (lf 12819325103)) (node (lf 52232909938767) (lf 1103492970789290026) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293473) (lf 8781532965983954173972) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 909815090625511456) (lf 10000375941)) (node (lf 15369412773) (lf 8486421091800106762264) (lf 15369412773) (lf 15369412773)) (node (lf 120410416455883) (lf 9150593983432754987092) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 7231799291609604079624) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 954846689523597323) (lf 909820588183650346) (lf 10805715085)) (node (lf 20401496108) (lf 9150539909450900865052) (lf 20401496108) (lf 20401496108)) (node (lf 1712335) (lf 1130494775062216712) (lf 1712335) (lf 1712335)) (node (lf 2007219) (lf 6125012663782550487052) (lf 2007219) (lf 2007219))) (node (node (lf 31338296188951) (lf 1116991671687872523) (lf 31338296188951) (lf 31338296188951)) (node (lf 9076653868811560468630) (lf 8264961099116549947444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711868569) (lf 1130517865746268182) (lf 16711868569) (lf 16711868569)) (node (lf 3416479) (lf 675621314945531924) (lf 3416479) (lf 3416479))) (node (node (lf 121506572181645) (lf 119856096591962) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 9150611981338590085174) (lf 13624713411) (lf 13624713411)) (node (lf 6510338081) (lf 138003608223792) (lf 6510338081) (lf 6510338081)) (node (lf 3375405) (lf 6272613643467817746454) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1188963496369373188) (lf 3424613) (lf 6789167521225479897124) (lf 1188963496369373188)) (node (lf 127005875364007) (lf 8265123213309972791320) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495237412451287052) (lf 8634085150467459645526) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962027) (lf 7305658325498614562824) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161207443) (lf 819740903416971292) (lf 891813885987192880) (lf 14161207443)) (node (lf 12282388643) (lf 7822230229749414133804) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 137997836943368) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 6272631652368769122316) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 1116992771199516683) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 8486457135990288580660) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224209946) (lf 1130525562596212762) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 6272631656766815633428) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 125352782102539) (lf 1318945) (lf 1318945)) (node (lf 11953940565911115702276) (lf 8412697184591615311930) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6778806307) (lf 1130517868430622782) (lf 6778806307) (lf 6778806307)) (node (lf 3522869) (lf 7453340372176197894166) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 6272640667264605274138) (lf 1204357)) (node (lf 2885984291) (lf 9150287705672744402968) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511622) (lf 963882478899740748) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 125909316706469) (lf 1130525565817438282) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887797121270128132100) (lf 3359091) (lf 936838889426518052) (lf 9887797121270128132100)) (node (lf 102816082665643) (lf 7895981168451274506268) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 1117012562812010586) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538450182222) (lf 7674755336560062316552) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117110136348821) (lf 918828887084204043) (lf 909828286778523704) (lf 117110136348821)) (node (lf 34638441930791) (lf 8265060173910305767468) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 1130485979774369812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437688) (lf 8781415867995595816972) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85232590831888008332066826) (lf 1026932871938015243) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004372998013082) (lf 1035926878798266420) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101304989) (lf 1103486373450989606) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 909808493555744788) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3539277) (lf 8191264180520473935898) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 8412535036313332006936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1712325) (lf 1117004866230616140) (lf 1712325) (lf 1712325)) (node (lf 131407143526567) (lf 630578717843881992) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1216014782356865030) (lf 3383707) (lf 8781478932684030279718) (lf 1216014782356865030)) (node (lf 1351104630041640972) (lf 9150404801462079504412) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1053968765098475622) (lf 16040714439) (lf 16040714439)) (node (lf 1933520) (lf 8191020978444014092300) (lf 1933520) (lf 1933520))) (node (node (lf 118209782161559) (lf 918833285130780683) (lf 8781587036667273412678) (lf 118209782161559)) (node (lf 105015642841255) (lf 9150593961442522431532) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 1130534358286712852) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040481) (lf 8781541968785162420236) (lf 1040481) (lf 1040481))) (node (node (lf 10477894764999764770828) (lf 116557561708628) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819308705) (lf 954863185017077814) (lf 12819308705) (lf 12819308705)) (node (lf 69825364418591) (lf 138000118644778) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162407) (lf 8191264177221939052564) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 8191237162221244547104) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 8265096191712208519192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043708269824413548682) (lf 9150621005030519259220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 197920146923622) (lf 6272586614173472079880) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 14027071633) (lf 981868290979348504) (lf 7453313361573549899818) (lf 14027071633)) (node (lf 2490417) (lf 8412724189696705167388) (lf 2490417) (lf 2490417)) (node (lf 14027432081) (lf 1130504670667014152) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603))) (node (node (lf 31337759285257) (lf 837769595577647158) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 819754096684089396) (lf 66524279136281) (lf 66524279136281)) (node (lf 1745049) (lf 1130491477735243802) (lf 1745049) (lf 1745049)) (node (lf 3178761) (lf 6272586620770541846548) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 1053965465221333003) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161600707) (lf 9150639002936354357302) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 1103489673193881656) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522861) (lf 7453223278585886048278) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122437) (lf 3457383) (lf 765702103586127908) (lf 1122437)) (node (lf 12416508041) (lf 8412724187497681911832) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 1026938371241181270) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 765686706665242632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 954848892238331932) (lf 909834881834975280) (lf 1220629)) (node (lf 6863008549520194945170) (lf 9150395803058917769260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698602707) (lf 1130488178260787212) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 8191093036038052151308) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349909) (lf 954865384912748602) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515673) (lf 8265105214304626065460) (lf 1515673) (lf 1515673)) (node (lf 121510733373595) (lf 1130507970812559392) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 738671709728833556) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884652056) (lf 1117019160754192486) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 125908377182403) (lf 9150593969139103825978) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 1103490773510832196) (lf 15504023779) (lf 15504023779)) (node (lf 3227961) (lf 7674737329858134196246) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 909809595080851478) (lf 548869)) (node (lf 10805813401) (lf 128651921178730) (lf 10805813401) (lf 10805813401)) (node (lf 15369543813) (lf 9150620990736868098106) (lf 15369543813) (lf 15369543813)) (node (lf 15504007363) (lf 1130525565414785092) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 3359083) (lf 90166933192740) (lf 221195)) (node (lf 101166211170440) (lf 9150611964845915668504) (lf 101166211170440) (lf 101166211170440)) (node (lf 130306155323533) (lf 1117010363788755030) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 7305739390291907379208) (lf 15906726093) (lf 15906726093))) (node (node (lf 83417800140907063963435012) (lf 1008892087766876188) (lf 1071967769371164720) (lf 83417800140907063963435012)) (node (lf 11363446580124630417428) (lf 8633895976193365557292) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8043744303020015894674) (lf 137998104920076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 7453232280287582666764) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349897) (lf 1008908580441292858) (lf 101715631349897) (lf 101715631349897)) (node (lf 32439015923739) (lf 8634058110177997701172) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 1130496975964553252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 8191102047635353419796) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3293511) (lf 6789167515727921758234) (lf 1335431)) (node (lf 11476967587) (lf 8633850929201975492632) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 8486511192379956658252) (lf 15503843527) (lf 15503843527)) (node (lf 9003074083391570215076) (lf 134704133898320) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552868493) (lf 3539315) (lf 7453250308979743342630) (lf 112711552868493)) (node (lf 129205167055019) (lf 6715425576528734748700) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (node (lf 16040943847) (lf 5903624713299868942348) (lf 16040943847) (lf 16040943847))) (node (node (lf 7822230220957683957892) (lf 1008900883859898412) (lf 7453376422963449479230) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 9150539918246993887276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419007622332438) (lf 1130496974890811412) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056413) (lf 7305739392490930634764) (lf 2056413) (lf 2056413))) (node (node (lf 120409073868947) (lf 1117004865827602443) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 8264979114614571089974) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 1130517866820010022) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 7231979442191768993812) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 7453223284083444187168) (lf 4630618117)) (node (lf 15369281699) (lf 8264979098121896673304) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 8265123246295321624660) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 6124985639985762959368) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 810731505138958360) (lf 7674737338654227218470) (lf 1433739)) (node (lf 129753983254668) (lf 9150503880653881835548) (lf 129753983254668) (lf 129753983254668)) (node (lf 1513262256791076940) (lf 1130484879457419272) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 811059) (lf 6789077436038792790028) (lf 811059) (lf 811059))) (node (node (lf 963870386017198214) (lf 981883680853491723) (lf 999910174930747466) (lf 963870386017198214)) (node (lf 135802505322647) (lf 8634112148975479734316) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761493) (lf 134700241125398) (lf 1761493) (lf 1761493)) (node (lf 3219847) (lf 5682272796012252938260) (lf 3219847) (lf 3219847))) (node (node (lf 88521223397525) (lf 1117010364661170262) (lf 88521223397525) (lf 88521223397525)) (node (lf 1507488) (lf 8412697182392592056374) (lf 1507488) (lf 1507488)) (node (lf 1008928926708973774) (lf 134703328297008) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326247) (lf 6051225692985136201750) (lf 3326247) (lf 3326247)))) (node (node (node (lf 319495) (lf 3539291) (lf 936836690403262496) (lf 319495)) (node (lf 10847144912192639614982) (lf 954846692342661144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 8265123247394833252438) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 6272631650169745866760) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1812127763) (lf 1116976278524854279) (lf 7453367404769078444074) (lf 1812127763)) (node (lf 3959840803) (lf 1026906485403975708) (lf 3959840803) (lf 3959840803)) (node (lf 1712273) (lf 1130512367248523272) (lf 1712273) (lf 1712273)) (node (lf 1859763) (lf 6051252709085342334988) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929301) (lf 981884783653765174) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639157) (lf 837768495193604148) (lf 12416639157) (lf 12416639157)) (node (lf 2039961) (lf 1130504671874973722) (lf 2039961) (lf 2039961)) (node (lf 3326217) (lf 6125039689778361270292) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 123154363039840) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8265096210403906191418) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 1130525564609478712) (lf 15101304993) (lf 15101304993)) (node (lf 3309873) (lf 7305676347593705472022) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3277119) (lf 6272613645666841002010) (lf 548875)) (node (lf 10805780625) (lf 136347898544139) (lf 10805780625) (lf 10805780625)) (node (lf 1630279) (lf 1116994970625966138) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1130517868967493702) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 3539307) (lf 828752498369429540) (lf 1269899)) (node (lf 32438613270563) (lf 9150638986443679940632) (lf 32438613270563) (lf 32438613270563)) (node (lf 8117504253868195217548) (lf 1008926171754922074) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941677) (lf 8781505937789120135176) (lf 1941677) (lf 1941677))) (node (node (lf 99516339626131) (lf 1116978478823964700) (lf 882806689014251576) (lf 99516339626131)) (node (lf 101716973625493) (lf 8043618180232095678508) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531270608053633044) (lf 1103490769752735756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 7010528436916257636364) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1053944576715079738) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 8486511179185817124916) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956382669815962) (lf 1103503965503078436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 7010528441314304147476) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3244363) (lf 7305739400187512029210) (lf 1597579)) (node (lf 12013854883) (lf 8412526029114077249560) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 8486529206778466173004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616135) (lf 138003608305758) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7010591501604692099110) (lf 7526974222789667537028)) (node (lf 8633913990596238000266) (lf 8412526031313100505116) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448519) (lf 1117015861346893920) (lf 14027448519) (lf 14027448519)) (node (lf 16040911023) (lf 666609713886167052) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836387863) (lf 1116987273641295883) (lf 909831585313407038) (lf 47830836387863)) (node (lf 101717107957927) (lf 963864886713696300) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038103) (lf 1130507970007253012) (lf 14967038103) (lf 14967038103)) (node (lf 137455329968348) (lf 8781478918390379118604) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 8043618171440365453450) (lf 981901273039798283) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1432213954964668446) (lf 8265060179407863906358) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 69825498701911) (lf 1130507971483648042) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211553) (lf 7305793440084505690132) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 7305676353091263610912) (lf 9463472261)) (node (lf 11611185285) (lf 7896125281440327368728) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 8412724220483030745172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108012517094375590) (lf 6051207670890045292552) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695919) (lf 837753102903230488) (lf 936839988938145830) (lf 1695919)) (node (lf 12819226791) (lf 8412670146501176623132) (lf 12819226791) (lf 12819226791)) (node (lf 184724396580940) (lf 1130491476527284232) (lf 184724396580940) (lf 184724396580940)) (node (lf 2056437) (lf 7674521151578461880332) (lf 2056437) (lf 2056437))) (node (node (lf 13745439023113) (lf 1026919677798285323) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 1053936879261270060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255833) (lf 1130512368188047382) (lf 15101255833) (lf 15101255833)) (node (lf 3293443) (lf 6789077440436839301140) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 1117012562409111563) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 8634085132875273601078) (lf 5033746499) (lf 5033746499)) (node (lf 122610177982670) (lf 138002265882672) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260715) (lf 7453178242589612261398) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3514795) (lf 7674593222366639472676) (lf 1368199)) (node (lf 15503581351) (lf 8486466127796380549144) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 981902374967394390) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245323) (lf 6272640657369000624136) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161191059) (lf 810733698323546123) (lf 8191264189316566958122) (lf 14161191059)) (node (lf 12148170915) (lf 1053928083168247836) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1103503963624030216) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 7305631306099873546252) (lf 2007269) (lf 2007269))) (node (node (lf 88520954929289) (lf 1035927979182309430) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622839) (lf 918833288486420532) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 1103492969715548186) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 7305631310497920057364) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 1117018060974129252) (lf 4228112407) (lf 4228112407)) (node (lf 11953868503918561476612) (lf 8265105217603160948794) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859683) (lf 1130512370872401982) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 909809593067372566) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457347) (lf 6272631660065350516762) (lf 77978150488493595035746308)) (node (lf 1008894837687255184) (lf 8412417942723020161048) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12027664488512300269574) (lf 8265105227498765598796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603338648727339044) (lf 1130534361642156102) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 42334217805837) (lf 3309935) (lf 7674737337554715590692) (lf 42334217805837)) (node (lf 10994736873683535806474) (lf 6715389547731715719196) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1695823) (lf 1035947769519194202) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7453376393276635529224) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 810742500255236140) (lf 8781541992974418231352) (lf 99516071190661)) (node (lf 1098979476296204436) (lf 837764097147093036) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832804037) (lf 1103503963892465676) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 7674611223571009454092) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 102263910547514) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 9150611980239078457396) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 137999849750566) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 828743699055116308) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 7453376403172240179226) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 810731504266543128) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712327) (lf 1035940072937799756) (lf 1712327) (lf 1712327)) (node (lf 61029808136231) (lf 6051162634893771505672) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 3219847) (lf 7674674288259443916838) (lf 253963)) (node (lf 26941055131661) (lf 7822239228152575868956) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1053967665586847844) (lf 14966972619) (lf 14966972619)) (node (lf 1949932) (lf 7305577262904345001996) (lf 1949932) (lf 1949932))) (node (node (lf 84023517546404981246148614) (lf 819754091852234763) (lf 8191264204709729747014) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 981879285223211052) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 1130514567077117972) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826438225983) (lf 7453376395475658784780) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 1117009263874179083) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 8043735279319965663286) (lf 12819292335) (lf 12819292335)) (node (lf 69825364451415) (lf 1130514568553513002) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326241) (lf 7453376399873705295892) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 7453313356075991760928) (lf 11074117765)) (node (lf 15369281669) (lf 9150503878454858579992) (lf 15369281669) (lf 15369281669)) (node (lf 129207314784459) (lf 1008922873220038740) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621361843598311524) (lf 7453160220494521352200) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 14026940557) (lf 954846693215076376) (lf 93465468076074) (lf 14026940557)) (node (lf 20401496108) (lf 954848891365916700) (lf 20401496108) (lf 20401496108)) (node (lf 15101206735) (lf 1130496974085505032) (lf 15101206735) (lf 15101206735)) (node (lf 2056439) (lf 6272586616372495335436) (lf 2056439) (lf 2056439))) (node (node (lf 31337759301641) (lf 1116991672963498036) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515577) (lf 8412535051706494795828) (lf 1515577) (lf 1515577)) (node (lf 1843413) (lf 1130525562327777302) (lf 1843413) (lf 1843413)) (node (lf 3449251) (lf 5903651739295679725588) (lf 3449251) (lf 3449251))) (node (node (lf 720662262378037388) (lf 1026943867054456843) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 1026920779055136822) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 16442523696) (lf 6510223393) (lf 6510223393)) (node (lf 3440941) (lf 7453205264187376533526) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1188963496369373188) (lf 3457381) (lf 7010528450110397169700) (lf 1188963496369373188)) (node (lf 8486322024707295297670) (lf 8412697165899917639704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 9150593984532266614870) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411765419) (lf 7453232278088559411208) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013756563) (lf 837755301926486044) (lf 909828284765110320) (lf 12013756563)) (node (lf 12282388627) (lf 8264952087519248678956) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 1103463281961631756) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 6789140486433576091660) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893321) (lf 1116992772475125814) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 9150539922645040398388) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 137999044902938) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 6789140490831622602772) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793625) (lf 125353654730852) (lf 53328528793625) (lf 53328528793625)) (node (lf 13758931139) (lf 8634058113476532584506) (lf 13758931139) (lf 13758931139)) (node (lf 7181492323) (lf 1130525565012131902) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 7453367393773962166294) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 6789149501329412243482) (lf 1335429)) (node (lf 2886000675) (lf 702645113209454616) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8265123241897275113548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497435301) (lf 134703731245130) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017453136196747268) (lf 3391859) (lf 765703199339659302) (lf 81000834017453136196747268)) (node (lf 129204361732267) (lf 8264916049926136627228) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 8486529217773582450784) (lf 7449747535) (lf 7449747535)) (node (lf 1648378493627318350) (lf 8191264170624869285896) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 6641530511650192507012) (lf 954857688331354156) (lf 936849884542795832) (lf 6641530511650192507012)) (node (lf 34638441930775) (lf 8633995055385167888428) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1130488178797658132) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 855760899175481356) (lf 2056427) (lf 2056427))) (node (node (lf 85232590957989897410068490) (lf 1026932874555457612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126002723126591642) (lf 9150639001836842729524) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832804045) (lf 1130507971215212582) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 7305739396888977145876) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 909811794104107034) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 8633895965198249279512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027366537) (lf 8043744303011894837332) (lf 14027366537) (lf 14027366537)) (node (lf 127008828350631) (lf 7231754255613330292744) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187979) (lf 3441023) (lf 7453340380972290916390) (lf 1187979)) (node (lf 130303739076749) (lf 819740902544556060) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1117019159881777254) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 666609717644263436) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 918833289358835764) (lf 8781650087062056714310) (lf 118209782145171)) (node (lf 105015642841239) (lf 1008900882987483180) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 1130488178931875862) (lf 135804653068439) (lf 135804653068439)) (node (lf 991329) (lf 8191264172823892541452) (lf 991329) (lf 991329))) (node (node (lf 1279039888305635348) (lf 981902375571374166) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1556664) (lf 8265105215404137693238) (lf 1556664) (lf 1556664)) (node (lf 105784551419033653416149022) (lf 1130534359763107882) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 909808495569223700) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 7453376406470775062560) (lf 13221798021)) (node (lf 1368103) (lf 8412670144302153367576) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 1035944470984310868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 197920146923620) (lf 7305604282303086018568) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 936836693155217544) (lf 1008889885857349643) (lf 7674674290458467172394) (lf 936836693155217544)) (node (lf 1466419) (lf 8634085118581622439964) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 1103486371437723656) (lf 15101206733) (lf 15101206733)) (node (lf 2056419) (lf 7305604284502109274124) (lf 2056419) (lf 2056419))) (node (node (lf 31338296188937) (lf 918834388870463542) (lf 31338296188937) (lf 31338296188937)) (node (lf 66524279119897) (lf 8043618184630142189620) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711852185) (lf 1130493676758532122) (lf 16711852185) (lf 16711852185)) (node (lf 3211529) (lf 693635709696950292) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489035404) (lf 1053965467436007520) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235342531) (lf 1053942376819408950) (lf 15235342531) (lf 15235342531)) (node (lf 15101321425) (lf 1103490772705525816) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 8191093041535610290198) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1187977) (lf 3228009) (lf 8781415881189735350308) (lf 1187977)) (node (lf 12416491657) (lf 8486511163792654336024) (lf 12416491657) (lf 12416491657)) (node (lf 121509793849485) (lf 9150621006130030886998) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224435015574619766954) (lf 7010528434717234380808) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 29139004497941) (lf 963856087935844363) (lf 909835981346619440) (lf 29139004497941)) (node (lf 1482805) (lf 810742499382820908) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 1130493675819008012) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 738667311682322444) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 963872584167505978) (lf 10805780629) (lf 10805780629)) (node (lf 2039993) (lf 9150548929844295155764) (lf 2039993) (lf 2039993)) (node (lf 122610245066955) (lf 1103492970118201376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 6272640663966070390804) (lf 3326223) (lf 3326223))) (node (node (lf 1297089471455674396) (lf 126452293746699) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 14295867589) (lf 1008908579568877626) (lf 14295867589) (lf 14295867589)) (node (lf 15772459235) (lf 1103492972534120516) (lf 15772459235) (lf 15772459235)) (node (lf 3277113) (lf 8191246163922941165590) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p41359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36dc8c38db2a5eb024416587230e3e0ab4159923aa5e702f493391f0a5e322a43e052ef9a8a349c66b92ed829e04ca6c3c2bb056e361a975c7b125d322a43b052e7836a07ea972c7210e3e33ac8c38ce6a58f019c96352e38cc63692970c15303f54b7e6d291871b414b7603280bd24d204ea96dc7210a3e14842e78da8a5b30c0c8e2838aa5af22f440052d586d60eea3a5c7c10e96224c34f4d118e421c7c049918708c2344423d8e0ea5a7087c96552d1808649c2967c1e303d23572966c2b525970a5c964c7cb24de0b6267fc2b519fd4b1e01e8074a58b1c8c37186d7077a0d441dd52c39b4a18dc70552c1916e1daa95fc31923e14af6390871f1ac235c431b91871ad94aee3ba87c9017a065c14d52b98e76302a900c6cb240221c295bc1ed248d478e02b80ac8e8f022c03392871b7607b48f692871b7615b40f6808b00ce02f4159808b00ce1c8c3bb87790e8e1d2c3cd882d0f8209941318319002200548f183bb033a113c06381b308ce025c0598d04a56b0224033821f251e4ace14b92b18f7e4abe45b87caa4cf499c3e052ad841a0f1a955c067251d4a1e25d9286a55307840db92a7817a026c952c775116a1da2951c2bb05b14a86046804f0159495e26d8460a3fb12b48fe4753894a12a47054751905202f43a9877e8e871ef43e287430ea21d744139256a53f1de405e529d817a1dd43bc87430e961d744119257a4ae01e294dc8a910454a663de928ea52f1f144348826a52b019c0348da0a527098c948c21905614a3e10f8262a51b0f3c20c51fd811a1c8438f91fca50f1c84943528b80620ac2944c20d0b954a1e29e85cea50b14c40a352839b9e461c6e551ef811e47ba940c3cf08a149fe39286b8a4fb461c708527b81c2039c8ed8d62a4f335b48c38d70a4ef01940ab80bd0eea1de43a1874b0eba1e2493ac075000604ca939c49f23d949c604c82d50ed649be45b87e0a4db024c25680d0a4cb499405e526b91521e22934c78924cf22a43bc52658ef6498e8bc8132a4c30b6c92fc7510fcd49768ad86b8a4b749646ba81f11a7d49660f481ed1aad495e0038418a4ab021c0448d62a4a71a6457d51e9811a073c8f45251916a1e12927c065007e054c926c075249702f48f5d1eb0eb94926290813aa48f02f43ba92458e86490e3ef82dca48322543cf523f81aa0f1a91ec7230e3e08b4158523b80ce47b2918c0bd0eea1d0c918523985660b52902d2050f7948de0f48132a4630acc918523583924842919c03d02ba01d2918c7df05a948be18c918185aa4604130522d916a1ef2915c8b70f3548a639287230e3e0b1416380910596089c1585227916a207a912c49b00d207b405e87750ef21d0c3a5883f1046131c2d48416a44702f4910c79b243f22dc3bb521d8bc2172a90dc7ad03f948660338261242f07ec3de88b50f59485605e9213a3d61eb2908c7230e42483e04781aca3cb1b8c36b806d00de0d448f2520d81d205023a6c1fb0f661d343f282dca4171e2c44a87c2a41304cc03a92078f0a481645a875ca40722dc3c15201917a22728ffc7230e3e47d604891f4a3fb11ec2305173812645ca8fdc78d043e09848fcc7510f8947de3e280bd0ea21df28f7c7230e4247ba8fac2cb055947ce04791eea3e3087c13051ef81e206c28f6c2d5017a1f7c8f5c8b50ee947a602a80aca3cf1c8438f84a70946385c8c38e22a3cb1c8c06583baa3c71c8c8f0c0c30775477e39286b6a3bb09548c251db8e461c848ecc08f0361475e392871f076e475635b86bd09661ac28e2d1c5100108c611782310dd546862d191a0a3a704f41a851d1832606fa8e7c305115a1fb645c87eca3971bcc8e551cd89ce03428e5c2eb0625472617a8036a38f08a401b437b82260dea3fbc8bd0fed0dee37682ed06f60c4a8e2c8bd0fd5470e277850ca38304c419448a191421b2a59cc561167121763d3884f915e213a3d1c85d117a1e8a8dfc1310eab15cc42f875510b2149238ec6ed0e391d6e3ad885d0ae146f634686bca37721944378806a373212c8dbc8bd10b91d5e42d85710eae21828dac6cb10c222bc45045238a4646ce4258857917a215a8d8c5df0d7946be18287598fe61d64429850ca35b0dfc1e351ab860a46a63d387ef915e1fba8d3c5e1078546962798572814b168c052820b03b5468e11a82cd0555468610480a503b5467e384919d826214928cdc6df0da245628ccc2cb0551465e16482aaa32b167c34884090919464e276850aa3230e6c1cf8091044e0b2c155518f8a7a14d407d518d8b32085a8c5c59b042d462618680ed023d457e1ed915ea30f024c25a83db08c9461637983730621460e16c91818f7a22d43ef439f8e460e7a8bfc4bb0a7a171a8bec0c5042d45ee4129179912a1e2a8bbc2ed062145d606480cd006d08a6114822b0dd545ce25b8464a2e312fc068450781de141a8b7c4b10b8d45b606c816f042d45ae2b5915b22b945a60b380e90241459e38f8723181945962639163903e458645a883ea2bf024c25a845ca2bb33ac2b68cf08bbb085c2ee872ea2b7178c25885ca8497096c1258036a2b3168c39746718ce20b341564873917221ca8abc69522ab166c3975153889615da8a8c6452299134e26984e589ca034245dc8bd1175453e07c81aa89f313e427d8036a29b08b41648276a29716a48a4c4f30ae1) (ReplayFast.packedGroup 6 0x9b468fc36b069933f66bc87210e4a459c39b925d1ae9300610f8ba9a56647c24c6cb8703ee2ea44c68d60975324b491e932f162735a43928a070586292613c83be940f1c7c3918a49162526360fb892d170e0efc1b5837f06fa2632496c7250e3e024404682c5125926366b281f7131a460c67e498d931a2e1c6b481f70e4a1c7c39183a7064a2d3c5038cc11a7e050401882b11ac60b0c95a82511aee195465b498d970e35a40fb87250e3e1c8c589898d1752302c1928d3f028200c41588d6305864ad41288d770caa300267ec0670e3e1c8c8f882612522358a5c3c1f72636359493d8d6100ce4a54914808d23be4c7438f872325fa479491f83bb01a20c6425c8d7101164b4c16a8d630fc60ac445482190f820982524cb4f074e2c1a174c8a90f8247c20fbc1f705d20efc38f872322ce0dfc95c4831843e200614d87cb0f0722dc3f082dc85d30acc38f872323fe4c7498d8d631aca0ad415b8d5f19fa015c174837d077a4c1497d8a491aba34fc0a98ccc85d3477c98e871f0e46263c91f80ad1ace26341e38207100229220fbc6e30dae07dc174878323de475c5c3480181621c9c392931701a2347c25c84b302ba12342208ccc8f070acc0fb91ff1ac64cac15981f723fe358c174931d1bb61c8c6af878307760d0c6b0806723e21f144348831056647fc92a8d6323ca4c748ef8d65056e33f40468057247e02c40688467092e12e425e8d71250235b23c1d31d0dc61b5c391931885d34bf40fb42e785c60c0a0fbc2e91b8a376c1748d6923de35341598a331b5e1e0c1738801117a1fac15a82b71a164c8c69780e303ee0b8c1818357077d376e17482e7100222f43f582b306320b949888b87146636bc6ed8d9f077e09e49908d8a9bb70c645c382b3146636bc8f78d4d0642376c990c2b51b8928ce047871f0e4628ca6edcddb011e0acc38f87231b160c0c13f8ce11b8a4c8468582b71b5e089c1575321a64a47bc6a693231a5e038c0a792c7262a4c9a5c3c723170d4c4618c82e90e4635a45c3d31d07752d661ab83c685d30acc38f872307462e1c1748319074e282c5038b591ac60abc018822d1ac20efc192837d028234fa5acc3a3265128ce157803123b50ba61d183bf06d61c7c5198bde85cf1c7c17483a3170e0e3c17382e505c64c4499091ef011e1b3c39086e30dae1c7c391834f16b20c4c07581b0a6230acc39087250e3e1c8c6b18091055e0ab400f8035044e08b406180cf059a11946af8d611aca35e46b882bb00ce098404584a519fa1f14058886908ce20c422883cd1ad6120c35c4b8787464c449968b87077e4bec13c8ccd1ac2359499ac06323e24cce92287bca663010403c532f86d60efa996d31107460acc36786df0e4a1c7c18c83a71416281c5c3932d04f20dcc1be8d611aca0f0c5d08a91064a0adc69f8cfd0282035402b9317006202c468f825d020618842048c62a65b0e8c1df532b856a3592988c3a326220e9c994c3bf011e1c8438f872306fe0f0c66081ad041a4c7e39f8caca6230e8c1df91ef0f061c7c1b58a3386fe1cec5ee47838dc61b5c38f8bdf0f030dac1a742e98d9e1b8c38f838b071a0ba417282e303ee2f7c5d0836706264c041598d65056e33f498b83c683ef0acc3c187812636333451981f719fa0adc6b24a33a5f64c4415983c71aca0adc67e8a3325414bee13f8b879aca0ad46af4a338d9e1b8c38f83bd262e0c4c1038a3283ef023402780d30162119c950806b263a022436787210dc61c7c39192fb1a7e4c141dd80d10686125c2688d611ae6019c8f887c510d21df442381f71aba4c5c10691df06262e4425f8b870b5a35d20fbc0bd03ee131a97dc0d325424c7498f8d1f262e35740aa92fb1acd4c7e39380fd02a207641de8d668f030acc6b48ce123de35349948d0b01a64a8499181c91a5e35f40a691ef1a9a034c95081c91afa078c9918d2f00ca04cc3c2878b116a22543c087c3264e47c40248d9f04f6362a3c1c7210e464c7c6b4808f23de35340d880eb1a5e053c992806300ea1d7c45b8783264e342c994c2b71b894c9e04787210e464c8c6978107036606b2991c08f0e421c8c9915325811e1c84391803b007a342c697932381d607340d7531fa6361c7c99082b31aca0adc15a8cfd1abe015c98f532186d60dcc5ac531f811a1b3c371871f1ace0f1c91f9317015a347c189820702ba28ca98ec2d323bd4c6e8f786e30dae1c8c8ef82d325f64c661dd91d7a3ae0d4298bc0d523d134860a9814f1a4248d467c53158f0622dc3af53139ac6198c6b8531181b20f1a8aed15d19994a5639191df05a60eec8ff92fd24f6477c16986e30dae1c9418c8351252a0a24987c4390d794c3636f86d70e3e4c2e32786b0a5ff12cc0685295a52a47bc92a86df0dae0b543f188a90f824c348f88d610c9e1c7c35892ff097e4c2a986d2951b2636cc13286351b794c2e0f68da8a61312fc2e5527ba3be0b4c39183bb23af09c48eb524980ca36ec6d9927b03e24922983c3cf002d4b7e25384a325bd4c16391833507754c0e06992a0a60303ac8ed52d980da4b6297fc71f0d62125c8f652fda3be0b4c97dc72325a94b6619a8140a59f0b8c96c5263a59e34fc0f08d408d37498c033877b0f8602f434d8266a43f02f490f87ca9b0f22d43e44cff9b0e33fc68252f982a601d297bc7210e3e)) (q (ReplayFast.packedGroup 6 0x4dcc912939096271c9438f92a901261c8425c84610e4e11941ea849500522c4a979c2b525294aa691f856d247606640c98197010e1c8c9c98df31c360b4c1dd849d0632385c6c083bd24ee378a91fc56d0e421c7c39183852552009c011802901960334158937ca47706640cb80630e3e1c8c036923b1b2237dc169930507760c641a18da9247e12cc358862b26d6375291fc2d30e460eec18c80630e4e1c84392871f25e648fc70e52f39c4a021c24c930725e636ea983ce250932021c97a8dd49b23021c392871f0e460e146dd809114c60b34156939f056236a470e8219044e364401f93071c4a12cc9d2530780c61c7c24c91f7017a18ac3bb86b1116e12f43a293071c2148ee03680630e421c7c391856d25524e849c882d307760c641a1923b09664eac35891870c5636949b58dcea47701b495493a127220b4c982856d032e021c39387210e4a1c7c91d938f247f024c25c846108ca03441ea923f09294e3e70d849d274d48ee9d0806d255215b40cb923b271e12749cf8e1aa74301b4954856d0326065c04380630e421c7c20784a72752130c25993ab26e64e846f953ab89661b7c36b871f0e460b4c1dd86b10686193a9d4c7250d794e9e03187231be60b4c1dd831906864bcc6d2539589c2034291dc06d0e4e1c84392871f2476024c25c8461273e11946d783d505a64c1424a923f01a148ee043871f0e4636dc6f980910596298c1568da5056648ec6e752a98ada065c04387250e3e1c8c1c292a9271e024453182cd055a0ac410c8227273e382c9ca84af274b03449d1c0d7058d4e7e39180910e3e0b3415880350e4212e4232539580c61c7c7058e1b1b4a12f424e86b10c5647da954c3850ada064c0cb808700c61c8438f840f094e4aa49cf84c309664c2c6db93952743024c230803b08ce4a9a9cfc4a70ada021c39387210e4a1c7c9b6809309721184232846707920f5424a80d5273e03441668db8a553129c207856d010e018c390871f2742130c259930b1b6e35ec9ca809308c200ec23392a8a61712cc36f86d70e3e024453182cd26154e86253856d010e1c9c39087250e3e1c8c9b68093097211842328467006a0f241ea8495012a4e7c9ca82cd05614e7e0439224a6db018c38f87231b6e024416682b1044e363405e803f26d94e769918dcaa73738c42908d5aa7331b8436b840f0a861c846d78d451b7636fc290873718dd4e5e2b68dd4a6e737dc6fa8d0b0ada4dca9cacdbb1a0a36e42b691fd1b6d1dfe3bf80bca727355c2b68d52a7231c8438f8def1bee461c2b68df2a71f4bdc2b68dbaa71b02f49b6c775116a4db29c5c14f00ed4e2623384c6a70f053c09a538580c6054c09a531383ee4c4c6bc53838cc6114a9c0c0bd0eea22d43ae937f80c64cc29bec4651b6d45862e99160a6f74ba442153238e3e4c8a94ec06325394cee05e852126754a0615a82d49c2f054c94047538ea6385c2508e22a6f31dd405e53778ec222a49bac7e305b94dce8fe8df2a6e3087c8fb52798e421c7c25184a724f14dbe390871f0946129c6f991871bdd49f693e8e1ca6db1d7403c51f7a3ee098a9a6d34d01794dae9998264913f22e444f86caa6d322a49b3c76100f54d76031935ca6cb0e141d5536380c601ea9b0c51f0ba217229afc18503b14d7601f8074a6b7054c90453598c561ac29abc7270e421b5c38f86e1011202140458d7b1a0a36dc97b918723fa14842a185ed1b72174c4e1516780c6459a991c6450d61340601d803d1a024c8c691535580c6010403b52df8e421c7c96f53538ba61332904c06324ea21a43e2826100220014904527580c61d943c69274a3cf12ac8f35267a4ce09929a8c737075d4d3e05e83af269b1dec9a5c895101d484e9098200a6931c8438f84a3094e354c8c38d4ea68f37141928d48a68b49ac3ce534390d21f429a0c06d0a5e050a99cc1eb010e4ce299fc8a910354cf607492d8a6771dfc20e8829902620a299cc3ab03364cde408932d90d21e82952d2a501794cae24d8d4ca6531ddc05e5221870a02f4910819aa2c302f426691610ee94c5601e8063036a01dc98a8106a64f36b41c28dc4a643024453152eba5d607ea98cc063263134b60a78d2ca633026403b9311a5d21db297dc0e702654ae61c28294a56713cc2d48572a523022414a4a638e3e1c8c531528180c6078c0fd813324d61ec293dc8950f9d06b604787210e4606b439391db01d6077c04a91ef1a4234740ac8d40a4e721244098772a47b026490ac7d110d21dc28f5c20703b1298e11682c90561286e50d80ff02062b4a50dca63020a286a8f2c8690e9d475e98f8cc0a2cf47ac03b4ddba42a07fa42fc8b910bd35363be80bc9a9735a48f78d4c99fb34fc9808d1c970f352c8f78d66909b22e4426478185c60c121d2c2e3071507de0fb8b870f020e92589c72501a224b606b86bc8f0324b43c08a079b8a1c8439183c3036206b491a80eb0366342c697898d810a4b423c0d1ef125a1c84392871f0e461e0450383c3036248d401882c5056225c616686b68f031b8c36b8780874b07dc5c38ddb1aca0e946b1925516264b4c6b043a5970e35a46ed83c3131a35940fb87210e3e0b241668d611af2019c67e897114122f7c1d292731ae6456c6ba84ab23d925c6390871f074e0ea439b89711aea49cc8ad8d729bb726345c386e30dae) (q (ReplayFast.packedGroup 6 0x1d1c9d484b3010e018c9e792b71b511d1e0cc87471b821c8c40fc2d307760c6499a47479b821c8c16983bb063206649e1806314c612cc92c881f0e8e4c8c1a193a3249236ca3a3c199278637041698a630966207c38f86b10c5649646db872307760c64043818f00c61b7c36b8d93279e193c933874724b5298e39183bb0632018c38f8db90122298c8ff82b11b4e0acc10c9180a5c74b8c6d55231a4720aba6e5c21924620aba6e0d3c31b8207ac0f08df527b937069f281998332477a40fc2cb1b2106660cc93c31ba2021c031871f0e4612cc16983bb0d620c64315881f273a365c9e78dd503da499a40fc2d324b2373c259871f0d6218ac39183bb00c61b7c36b840f079e4eac32784191a920ccc40f8dc1116a055c9ef4199a3be4f0c6e884b31b8a008c39087230332372c9d293e7264e4f5c6ea41999b8a07ac9e18dd1081e4c2c0cc8daca5071c8438f9282a7d3018c8f653e78e424eb20ccc08700c602f43bc88a910461ddc45b879b0eea22d43ae828d00461c8439193271302067c07080130006039c20b8077033235229f2c08700c6491a9f1cdd50a423522924c40f1b7636dc6a283cf249214843c78829082d4f861e79382a7bf1d7403d53dd83d607b46fb53db800a01d2933d2670179383e39084970b96177c70753d9870a4f5e39a8bfa905b22dc4164461812611829eac53102854f4e03180bd0eea22d43ae8079000a47da9e8c46709914f3e390936ca77b02f4934813480474ef401153cd817a1dd43bc88b511521d744118077000e105a011c721004646c62e58725236137d63908df4a797103c98653b9817a1dd43bc88b511521d7441193b9082d37d66fa915b1af94f261a183baa7474c8439093a30b954f1e390871f278b024c23253bd804612fc9de53b580760f3c235809b0eda1dac45488b7104621049da53c38e4a380e26186bc9bcb024c390871f096e11941ea83c9006600a42e585df010e018c6d38e03043e010403c875d116a1d043de801723e203940738319063a34e46aa814102d637929e0c2d126454efe39084970b96128424d93bea74307ac04393a0a77f177c70d53bd8e4a12c435c53bb80c64ee60038078a6e34b0c9b853b7896212fc71553b580c61c8420b9361098d4ece390844707464bdc24d8db92763456c1e153af89764eb629685cea74f12c42e7536d8bbe172a949c1eb010e018c25f929326420b449918db3274e1d449b652938e4212fc2e792930a5a4e9e9ac8e0b1b6612649858e0ea6b3103c250849b1b6e4c2c70d5293897e07ac04380630e3e02f43bc88a910461f049b693a71b664a4c1669358a74f1c8425f85cf0a3e07ac0439287274a364c9d08d44a74b1c941668d910d794a4e031871f0e4636846d98091059a4a4a9b6c721097e173c28f806326da0f3c20b53a38bbe36e29d0c0e7064a4b729c9c29b0022066a9c4c09300c61c8438f9388a71f02f43ba88b5107e1de4454882301261c8438f84cd099216a423384170792118a9c4d307083a0f242d4938908c54cc626186b8a4ff4aa42325257895a49fa8b1c465095a1ae2703c03b0139200605e877d10d2225c3514023a3be021c03187210e3e008c92b88010126461c25c8461273e119470884671b760f241ea8e070082458c71291fd1a3249641688dd51b520adc10f8295260b01e4952d2e90f99496604984b90e421c7c9525163810e018c24d916305a637dc0f5938ca2c7126c38f86b10c5613248b193069003495c011808700c638749d4925905a20b4c1668dd51b5237dc6dd821f03d64c147089331089a2002998c063017a1dd445a84310eba4cc47035305894247dc31a8e2ea4b34ea425992571c3a008c04380730e4636446dd938f03d649646fb930507760d0c144538f8e3e1ac4315806326e638449918da9043e4a3c8fb87c1089a22a43e6829aa6e7128494e528d8932018c946530780c6106292bd373260e033c063856d03da021c390871f24ae4e3a9c8c4a727194e3e16880631b9e369471093811c1610c4700804126ee01e29c0c4a70c6a4a729b9d307019e031c2b681ed010e018c390871f26e6461c230846508ce0f549c78e0f1c06129c9c0538f83da021c031849d26fb02f43ba88b5107e13229b9c0631c36373c9b5c49d248d4c1e2b681ed010e018c38f93a909661ac43158d91260e36dc6e782dd0fc61f9c45488690f821df494780bd1b4a129c9918e0aa60f1c8438f8093254b11940148de6a47712cc6c8923b254a0344037807126194a966e787250e464a926c8c71f0e46024415880271b214a960468d15058a0adc48d523b874603741e14de78e421c7c049939508c13646392871f0e46024415682b101a2089c9d14b13882e01dc0ccc51f0296050a011c1970326066491d8b130046032c1698d911bed008e6ab8723004637dc1dd83191c2e360c1de8dd51bce48fe0ab9275244b21a43f382dc80471c7c39183851b2236ec013802305612c4e0c98197010e018c91f8b130986489416982cd26e636bc9b78dc500760adc9528098a44b2c4c25987210e3e4894049846108ca1384954c02901a1489658984b30e3e1ac4315923f0ada48ec0cc8193032e021c39193931be60eec18c8e171b024b149918e0b094e4a72589d23f010e1c9c39087250e3e4aa404984b908c2119423383c907aa125404a8b1305a6) (ReplayFast.packedGroup 6 0x3442560cd3b0e421c8c04781b101d603848f7840f0ea6008c0fb80631aba022c05e877911521e245af8ac10cc64e6c9c38d3c9583018c6938ac11b752d7e5af8d5a9abb018c6db8d531a6e3874044814f0a424ef24e2cd01004635748f789c5089237940cc8bec938b34046ae87210e46023c0d880eb01c200c48f78d1b138a2e962e7854b0b9527166808d5d011e47bc3908723036200c407080eb1a36103c3a98063138a02f43bc88a90f1238446808d5d23de27143908723011e06c407086e30dae0d542078753174a36145198dab85664fa24e2c6e10dae103c2a186df0ca6022c7118d531c3a4b0c29089c49b0b373c9a38d4927c6022c96e4ba59aba023c8f787210e4606c401880e101d6346c207875300c636ac5d28d8501124dc268dc71f0e46033c1588d1a9abb103c3a980230e421c946bc8d711ac237540f2844924ba35726eac63701164a72680c0230e421c8c6e08dd51a0201bc9d482d1278235b404792110362034407592489a0337546e0923b23de37946e0872123623402691c4e30d7934066e08dd52476023c8f792110e421c8c0d8802501d647ec166806324b2364c6808d431a4636a4044814f25be493292ccdc11baa48ec04791ef0e421c8c0d880eb1a661c9421b86bca3f71c9406892490d7934ce6a791fb1a6549263939248a477008c3908d711ada4eb4011808b1aca018c2248d7524f2491a6eacdc10e4e1c843918dd5011e48440d8802501d648ec9d482d101a2492606e80d703bd48ee6e08dd523de37943908723011e06c407593cb059a36ac8fecda51aa634dc8fdc325029e48226f2c0230e4207bc0f28449243a35026d5c3cf0942022c3908723011e06c407580e123de018c05e87750eee1de445a88b711521d743a287890f8236ac6f28e119a86348c96d93869bcb1c84391808f036203ac07091ef00c6087c00b803d1a3a0c948f84dab8e421c8c04781b101d647bc6938d451b56364a6eacdc1004635c40118d650e4237548d385ca9bab008c250808b00c611249234dc189664ea26dfc0631a4e29146a24dab829e4b1a68fc0631ab636fc6d581ef064a47ec68f4db38e421c8c04781b101d603848f7802303ee018c04584a50cc6364c6938d45029e0c949324d85804611243908723011e06c407580e123de018c6df8e311a3e02248f3878b112a35ee3bd80bc9a77008c9894d399a8a385c6bd4bed819e032401181f70e421c7c39184b1276e12dc6b98e1b0362198c01882b11b712e9636b86df081e194c6dd8bed1749346e24b802303ee018c68d8089017a1de445487891a3e198c6d28d530d3634da68fc0631ab634f434d8daa9a37125c06780c900c601cc3a88d931a8a022c19280bd24d24bba260cd531a6e022401e814f2499066639180cf0e3e032439081b100620ac407580e123de008c0fb86e30dae0d5426084b703322fde0f78d5b1aa62d7e3318d448333125c01181f700c606645f68089017a1de4454878925c6018c31b8d5b1a7a1a6e19292ec8333103c36b86df0ca6125c06780c900c606647118da50ea2354c69b821f01121a6a260d1ef0dc61b5c1aa840f0e46033c38f80c90e4206c401882b101d6038401984c3092e008c03184490982118c2338bf716be4e64044937c9a23361491a8d1a97ef008c224840f0dae1b7c32980631c6236ec6d48d571a76022431b821f0d370c940a7869b17b52d7e0318b5f17da02249c74bed9b7e18dc6c94b5f881e1b5c36f865300c62e940448b5e974b36fc6c98d450e6e0c945ed4b5f817a1dd43bc88b5115220fc4119388958314849c34a638a424e1c69c4a45807a4e2a4c0d2270eb91d1e01187210e3e1c8c6b48daf011e1d1a3a8c0230e421c7c3918d711b6e1d1e94581b0889307bc0f98d5723de35d20ccc06301161d449464023a3be008c0cc849727861c7c39182d307761ac418c8449275249641388497279e1d1c99a92df1b511d1e6e784a31ba91126169849714c636443a392591b6e128c9e78dba8047477c6d98199092e4ea44c0806f27820b4492c80231bde12846f940238e3e125c92c80230e421c8c1c2923b17ee261422480d109c22f8a4c0c199092e1c846f2898126de37dc9d68dee93034ea439093b1148a1c8c39080231b660e144c08de51b5238445608ba5064a0efc6ab837d25092b0637186d71a3d291601193c30332125c6d98dc1275237941c28a45051a1c8439287231a2247f415b82c5161d29166d983850e46008c3908bfb033216c45f985bb17da128c96f89811c1649245d28325077e0f0c106821306e64d245608a4516be050407f80e91a6d492637186d70a620d526f2d3a91b8236cc0cc84970e42129c6f2936d1bed37960cc84a709424f0c0118385249237949df5249851a1c8439287231c3a47f41628d19056e2c3a6e0c199092e4f0c6e88dc105a24e7492c84a11b9d37066e293c31ba236cc0cc87211b824a0c25193b11ba937060cc93c30942129c6e78de51ba936ce0cc84970e4236cc8f38dc11c1e12a425293b10e421c7c93e4e0f8e424db47184dc18332479c9e187210e3e38ac71284a9094a383c8c38e1a9b6706646c88daf1b664bdc22384a3252636ea6d9c4a726b24ecc6dd4d91892e4e92531cdd11b5a0b346c841998332477a3a3cdb90596298a0cccdc10e3e1c8c16983bb275212cc35882710332)))) (q (q (ReplayFast.packedGroup 6 0x17ac10b481f810e06cc0ce827f000633fc04c47478ef60b0a34dc69b0e420f0c3a3880f897e48723a8c49901791d1e3a8804f011a03643938725077e09fc161874701611d4e072819a8ea31c9c39087250e460b142498751070a203c3a98dd11c4a0adc2b68b0e901f1c9416287210e46341c68c856d161e33fc3bdc27f077d1d4e390872308d62c345f182b7272d1d4639282c50e421b8c36b87231b5a34146dd8db90ada11ac58d8be3184633fc1d3827f069a2eb234dc1eb010e008c66a8ced19ae33640338499070a087c05e87770ef622dc44a879b0f96203c14a82b3056e0ad46618cd1011a015c34d931701aa331c05680e50366066a34dc38503d6008c390869b097e173c9b283250a5e332a3a3c44109191a6e39385ed00461c84391915d19e233b466785d317e5130625880d088cb086c13041b185d220320d6c56d00461c8439193d919c1066614a8011043e067c6d2856d1b51008e0cc931b0332008c39182cf07760d0c0d6872124c6291492d402388ca008c8ef819923de1c8c16983bb258a0c640d884bf279e4ea20d8c7210e46023c0d880e1242206cc8f781ad0982385c0f88d82898335040f38d568047066401180630e3e1c8c6b08d65098202448ff82cb05620acc1dd8219245d130601181990e4634ec40f8d62835b06b426089c523bd13060d684658d36477a0d6c199035a1c8c16783bb066601bc031872108ca023c90881b1260203841e3820901a2125c26080bd0112022c3a844c183321c8c16783bb06660c6403187750ef222d4454875d0f12130409981571a5913060cc8723059e0eec1a183330046018c67e9233170d11960cc81ad0e460b3c1dd834306660c6499080231ae234ec92a8d671a7e49dc24b84a1278235b20d6d1df035a125c390872308ca023c0d880252422066498082d323f506b60cc8465263a1c84391808f036203840189211036647bc0cc80630e3e0eec96282b1063206b469c8089017a1dd43bc88b511521eb43c481fb02663502232c0231aca35c46b08465092e128c24c8d75279e35ca232c0231ae2022c0cc80630e4602f497a87791a76358c45482d30f824afc1dd41998046018c390871f0e4606646b48d4b011e47bc0d8803301c203ac2608df3230e11942318def019e125c25684b708ce1d1c6fb808903e2298c05e44c1804606646a58d690e421c8c04781b101d634bc0a79325011613046cf91df0ea6208c0f881e31bee35f4522d15b2751208e031924c8ea7125c25093c11bdd130604580230332352c6b487210e46023c0d880eb1a5e053c90881b3264a4b1c3af88b70ed613040f881e31bee35f46fa92351a1611ac04d44c18332008c6a58d690e421c8c04781b101d634bc0a792c70eba22d43c287750116038403180bd026a125c251851f0b9e37da0ccc0230e4213040cc806f264227143a9871f0e42461c04980230e4a1c8c4118d6d036200cc8b148238e3e1c8404980630e46291441181b100660384075846508c6125c25684b708ce298c05e8089010a35146dd8d05246a4d5a531c0630eea1de445a88a9107e1e242648d5514c63892411c02300c61c8469f92551af212a405e87791152208c92b93c70792105c28f85210b9e35d2522c02300c647bc92a8d79095202f43ba8779116a22a43ae882324ae4f1c01983c907aa35ac0208b12938b01bc25c82d11bce4ea20ccc7210982008c0cc8753889212dc2e7852f1bc9066638f87210982461c04980230e4606646b68da123de06c40758d328333130434d871f0e42461c04986e30dae1c8c370875323de06c41aa803308ca066425684b71aaa369c7158e250a860c9439b852117851d4e34d84470046018c6bc8d61257a12a49e98743001a098a34dc71f0e42461c011806309724e7c9e3803307aa476c6b58d6d1ac2358c02080790eba22d43de928f0c6a35da260c02303ee340434d93211a7647bc5fb8d010d364c8469d87210e46023c0d880eb23de130403187531c16354c69b8db7007a053c0449167017a125c8f393ad1c391d4e680869b264234ec3908723011e06c407591ef00c6022c4e280bd092e1d4c25184a5275a38c24e2c02303ee4c845af80630eea22d43ae89c50cc6291469349c58eea22d43ae8063148a34f234dc4c11a02008c39089c523de1a6c0f78449275e353a34dcd01098227143908723011e06c407591ef23fa340426089c5011e47bc3908723036200c407080eb1a362b0434d84a3094a12647078e2a8d3728cc04587210e46023c0d880eb01c247bc03180bd0ef222a43c4869b011636aa34dc0631a9234ac34d8d9695831c84391808f036203ac07091ef1b66347a4e2c0231af234ec6b28d711ada358404584a5138a07bc22492871a7d2716048802300c61c7c39180bd0eea1de445a88a90eba1f7c3e089c51a7e0c946e58260938b024438f8723138a00c491849c580e202440118063138a4d7403a8d5f00720104113803707a635aa4e2c07102964f52260cd01004607dc4e293211a7647bc5fb8d3b0e421c8c04781b101d647bc207875300c62b045f684c11b6d2fb63908723011e06c407091ef004607dc031808b16be02f43bc88a90f122fb42e785cb0a3e17840d6813497db018c04580bd0eea22d43d6875d004607dc8f78b5f0e421c8c04781b101d648440d98bed1b7e4ed43318d2103f6) (q (ReplayFast.packedGroup 6 0x39c0f4821f010e019c3c4829726d21f323c4c0d5010e023415982b5262e42447d48057258e02b43ae81b3116a1e640ce43ad9066204485690a71cee40847f18089070a018c0f580e71626067c0cd856b03660eb482581531a36432c68e87cd0f9622a445b87890f5e4e149b082009a3b018c044829b000a4ddc03a4d1b81ce02246768d0501ae43242dcc5d524260a521d6c1b30ad6018c04480d51a0a1f343e588a9116e1e243bb83ad017a432c24b85b9026a147c683c5e10b8d0eb63e588b710161ddc1d64d058112023414d8299043a0acc8f1906c99db1f343e588a9116e1e243bb8d0502692c4e031838501121e743cf88a9112a1d843e7829b053200141598b1325f2412a589c063262e4e2c7c143b181ce07ac031838501122c4c0cf819b03660ec48658ced02a6412c06a85b899db07ac031838525f61e1445a875d00c6022493a88690fa24f6c14d45b982962e1a1d8cced25ba04ec2dc878d16660ec2676c5b70b6a4d341d84b1380c602243ce879f115222543c487cf25f60a640a9814f0566412c98b8f82902320cc40883251f9e3fbc7f48831810e0e14418481180ce2044730902b1f9e022410f81ef26b647c490490150f82053c4548f630f9a4c5c15982969023019c0438d0703d63fa4740935b20a22c4c90480d521ba052c0a78f95039e2e1c4088cec99ff146c0944b878bc2085a419ccff10662e1c8568cfda14e40847838089070a0adc5f1d2c905310eb603180bd0b720eb25c3c325170e3f3a419cbe319fe20cc04381eb19fa42b48538f07070a0adc14c87cb116e202c9b24d198792104428f862b092e345687f8d1180e210ba67ec067010e33f4683c385043e340614d82e90f9933f60f58fe91d024d6c82892090296053c7ca881183d6021c4088cfd21dd2046073806703d6021c68083af101a204445488690f121df409d8d058b6a02f2680c5b90b6e4e8267fd0bf21f640cc8718c019e62021c5f9c21f17db0adc965483397da20cc5f1d021205a3b848158067010a0adc600483397da20cc04381eb17c607ac0438bf321aa3fbc1c2821f01ce067c663cbad05352fce0f58087198e06c45f9935b241241440a5814f1f2a33b467eccff0bc233f45fb4cff80ce125c25d84bf24ce43a431b90f299fb17846da872d03a217748be80dd0b9a43b428f852d274233ee24d90e899db3e548778ced0e6a2f2a676c58f0b16141427e84f70bce074409183770ad1331e0f580871d02395c1c2936501ce4cdc0cf4bf78b96173427e858c97e7019c0438fe91d9a0e148f882b725620a625f6cbed20420c947e74bed810e07ac5c38be3a15a429c7f18f07070a039c15b819f05322eb693d879e970f021c1928fef1fd23b341c2821f16bf0adc581d2c9053520ce4198a6303d6281c58190a71cee3f8c85a815726ca49d4599c86910212c0e5818b1383d606c47f48e81161f055c90441b180ce07ac0d893649607019c0f5808721ba3fc41c280e723e2067c560d32d0f89298e85f8e8d1fea44240ab8a4983d229161909208940f281c7f1831f2169281e192831d1fe120ce81090331cc240c47e7832502ae07bc9044751902620ca226c4db0919061e45a8798813f0efc0c391ef0046027c6758df31b9e354c13e827f00ca36946c68325043609843e288690ee20f0c91a92111a2a06cc0fbc0850576011404c409f831e07dc8f7808f0dc61b5c392808b0ea209f413f83550d360f0c91a9211058e06cc0e38a33148a027c67f820d140e022c39081ef23da125c251844d0b9636a41928b02813f1c94163869b0dc61b5c1aa808b0e42365c6958d071b1236b49a380490572086c1308b030f8a112c4348771013d29166a48cfb1a3a33fc968476b802e47943e24751804633841e1808b2422071c0d9923523de008c3908cd91996330c663806503de010c52280990ed622dc3bb8751017a33b4251915b19e1291601182b3056e28cc66b49c58c6a47da34dc06500ce350a0c3c023030e1a6c4e28ccc8d37061c011869b138a338234dc187138a29141c283c3030e4c845318a490046336439087250e463344161869a94c7008c8b593a8948b061c990802319ae271613e83be901f00d420646cfa43e0a6a0c3c7210e4a0f0c0c3915b0d721c844074187830e35c404586cf0046110c66646cf9ac235cc6b484491aca019c9b58d74830f061c6f983c323be1c844078df70ada0efc0118ce10d9e1b7c392827f275210fc6f58627138a10e498549c59b16371439087251b5e0b0c15a8b330c2637ea40fc2b523d91d4e16686b0830f061c8ef469b856a2c3a0d6c06704c5061e392871f030e02441668723055a0ac411382c7078603540138dc101a1066622186bc830f07ac0438721030e36946db8067043e0e141e181ad148a0e146d2806703d6021c70e8199116e1ddc14a8e1b0046110c6754295893a02f20ccc02319d60364043879b0f96066415992a1262e06cc3a98d36835b36dc6e7802319d61c9c39087250e460b1468a82b7161e0a5458b87cb116e1ddc05e85b91c3a456c70d849309362c34705846f086a38020c3c69b0786061c221872122b6008c0d68cf0830f0374390915b03d6008c3928cd71b5a364c6dd8067094615b41df8187011a013c13f82c309b602c20c3c02319ae061c06e80871a0a02f43ba8777116a22dc3b4879b103e) (ReplayFast.packedGroup 6 0x43dc18e9364817b019c0368175251e441431a90ff0872440405e849d220614f40a3426380f61e2c1d6902b052a098c1e2817500da483478a8f950086414481581b7010e49c415d8bed84fe41ea131d02b03d6098c1e24ba9829605a47ca87e7836a1d32131c06d02ea483413147c5893a129c876843921d1098e027827f20f6086c87880d3011a40ac0438f9501ca012413182b3254202c4208c5a303b10a560f5808700ce01b40b7814101c203a414a8f150822437418e90f1266609943bec6350e9310ec87444119f2a010c13f907b21e2086c15d8262852b01b40b78141003a00ac0a380670e8e074c208821b20f609fc86e90f1063a110c87682dd0fc61f9c45488690f821df413282950c6a1d24877441180da05bc0a0801d01d20384015814700ce104486e831d04c21f14434877d088643b414a80bd21de126c3a4c53d21d110467ca80d91b6a09fc83d90f100921cbc13182b30d1a02c2131c06705aa47b43f188a90e921eec3e08017047e098c2088613160743a421a90e6875b022410f8ba9075a2fb410f8089070a0a6c58187cd11521f0403392c923e20adc18e8f2899fb33f40db81b51d7133f677881b91ee12c0e10f8b03056e0ad4663c27f1df52c0e044838516050eb61d683c51803087c044827f259a406a1d6c21f0112019c1c2829b0f9a22a43e083ad138a03840728c01198e33b618e91f0998f01b47d0816902813006036817502810eb606981b3075a4a825d4c21f011201b40b7814101c203a45d48c0117db2fb47704c01843e02241c289c505361f2c45b87e103620c746008f2903723e82600c27f05aa0adc15a8efa975301b40b78141003a03cc07480e1005600c40a3821f0e8e06cc0e989c5175207cc297903c975335bc10f808900ce2ea48188313063a47c43e088a90f9a0a5c06c82b3056a02c480d825d0d221004221848c9753087c044806704fe406c81f82b5256a0a5c31a87cb206e22dc29e84390eee40f414a903a938b02240f58385198e066a3a3c0d9254202bc34a87468f17429c810808903d60e143c5904b10363c1c15b81b705321f4443487710f42271240dc38503d6034c40d90b517520acc95081b317c607fc0fd814b02b63e0c22180e921924d042e990ca97c702243d987af112a22dc3e7879b27252ea61c28a6381122f8a40dc08904fe41b410e82b516051ef693787ca8f170224036816f028200c4015801d01c203cc0748f830f163c1c15b804303721e7e91e82988f1703646d1878b22da4a848ab80ae8f1703640448da30366066c3ce879f1152225440d87cf05360a6400a8005043a0acc83680b104fe119c189825d0c1e10041f890c080f701ec3de90bf21f640cc8718ff5010e07a410f878b20b2298c79882b7036e0a5c3e888690ee20264022909104fe442419081552431298e819878b20b2087c0f4808701a620cc884832102aa486453192d2906740cc043883296bf0ad413f90908f17039c0f4808718021e2c41991088f17087c033832123e21f0c44a87c10f1622a409987cd02a20a5c7d482b3262d20ce10f827f259a42423dec833205a42b486a87bd1fdd20ce1748cfd106640ac7f4832503d6021c0338443087643c487690e9093618d49334b1380ce086c15d91809067022410f88331f9e3b341c28b5e938b0264001819a90670c9410f808900ce1ef477082b717511ef61928775843e022403383851a011196864843921890ba6265806705d240ac7f4808703d60c943ba846520a2055486e827f088610ec878907b21da43a410d878989362712232c4650296013c069808d21ba05447ca81cf262e110422180af23161e1634a848c88cb039c043806708ca1f143de8869116a1df43c687a10fbe02f409d84970a3e1e240d9819d0ad616d468390ee8eeb1dd492287849023110c876446580ce09fc232907a85d320447e7832505d2087c044806701a647c43e088a90f9a0a5c15982b5203609fc818815502a220cc80a42e9864a07bc10f8067140e4054174808901a61ec43e681fb052e298e0d982b32541281e10f808900ce034c8f887c50f8221a4454878d0f9a04cc14b80e3056620ce8f48f629023087c044838505361f343e588a9116e1f043f0806723e2281c192827f25023f723c4c0d324724a823bac1eb00ce0c9497d44cb899640822eec5e322dd132e7f180e703d6429c1c28089099606cc0cd879f112a1f3c14d821d20da09fc50393388997034c9508d05075b0acc964407b90660eb485f90fb2066438c7468ff5010e298c10f807b02a6053c82c8fa9085f0354408407b8eea039c0f4821f010e019c2178fa900f6177426590588bbb01546f8808d01aa05f48f480af05661a5414b8ced0bba44b203dc42f1f52019c0d981cf20b201ec3bcc1e925d510be07381e9043e021c033803d258e1d7445a87410f0a1ef495d8017026a098c24b83c90822147c8938071085d1dd60f4821f010e1e2482c8b13036606d47d484cba596054c033808d05660ad48488057015a02d406080c501ae119c187912b099644b43ba88a90ef202f424d91271a3614b4217c06700f610bc3ae862b116a4a6268dc035006609748ca81268eeb054c033936689970a5424e85d30eea22d441f84ca9627054c07381e9010e019c0ce93690f391e2610f808701aa1e240a78fa9102347a415992ca8f13))) (q (ReplayFast.packedGroup 6 0x266042809888a3022c228441780d2105a20fc069083d1076034841c84cf019c133426580ce099209dc065027504d60328134826f019409b413980ca04e2099c0650265113e045844e8137021404d429b81120a6a229c08b08a50a660448298912322bc450485b915e216a3fdc8af0ff51e4e457879290eb22bc43a47a591721e9243fc8a910fd1ff645487fc8f7722a43dd486f916a4de23a0c8b50e8120ae45a8890902b22d44154809902a20223fac8150fe91f7640a87dc8f5720543d54797902a1e5a432c86f10c9214e4378852907721bc41d47a990de1ea21e8c89b07a1222e44d888a90fb226c43e4839913620e243bc89b10ed1d3e45e874e910f22f4443481390262262442c813110921ae409886a9093204c424481d90262072434c869112d220e43488828fff22543ff47b3912a1eca3a2c8b70e89206645b88188f7322dc3dc46cb914e1b2a44ec8a50d95205e45186ca8e9f227436543d1902e0f4200bc74f002d1d163a280168e831d0400b407580c601d2696c38503d60eaa695c06303c2056401e81b500e9349e03391f09a3b039c032923699db07846764cf58122468a678c091232d33ae048919899cf016c8c4445d8126117205ac08d016902c604680b08c471bbc31143158de60c52670c06f22a1117e049845e88c7024c231467b8e3e19ea13bc06f04ed0ac604882b08553024415442ab81220aaa156c09105590abe04882ae87371c8c1cd45898e42162233fc71f0cfd162e390858a8b1b1c842c645878e42161a338c0910ce1051e0368146829301b40a440af811a02ba056c08d015902ce04680b2828b01b40a2414380da050a310c6ef0c4118a637786288c4b1bbc31246278dde189a28ec6f10a3919f638f867c8d031c7c34046798e3e19e2189c6f306250c5e379831686231bcc18843a18e460e821cec72307390e66391839899bb023c8a741ab811e06aa0d4c08f035106be04781ae8b1f1c842c7444983d6112266cc02325c905ae0b5933c99af1bcc8bb4cd580de4532668c02319e1333e0118cea999b008c6734ccb80463372661c02319b12fce0118cd696bf008c66a4a3f8046334250dc023199d27160118cca9063008c66147d1804633323e4c02319c11f060118cf48f3f013c0e7817b04c5119603d846520411e26243872e88cb034c04681e900ca42b4853808902ea491a1d6c2d325fd05d6035849701a20b4c866849f0952119205ec089259501ee03d80bd217e05d482c9033075a3a343bb8d271f511dde0f08d1c875b05d487190fb075a2d7c1e243ada066087c04392ca82eb05cc3c18fa9206605d4746806d028e0eb401e808700ce14c42979127272244b23b0c77704b905d604390e300da05bc0a38175075b07b4297912c82eb01b40b78147043e019c22185312256449c3c4912e817b01ec05e83ad0ec240b485690d51e42021c0f58385043e0a6c3e687d1115221a43e087a10f9205d487b8d2b028301b40b881408ec31d843cf90210f973b84815808517e51e7e0f5879f00ce20c47408f1520a200ec0db8d1d1f2a01d40a58d2080eb4bac03a479f810e429c73b904b1e0e0e140db803b056e1e7a3b0c7830ec23e5481590a71d021f2c0a58b628f97429c50d8e808ec302243b0902117e63b823b0c0890f0601b40f583851a5a087c14d87cd11521d840a0814b02e21f2a3b0c089070a087c14d87cd11521d8403380e1138a34bc51f8eb9007601e2697ce4b03723902696c0891e0e3e0c15b80e503720a645d6819a8f0701b40b3920c875b01ec1d6902d215a435404381eb070a087c14d87cd0fa222a443487c10f421f2487b87831a5741546768f9d02d633b46908f9c99db021c07281b503351e0e03681710282007407080f301d20e843c143ad817a01ec1d6902b214e3a040f58ced20a234747ca8d2782da34860748d1f80da050268ec159036a4bac9634ceda14e33b4683c14b02ce2d8c7ca4d018d0e1cba676d0a7143701b40a080e91f2a00f40a3806703d6021c298852f21d24e4487747d991361f621d6c0bd00f60eb450d8ced1062398480a8be302da3d8a676ce772042412c0f583850f1605b47c14a1b80da286c4188e61202a2f8c9068f6297c705645b1d377258d28fe01e8078943701b473b9021209607ac1c2878b241a3e0a3c5c159036a2f8c0fd43ad811202f403d83ad043e1e2c0a5817102ce1f2c45487cd05360e147308f6320624b1c90287c88f971d843e087c91d124b1c7d047c980ce33b23c5c21f01aa0224046806d028200c400e80e101e603a41d087831ade39847b1803d0f161f2414b903106260acc15a831d02ba02c480d8a3f04ba1a1c2ff867e8f9335bc13181d31cc200f410f80d5011202343c5829705660ad4058879920351e6e34186bc8f331cbc348837304b91e2e03393048f0703540468385138a06cc05780ad042e1a542cd872f0de61bc43688d350cfe286c5b143ad81aa022405e807b1cee408403181eb070a0eb40a581671f0600f407280750eba22d43cc87c9033606cc68243ad80da0eb40a047778d221cba1d6c0e1003a0e140f58da30112098c0d9819b0f061e6a131c0d5011a02bc0569157042d02f603d8263205a02f4856429580da05bc0a04175810e0384074819b03723e7205ed0d5010e087c1c2829b0f9622dc40587770f9a22a43e081eb017a) (q (ReplayFast.packedGroup 6 0x3546f1908b1bc2341a6b1c3211a4e482c68e4d6185a603426afc0091a87087c05e498d88823fda0bac7b303f50026004904b00f605d473b898d1a8642d40af8d5da6ee4d8a6add2e926c5355e04482d525961f8c0028d55a5d201da67dc1e1036a33ea6a1cd2b1f0605ac7f1818502a6350c15982b520da0c3c6a28d4f8366352e3bc93629a93035c24180b08ef3054c3bc4d4580aa04a408f80ad016a00c406b919504b9350e02a8d431a8a001405e4d4583c2054c03a4d4382a63504836830f036604a414c80770082146c8604d41843a00fc14b92a500ed33ee01e807482eb0024825807b02ea263678387e7836e0adc0448d3b000a4b2a1ecc68905890ec6022821d0443026490a829682eb412c0ba814b0306412c0f087e71f0505d602780d3011a01ac0f082211f060d4c83681751b4a368c04482dd0fbe21bc03280691fc643140748143084214e468f8715238d08860f081b5076242d40ad874c801301ec1ec8f07056e00247c181b9131900267838009044239da14cd2610ec9088601d82b705aa0ba43f14009844241b40bd80d900b60adc04482d525961f840048005255e34ec14c81b30322085c8f681750056339e2ab812097db481c03b4221856e0882232c1d30e5d0f66232831900f6339c7c18bed02960c6406a808d0112350473b803d00ee1d749288d1d19f50f5e1ec83d70dd5122e02b82bf091602c26a0c14b063205bc7f1806503d234748bc81751af52fb65f690b50632339c7c1823d20da015c06a8da51b4634fe13181d31a0d34f60f6886e9a370354683c72f1a0b015c15f868d0161339e6d28da3262e1e7c3e282b31cee052c0b38fe303d249d468e934322f20a5c3b1800500ed2fb618c8da51b460cd40be8fe31f060ec473b814f007a01dc9038d1c88cb119473b8da51b462fb46738f8302fe1f12673cce7216933ee0b98fe299cf00f40ae937700ed2fb61de807a82fb05f43e248118fee1faa232cda51b461e7c7c183b1216a20440e9823d20da2ea42328fe29753013c14a803101e60c4c3b08b13857e1cba3b0c0d50ec202c211ec2b5009208f2408cda51b46013c0c48262847b08741808297047a1eec3e643b184fe41b41a9c2b50443087405e407b813e01ec18c83b104420d4a3fec77d266609923bec77d21e11dee09285a103b51dd60db8bed0e8f011415d8d3a8443027c03d83b10ffa088478a83190e8e3c54740803b075d1d1e589877b20f518ce4198264875f4dd4174d2e900f108861d8809f00f60c6411083528447054c68e422185d20ec404f807b06321ff481590e31d02021c0f5822120a2226c6958fe91f2a05b418c889b1fd203a402a90e31b6a0234033809f0446057c86e934121de0ebc130821b20f61dd487485b1a70243c21d7c7c323f248b43d9934b1a9a1f7c1d7849d05b616c487682b303fe035c0d980ac84470c6444d8fe90c660984002821b044601d2319c31911363fa43e191f90f661d940fd935d044706cc3a3907a844320446838db50632027c3e28f951752088c110821b20f6015c13181b30c6605741b590dc8c6700f407290e303d60254963875d0ebe1d940c3922d2406497c0ce8265021213bc31987d5057a0b52319c74f0c6643c25d4cdb50f8a3e5401e8a6384c220ce8fc876500f1204687181eb1b6a0c6404f8fe92412052c0a78f950f8b01540e782628eeb03a4036833b06620c3c09285150dd608a41ef80368e8f03a402b8ce7023e050c187871506990ba61d8809f00f60c641a987470762027c03d831905d2132c828902b03c22ea4815808703c2019c40582b3260606cc3ba80111022021c0f082dd0fc21f7c3f2922b10de1ecc0ce87c5093607fc2b590ef21d217448bf480b80ce47b416a84970f8a1f8c87792f104ca18ac878863521d214f4688803302851dd6999826085d30ec404f807b05d20d2c41990e28e8f0ec404f807b06321d1c1a9d0fb205a1dd486a434b86961b741a94747809e02341d8809f0ffa40ac87182e90e8e06cc0e9880a903743a41e5863504ca203694b8418901736d43cf8f9501ca034c02781eb010e019c40582b301621d243c490ec8e930b743ef886f09361d22405c1eb010e47b416a84970f8a1f84877922b033a15ac2e7915b0a7a33ec87647fd8762027c03d878b8632132e9998d268763408485f90a7215a0e141d88f07056e298a1d8d021217e07ac8538385013e01ec18c808d099639dc1d88fe300da206c82583ab0f1620344058f830ffa4abc02a80e905360a6410c8011043a0acc01b933920da06cc68280b501ae346c17f830f216a057c1b0481ba04207ac1c28d3d1036073c7c1481ba0420e140f5881b1a7b035468287cf26960eaa40dd02101ca0e140d993388997023481090bf214e0e148568da3013e01ec18c84cb1036013c82587470f3e06cc7c180e526711e2e0f0878a9a37008468d4d3b810a49c269cc06723ed34de03392669a6b022c9b9474380d21d0a699c1e3249d22f604492b8917312749a948b781164e0a45ac08b27c122be07293149153021498c48a78b46462a452c5a12319228e39191909143078c9c2489b83c64d6a44cc49b260d225e0428e06912b008c8ae407980c601e203bc06300ed066e043819a84c3019c130409d810a027214bc089052d0676043819c833f021c0cf441b80d2106a20cc0690831) (ReplayFast.packedGroup 6 0x35d615993d1016135ce159878901611f4e24b849b093e3a5c750861d80e23582212c05503c209fc221808d043e019c04493330c3a01ac95584250936360c21d90948c3b35344379343107e0a5c15982b501624f4484c418d8c3a052c0c680d31c9606d43e9418d8c3a052c0fa821f031a392c0da8d831cd6015c6b9817583c205d26b9c2971abf0acc6af417582ea1f3a30ec1e100ce022430e80d301ae392c74e81b50fa6053472b8335028e14c42978e971d3e129c2e98dda8fa707843a6461d843e35cc6ba808d03c2087c03380890f9a4abc9a192f12652098418c87d30886392c0a68e5700da051c297861d1d3e12ac75047d3843e1f3497882610632019c04481e1255e4ca43e98e4b1d3a053424e8e571afe3a7a3e9c21f0f9a4bc413083190fa6212413f8d831ef642640a688b91fba426c6bfc52f028d35ce10f8d731aeb0a5c15a82b303ea35d473580571abf357c0564d7583ea013c6ba4d7383c21f3c3d98d7325ce392a6b9c21f03ea35e26abc3d31a21341e15980b08ee30c6496e41518012087c0a88d730ee116d63158d111e6d05460a88009043e019c044807b1ae616d40a58d071ee2368c82b816b1aae3f5c06180c501ae07a407390611b4a0c6469387bf0f8647e491592af22f2353414b813b093a0acc15a851f20c6411c2e7830f1a8a15ac6bf4da582d63f5c07381e9043e350c15982b5208e0c3c6a281b31b4e369414d4da78f9e49040cd8da587060eea6d1c0891a0e3dc40a5806702ae3f5c0748d1f02864d0418c853120c6349c82f81ed1b1747e46b64d579ae601ec044800902a216d46838d571ee135fe0d9819c9aaf35fc0118d5703aa350c15a90470e5e122c82d8d8580820eba6abc055043e362c0564d078296019c01e814f02ba3f5c82b8335028e14c4297905f20c607b49c845b59ae60544004807b1b0a16d482b8d631fae03a40b68d1f0632349c8fc876526c516d6033818502d63f5c07381e9131a411c18780230112341c0628d5703664d8c3ae9251030e21bc09a819d0b6a147c2b585cf20c5355e6a282b31aad341e6bf8d9303aa341a5d6c19b175a0a6a6cbc3830335364e18780571a8a02bc09482bf0b3e1cba6c2cd7302a200245b18f709ae7054403d83bd1a8135a6114825c9a8301cc1444d2f80f2346e9028d26901b041c4068108931b0ad46a04411843e019c0448411056a3dec07292c7007a1d743af922d1b0e1d04901826125560a6c2fc810702121c1c1c3880d85ce13c43c5c74f0fd5104610f8d41052e3dec3e692e9258d0546004821f00f605443b8821f0822368472044118302350c15b8f411e524ccc10f82611b260c84766418184fe346a0a8c181001201ec0a884111cc91dae1e584cb8c6a203495544118886052c265905701a6013c035808d043e418405e82b3260602c423384110ed63f5c0748d1f0632349c3e388490992125c24f8d848ed7019c04481e90642349c8fc843b1a9a126c82f44cb843e09fc6be9046884b450c31a8631226a36348a2415181aa01ec0c0814b001210946678ce90f8a392c6c18e6b00ae098c0e98d43056602c41de8e8902a2395c3c48ce9199e1e2c265461d85a6034424b84bf1a9a07b474f44cb9a3e051c07a80f31ad214cc34886eb0c3a1232212c0d500f600240278d2f1a860acc05884db009e4c5c0a5827f0ed604ac6b98425131a132c32fc27f06320d7414a82dd1ad21f8c307887f0cbd263602780d50162119c98181d3262e09fc6f18de117520c641a3833f1a4e0c4c3e38761109200c411484c9028614dc24e911a884b04ac98b827f029610923b5c21f00ce02246cb8da31b4a03940a89007131a012c21d8ffb0c6a0f2c3b592aa9b4b019c0448f5303d20c8469391f90876353424d8fb69b4744747f881e90876444431a849b1a71365e88c8fbb02a2400a697c3bd050510be1e584188303002410f807b030210bc3b8cda11de110be10f80670112365c72082b7256a0a5c31587cd268649ac978877104c20c6421787831cae07a407381351a9a147c20a84971d2e34441e483d3002e011c749442f9c8234bc2178e4a86c31f0c3ff83609b2f365c68d4d9381b201ac10f8d929b430adc05e4d9f9e52358c7664d9784fe0364035821f01124b2c15b8f291e82358c76682dd0fc64bc46c9c26125560c643188635052a3d0c79b802b1b1b0b4c6c0c4bd01a1346e10f8d0181120d4c96582b71df510be02180988303002468d8055085e36046bf8e6501a606046c69303016207546808d07208d340615a8d01144d363610f8d8b856602f20c0c18102d2415c6b18fd6885f087c044842e9a37002410f8d1b1af239926c4c4db0d79361606882d320c9360e10f8d7d856a02f26bcc04f01a6022496582b31aeb4c0c6afc4110161346e0048d5f1a35359697888429a3703546a182b3056a39ac02b80ad03a633a46678d1a9abf357c0c4807b00120ad4159930303a60ef46b282831ac635cc06a8d051c0610926b9c04f2606074c03380891c42387c8038ba906320d1c19f8d27062647e43b080310452050c29c85372272451c0f68d6d894e3532212c0d5009e4c0c0e980b100d602346a98d671ad20a540a18319076e147c69380d10f8e125c2688425105244d46b5c635083935a601880f3062609726b3c4010d22466c3104d539aa635443c490029acb))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac7f445b5807606dc0f08074882b0b8c1c44221843e105401d8220882b1ddc75c81850eee3ae40b58ecd02a6263477d830f010e078476680e7082a010479a87771d72054c4c68efb1a9e016c67f441582a6087c03380770eba4944916886f0e82228495584970792147c20a85b482eb05d478a87751d010606237809a82eb05d45f187d30fce06023e9cbe30072052c10f81e1010e07d4033814d0fce390472582b7036e0ec402382971cd63a4c957830f0a364ca4092802b087a037c3e98e9c8fcf1f9c42f41819c82395c021816b1c9505d610f818102e9341679b8cc78c6a3d020bace41056e06dc0ba829697c7087c1108e4110bf360c6634221836e0adc1104435801202f43e5807b02a20ef4828441389da1e2a004d0210012429a05ec07b086a02f4856902d21aa3a141de9055090a104c88080d7090a0784043821f00ce02341ab83a317c601dc3ae875f030e48b46c3886f2406349c955829b092e0b943838d051fde0ca4036816b0ff203447ce885f05a603940da8109220e1d040ce84f1095615c2682c0870ef3039c3bc4be381ae087c01c804121fa120c05882b3052e356c3e64779843e019c03b875d24a248b44378741026a3464955448582b2054c7ce816b1fdd104e0f084131fde05ac67d8f9c8827039c0438413008243f42d5806724a248b443781352556125c24d851f0c56355c87f4413843e019c03b875d24a248b44378741026a4aac24b849b0792147c3158d1482fb369c24d807121fd02f621a8ccf00f602f48538db520563a040338087090a3e540b58fe903d2039c0be905102a6226c18c877921da104c83d830f00aa06340b58fe900ce36d49b1875d0ebe49444378819026a2f8c10c8015000a2c4c06b80b104ba119c241860f07e2439a5f1c51f092e48b403381ad0c5610548748d1108620f2487380410e81104e0a9806704364d7401f8d330eba1d7c3a2849724a248b41e48135035a147c209862b1a2243a23bcc16b1fd240ac0f48055010e02343bc84970822126c24e80c321d243bc1dd839f0dd20bb417d81850a5a047c2e781d50b191de60a9861f90de16ae3ae9362890b40ac04380670746039401e83bd20a207840da8159258e1d743af8763030e21bc90187b319da0674083810903fa0b8c1c484ef0b56201c43285708823341424d807121d1063606b81d5090a02ba05ec0bd01ae36b421a8ccf06ae01ec1d18db3031a35bc7308d5f1ec601546b98d42831b02f406b8db3098636b421a8ccf00f60634208805502d6187c0a98d43056602b405881d51aa5187e0b5805501ae130c6a182b3015a02c40d981d50906121c6a987791bfe1cba208c1e101ae087c044808d0822052c0ac81531ea601b419a81470a5e14c47de8fb7094e34e431b83ad1f8110461ab841100ae07d406b8d43056602b4058848503b102f605e80d51b5a10d403d861d0c3e39845f18f6302d63f3c0a98d5c8c3f02f406a861d1b5a10d4667807b031a351430f477980821de403b4d458296357230fc21f1a9601540b58d5d02a635446be8fdd1a860acc6a281d50c3e36147fb461f861e146c092803104ba187c3974d45861e35126a5c1e100ce02246dd8d5d02b2054c7a98335028e14c428f8fb709364ee230ec151202902f630e8dad086a0d5c03d83a31b2602f47308d5f030a3d8a05ec61d1b26052c6d68357031a02f402a8057082102f60c2821f017a0acc05681b30296352c3bb81791ea536ee3bb8fba9b2705440c590148c3b36b421a8ccf06ae01ec1d18db30c3a35bc7308d5f1ec605ac7e7815303c6263480d8dbb1b25357e10f8159007a4b1c4c6875d0ebe406c9168d872406015c13092ab052e0a6c38382b3259e0b94056838b0366200c08387fb01c60ca230ecdb31b5a0d5c03d818d0c3a007402a805725b210440ac81531ea510464c68411036a3dea30ecd5f02d6078410f8067011202346df8153200602f415980b108ce4df424b849b093e3fec30e90089b7f07846a182b3015a36ee0d992eb26c536e6376872e9abf07d46af8d429b6701ec0a883bd202910d622184349b5f18c48c181ac9b5b0024810443580f610d48569101011a01ac0698da7205a021c86a821f220a0ef482a81e11b57300469c4da98a4204ea6d3c497093e369606882d3220d30063188635220e363487f443580f63004853843521d9368e437921a886b40ac0438067009e034c035808d04fe43c483d8435056602c423383bd20a207849be8d05892e127c06882d321e510d610d82d90fc61eec97881ad0c6a43a421a90e7009a184c11f4c019a0a30048104d0580e60632674c04f043e33a46a182b309b602c2674c04f00d602f4159828307ef02b40ea80b1011a0fdc682848c87ef0fdc1ff8401175a0494018825c975b043c1228036884b05440fa8009043e35e20c6c151001201ec0c684250186031406980d71d3a061402a81e100ce0224923816b1cae039c0f0821f093a126c74f8e97175a0c6469387bf24564abc29682970b9e173415a856b0b221634735819d01de145418781b3024d2eb61dd8383073e2eb417682fb0366047a212c07b001205440c6818500f600240a8818d084a07846744d73856602b405881d50f1133a66d18e9d19d2333c02a8d831cd6364c0ea8d731a85368e02a808d043e019c04487d31a9a21bc9a1883f052e) (q (ReplayFast.packedGroup 6 0x43dc856902d1ac63fbc0b7807b043e021c0248f21020e02ec0f69103220a109418c8d270f7e1f1c8fc92c124064abc414829b0322065400b8f9d01d2050c28f853d1ad643fa00bc0670086005c084809b07d2110487e410782de0364035808700ce041c18c8d270f8e47e44148d4d092e44140a88143005605d60be80d122020b4c21c9107095243fa0a8c51f0216440421f843921fa43fc1e586350835042e24d849d21fe14f4881410781b201ac10f808700ce0a543c1802b01c23e740dc8043220a30049558d390f7e05f496092030e8a440404d8109087e0fa487e40498012435405e90f7215a40b46b18fef02de036403d806b043e021c0338dcd1b9e013c3cf82631f3a06cc0e980e502160c641a3833f1a4e0c4c3df91f924064abc14b82b302a235340f69103009242143b08031045214dc0a1404980920c040834151811a125c1db80d0821705bc0278dcf1b9a098c0e9879f02e9002605e807b0012054481590dd010e042c0a582211d02055c0ae8fe91f2a03a40a193410a6243bc87481ed0b6108860a590dd2056021c110905103c2056c0aa8f951fd203a40a18d1f268214c418c90ef21d2129c30e8d3684434374815823d1e2a088405d81e91fd20d8487883b1070e43b21d8c43f0872206c873438785ba1f8c3f492f110920994264863508de2c0a110cf15044240aa1b0c319052a1e0c00e8f950372010c3a38d3b20f60acc32f90f08443021c033844121ce110c21d90ed21d211bc110423d81b20234027823d088610ec87890ed21d2104431a838704c9042e00480bd02a24374815807b076241440f0810b1d020d8478a8435807606dc03a436180ce021c0f08a491fd234ac7ca85b921da10d41b045b981d205b49a085b921dd0d8606b8361036607ec03a87b50082497c87382d50906341a1b0c0d7015a02bc159848305aa439c3f1835380823552085d0512056042c815905103c206dc3a6410ba1ba1dac3ba8fe903c2021c0338f15011a034c085835302d23e540da81fb0f621eb4978886f06c209921a9d0dd02163c5402780d30ed61dd47f481e1010e202c15980ad036607ec3d892f10efa0992085cf1501a602343b587751fd201ac0f0808700ce0e8c18c831b06a605a47ca80e5036a07ec3d887af0f6a1eb4978922b24be21bc67682d5092e0e24068880505a61f6487982bd0092042a1a9c0d3011a01ac0f080871a3e03a47ca81b503f61eb41a9886e8eeb0c8468e476b83c21e34928925f0f5a0b540fd82b3036606dc9818f148e9306b400a84188c3b18d487843b1817a0ec414443eb868e0cfc37542418c621a7a085c31b06461ee4901806704360c0412081ad0e8a042c2f883eb0c6e13c41e888168b6b0b4c8b844858bfe19fa21ac08700ce00e402a805700b201dc7ca907b21ce1d7c072821b0602480c3dc874502160fac12043b18012054481583b103da07a48778fe9084a0c643fe442582de35fa1d8c44302a20ec400443f78d0619fa1d8d0ed2056021c0338748870f48b43ef87c7109235d416c436180d6125c06882d321e618c48784353892e104406890ed05a643cc21c84a921d108f66da8db70f3e013c86e831906423fa40b7826303a605d65d4828282a3002410f8da10012087c0448067017a0544770903102ea052c11e861d02be05540ad92cb1cc23f3c7b182b301a6013c21d80e90162110c81b934108ce40ec24d903d03ce4df211ec14b1ade35c43e28f6302ba39842208443087640d481d903f206e126c3b5417580120544770821f02ea07d411e81e303ce3f3c81e83531cc20d84074842486c32d8c7b1435380da0d4c80d805701124b2c1598d7101a64c0c05885a31af205a41fb84d109b22fda11ec23d1aba398211ec21f01124b2c1598435260505d60a88ee1202a002405e807b051205d406a90311ade35c4027879f1ec608f480d8361009e02ec06a8d6f1ae2087c1908d270f7e1f1c9578849052e0acc05680b103a6119c3c484c9207505d68188d6f1ae205d43cf87c51cc2059c5228fce82eb3d8c06a9031011a022403381751cc24b1c3ae922d10de349c955849706423f3c03680d105a64104318903e82eb40c47b1823d2036015c06a8d6f1ae205d41b0cfcf02de34fa0bac321140d0546044800900ce02f40a881e102ea3ca41b0814b02aa056c7668eb901d2347c0a19341063214c479f8d271b163cda1b0cf29043e34040f08d9f06c239043bb8eb900b61d340d9838686c33ca46cf821f1a0207840fa80530e9a06cc67e816906c105d60a881e10112002403380bd02ea0ec46ae814b02b2057c0a98fa11fe203a468f814326820c64298911b1a4e362c888443583661d32212c16d26810ec60f0808900ce3a241d8814b02aa056c72b8e4b01d2347c0a19341063214c474f8d271b163a5a1d8c3531cd6015c0f08d631cae1d340d981b51c960e1e0b6836181d2347c08f831905fe0d84693422189364df20bac425017a0024069818319d102f603d80bd02ea42b481690d51e42021c1de905503c20e1c7428485007608847ce816b0ef23fba110c48504410e1e790902d20aa06dc1c3827f21090e1e15c83b084430d5c0dc80e50076087c043806700ee1d743af922d1b0e1d049018d2725560a5c14d87070bf20ae41c3880c82eb02f403d8009086a1f2c0ba82211e2a16d40ac81531f2a) (ReplayFast.packedGroup 6 0x25dc17283570126023c70d858b0b1a271c2d384eb09ee26e47f788e906ea255c08283051feb1fcc4298d9e9fdf1c2409881010a4a46cc2864f7b92ee0b9404680911ef63c844984fd78522112c8718fe9064a429a7bdc35701260234015801b011e0df41b988e912ae1dec1de809f1fae077407e8125060a1bc43f8872f11163dec345868d0d0627cc4d48a051fc717cc1488fdd889619aa7ebc5a10b2e26e44e88fcf89de3f0608191ae9f770c147cec7f510a91dee046802b0036023c3bd4f6b86e6255c7ce8f6b1f7624c23bdc77b03ad3eee049808d0122023c7d4823b13e6121450282911dae0aec8124fa9811a02440478ed3202e0adc80c4f9d86e6255c4bb82e506ae024c00d8091005a08e417387eb25ae0e3c7c1893104ba0a442428a049f0702340488f209ef727447b8c4f70b193dae046809105813ca64f2873d14213c8634782c49de3222c4024eeb811a02440478ed7201e06ec7ae4ea180761f4e25087d29d13023404882c49d0b05cc1e34e6b8126248c3a689269ccb1cfc4ef4e4b8e7e249a718c02b1a3e05e40b980c707760f12707ce0f1ed606e47754e2b8e76244a712c6f30e5d35566aa87b09c471cfc4834e1f8b5a15ca70dc093011e13f42c64e178e7e25aa708c73f130d383e0da81b71d65382e02c80b09c0f08cc11a86ea9c031bac11a839e9bff17842e64dfb88be4f142ca89fa9bef022c251886e9beb0e540d44df3844e0aa26f8c4fd1a7d37be2f986189bd7372c068808f073d379e23584691d6937963c184169bc7037406a8eba9bc300ec235809a9bab0adc6ea4ddb80b604926eac099242a4a426e8c64504ed373e920876f013537369bd84c89b97024416580d09b8b038c0738ea4890f121c34780b08e8b1d143af4dbf80ca4ef26ddc05f006d36de30387130dd5029e34a80a7058936d616a87bd252136ce10e82b5052d36b6254862f083136ae07881489b4f0e546754da587660bcc1cc4b0387462c0a6d0c5f10c2d367e276850c9a9f044c18949ff8b321cba4fdc4fd0b1104a607581a8824704a400e812293b7353c4fd89ff0e7a15844ed4d9390ea22226c5c6c70c31360e34586bc9afb035c0584d798fea0c0a6bac8631ae720e423a4d7185da0e7a6b7c84d10e61854362850a9adb13dc28e4d6b86ea0c5a6b1c7150a85357e42785109aa7222c3354d51910e1f526a7c73b13fd352e8e28780869f1c5409e834e9a8b0a8c1cf4d438b2e34fe0d285889a67021c0458a0709de3476430884f0a19346640c88409a2b180c30080369a0f13dc2c34d018f5233fe08281c299f71f7415e4ce9854619ea600c2a307312f8e171838e9753089c1554b63811602245244b0383ea0f02272c4b109c929262f9866a948b0dfc38e4a0789de15da4c6c2cb072a0eea42fc067104e4a6c8fc929f001a06b240dc08b094a21ba406c08d01aa0342405c5950b191ff602c80ae8fcf4b0441047d3879e1f2e20c876b930201e2105c4bb0a6a1dac2c0820b0b8d1f1606e84c08f73181433c47b59a9a2ccc1d5479f8b3a077a3c4c04108321e0e4c080768efb3d0c31b8f368ef3013c057429581e20a523bbc5c509fa161a3bac0f103511dae2c08cdc8ec318bc34f474d89fa16442e085868e9714bc0a4474781d6071c0d446cf808e11bc04e44858d0a121232fc1a9241e03e42c3461d807e01e22fcc5f9093a129c89a45f9a282126c89b45b98c76190437545b182964d0229bc60d0dd513c62d0872e87bf0cc419d83dd87be0f7437544359052105a212c0892441104604483850d9d0f462cd848c876348140d6438791220d864308570864718dc34f431b8a620512180c2eb0621098e25d8d10847b06dc0fd4221893a21ba0c8c03b08de05f603b9311013505d63b3884909990576343867e82b71a0c39741518bfe1882085c06d01a1041e2f88618817b00ec03b407b870a07ac0cd40498796105a00bc6a901a1002603d80bd001242b481690d521ee019c043801702960124742815f02ae057482a8fef1f3a1e0c07483192682050c69391030a6247e40f68d6d21fd01260a590ad21aa087c04390f7009241540f0815b02aa3e747f780e92682050c8818531220a43fc31a84a71a710126856814b21ee03640c88fef020e10ec87f804900560a540a183190a3e349c3e3882902ea1072024d0ad00d6021c02481ed220616d488291070c6a0882024c06b043e0122083c06b0216440421c910521fe18d408392ab00561f1c0a1882902a1042e085817d0056050a0c8c08700ce07a41908d27088610ec8fc9101265643fa024cdab2209005e004902d21aa42b405e90f700f6005c7428d631fde012482a81e1032210d47904191811a0784036808700ce4d8c3ae922d10de349c18c819101ae440467d810b1f3a03a40a4419182fa041c880819121fd012602490d484431d2c955419580da0eb20c8c431220a43f460080412556481403b40499ac63fbc036821f010e019c9b1875d0ebe48b496092031a4e4aac18c832306361e0c7ce80e5007a1d042fc80491e4206e4084809b09e20fa440b83d102eb18d48824049811a03546009104802f002400b90d5009201ea083c49709523692024d0ad205a41540f080491e4206dc882843b21fe18d490b92aa809342b40f0806b043e021c04680d3220a300469c849702e9005e00490d5017a))) (q (ReplayFast.packedGroup 6 0x5dc0a14f75898e0ba617488429ed70b3c9e44f69818a030c3584f5f88fa37561ea845c8b0316048ec47a1870a0adc3d0819b000600446ea47a18f4249049a1876f117a001404c4f5d8ada067a7acc06503e235327a9c0d5039202b27a8c4ff1e9b0f8c375416782ce050a78fc58322bd3c3602e851b081914e607a853902913be60e681289dbb07bc09d4ed98b2a11543bb4b7381d64762567c4b90ce60f8c22f4aaf9116218a52fc8870fd518463f587f50e9e22cc308871a942f2abc52f8a1702062b3a52fc0ff020a297a557ca2f155e04045b94ed38be617dc6174e0f812e383a768c7230e5d3b3e27a8ec58e2a1baa761c5f30c291b0636086c3235d39ae2ce85ec86d30da48e54e658e5a076c0ec80550161392e2fe86209c4720ec43c4e178be621c444386649c230fec20380369c1f071442e850e9af3016405a49cba14242d433190bc934b17cc30b897f9af221ea4bec08d012225b612682c092d70ec403c496781020a2a4aed0e11e5a0adc87c49499096215c292493b8126024436c83f6924704046cf492181fa143248fc91f1d9e11a4764491f88d611b47fc491b8e161c72249c093011a1a1c24949178e7627aa485c207078d24261f68903913a2406429850a91fb214c44e48f78d161cba47ac009018e23c61dd83be91db1a9c35b48cf84260f1a2b7c59b11ed0026718835706fe3dac00488cf1f0624641be837311da23c42d0856e91e3245c46282e50056006c048808f123e049408183050fd61fcc3fb88531ea223d428648ed86e6245c1be88c505ca0d5c476891f11fa3f02476c8f10adf250c4918373122e0df4462808f11da15bc07f81931e8e04c4490873f0a8a249a47ec093011e13ac277858d124523de3468f6891eb13bc490873f1cd523c63cc8e4a91cb185c46ec8770fe1233e0048f831235230e12882c090370b8407f830490030b84182456f8056006c1be8373023d00261bf8f6b1c6200242b7895c8f33023404789ca8adf1bf41ab80930056006c048837d06e6233c49d82e10ade047c47b80ff060a1fac3f9885710a61cfc4c3879912fa250c4c2854512fe04c427985251e9a3d4c2b68f5e8f33024c2868d9f09de25fc3a689848adf1dec1068e1080130dfc7b58fd71c620234048808f06fa0dcc004877b077a08344618e170ade0df41b9877b077a083446180c7012602340418091005a1e6440d880111ba0aec76283251e0123767f28325213d200613b827d1001206e046809121a20aec78748018c5607ac1d3881b1e2a3b1471d80651a6a3c4c32288011e39206e31582bb008a3f9473e90d500ca1f4c869864521b2200625288008f330df41b9877b077a083446180c701260244016879920ee40247ec907b20e607ac13b827d00ca18ac7338d3520f2191483f881b24851e6639f809301220acc00d802d04ba121437782790ef608341de808d0056023c46e879903ba266c092894312d523762d1859712d6266a461c2b30126023400d8091005a0a4446e83851e3e230c77c48dd85220acc049801b012200b476c8fa91187399412e400986e60df4159837f1ed63f5c71880bf01260234015801b012200b4047811f00120ef410b8e2b11860a4447288dd1ebe3b6446b8fa90de2166413c825d0f323b74242809713492376015801b023e02340c9838511ba3acc15b8f9891cb0a441598093011a006c048802d1272232c4b980ff090a3d7c12e896d070a08ec77c48c3817e085c1de802b0036047c159808d012200b404788c31272232c07f8d251eba3ab47c58193012e0aec4b3895f1eea16443cc48c38056006c08f808d0122023c2b781931e1a237475682bb1185237646b894311ba03fc4a448c391fa3e3c7ba832504f23dfa2b7ced71f96409481483250576407413c9016801300ac1be801b06e6047c1bf8f6b06ae38c40498091011e239447a88f111861bf41728e0f1c460a441c2890b090a242411d82e70fd61fdc19483270e7e04c412f8907120200243a689030ade1d3c2f783f69c47230c015801b023e02447618f4d026224042a58e229d87230c06480930122235c4a189031d863f54098854712013b0e0a68fe90ada3fac2a385570b8d383e0498091011e383c242890b05223f2c7ae814d201d383e47882b3003600b4047825d121208ec7ac900b029a3f1a472c02b06fa006c1b9811f056638c4049808d012200b40478ee90522383c7af90111d863b440a688e5118e121412e88e304763b4a707c37d06e600ac00d811f1dd2031c04683850776383a808c2b7037640427afc08d011e3a9415b8f5e9dbb3b0c76a83251db93c3604680911e1a06e47c54f1f85720ad478f4e65890a399276cc08d011e0ae415a8ed89df33be415b90829ed3024c046849389be124a775c5f30c2d3ba60488eeb1dd206dc0dc8f689dd33bac04680911d5a06d47744fd7818e024c1dd809e9397167410681da92d7024c048896b13963f5c4ef5009a0ee3f641929068a00f17cc14886669ee3112c2b8466988960a443344f5185ca40224a1c093011e164c7b848fda00e3d241de8f5091af23f44a188c7020a235a4a1c10101fe250a47ec8c311e2040c47e50098e1204c480383289e933d1c75181b71e91401e7a683851e8d3dee38491c09ed7264c7b58f7b121e064c4e890070b223ca2803c9931ed63dec487819313a2) (q (ReplayFast.packedGroup 6 0x1aea05cc0850112022c78a868f19e2103c841808b010a02e4720806b13ba1df432689da93bb021404580891e2a020c6a840b98172022c0428cc70e85275e230845f09ee0f5428e4989922a24742338989018a117c1ea83db09ce01fc2224989931226762568f94931302dc04480850e5a245448e846707621a3c4eb899d1e32408434580830116118422f89b5006a00841ea80d104ba3c4477a89dd098611cc78d88350c264b5c86a898893bb02140448f1b0d76184c16989f50e6a3c3a4cec087010a33c44ee80cf097212d415582ad006a08d423181a50b123b547728edf0db626724eec46108be00d41f08d3f055d275e34580b7122a0ec415e891d0116021404489d71e32277426186b308e63c74815c835110e2d8c39889f493bb245448e846713ba008481549dd816e2454347891d08ce3e540428089010e3b5c345872d08c2117c2c2803500660f541ed825d1e223bd422280811e36047c3098ead0a3a285a4ebc9150d1e0af448e8467011602140448cf113ba130c35984ad08e6117c41a83db13ad43b600f802120a30aac067845e93bb245434789dd123a119c15580352057117c7cac4b90d7527b615589dd859a1aea4ebc64d110e276c2fb866a924b18dc3a140b7922a0ec44f680b701ae1cb406a85ed057a1a3c045808501121a2c4ee90ef21da41442e9892512a6275a4eec0c319e2277205bc68f123a119c0588055009e02cc0d98001016e021c0458089229a43bc8158e811f2a0724828815900ee17563b187b30baa07f28a6c4670162015c0278cf1050945060d2858a93db245448e846713da031406b80d308be0f541ed844493db2474233868f1c1602c4010804f08be12b425a8444936b1cb4495c1a50fab1624374839e857b24740458085011224ac34589ed04760af43ed883b08ea0fb44da85570faa156c39f8a02a1ab021c0448be29363030c06282ab006a117a1d8c91513620ec4044808b010a3c5448e868f08ce000486a914101a60ebc7405141810a02240458f15010e40ac00080b7016602c40d981c9039a013c8288f951d02056403a43b193621a3c67883b10186277615582ad044e021c045808513ba3b8479ac3950786036414249dd81a60a121d8c9150d1e33c44d8868b001a022c04289dd21064504113825d05563d04029805f059a390479a8f4326fe18c41d85141810a022c84180831e820a1403590251e861aec31889db08721932812c4bf1aa30b3406849dd923a119c39680b30162007c15782ab019e0b2c4ee8e6507361ba42c6928893bb07241e149b1922a247434784670002021c0428089096e117c230803500420f8c1ed858313623b5c05880d3204a0ebc72e49b1810e021467882af0556030c16582cd01620e6c7728edf1daa1b744cec6370ca6276a495c68f12551f5e11d82bc8fab2474396808b010a02244ee86890d0a24944eb823b057a1f5c3ea87db0fde46dc41d847507ce0fb44d88d510a3a26742ae80fd13c6237c1af830a9aa3021c04584eb09ee15dc4e44cfb841a39aa4d1c1a521f926762b089d707da156c4d8491d8d162474346899c923b1a3448e495396c608ec4a7ccfb111d2476347808501122474341823b13460af46a88b6292970bcc1a6493d83ea0f1a48ac68312a61a2c4a78b63111a20ec04580850d1a24f423a868f122a022444787dd1296184c15e494b8d16253c341895316c6222443a85f30d1a24f430a91411296451e39e8958a2830fb42ab8940a2734f34000800f1bc944d6437800f082d44be373864ea25717fc3428622a23b0bb41cd47cb81ae02ca3a1c7cb0e85442610f8266a20f0fb46f75105820a0fb469851038e0a1bec3808cbe8b0303e42c0510180d6034c2da477981a61de287ec4f70b1143ee3048036a1ef290c51b835b152543ce1e68469089d43c61cf83baa1cf19dc6fd4cf1845a33c2871c31d1a6d0136026861307e1437625b85830b95436607892d8a1a3167482050cb844a09da860c2a3058542fe9a2819e8f7718dc0d6423f8eda1eec11f50ad8da61b342a1509f839202ba84dc4ef0a15426626f86bca1231a9c326508b8b0606aa2f2c5e50e5d14a629486eaa10702140458f06a0ef07c42908134a0e706ec04d48b191621c6a836c63520d3217c20f9065801e26fe00a8d388dc3169c066807100da01ac01480250dc21b5c39089c5278e476c2a18521112a26fa831c325113541863ae8076a0b70aec04e5059863234da82bc1531edd415642a87f50615412e10f8d38a08f11b422750418d1e1cba81fd2f317e53a7601280190de61bc40924e439d3a11b4721503d904a4a6c8bc929f001604d281dc6970d6d19462fe86228c9b194436c864ca06b1a54397500d83c64032819c00f083d40b686d82b721e9404e816901303723bba816c1bb036a3b7a814c6ef11ed40860668029203140761e7844ea03706cc0fd50198d1a1a0c22f47cb802a00143e550178d16188280ac8190ebd40463ae9227082d403e387836f0e39402e349872e8f130f2c3c4478b8f160c0a804c97f1b413fe63868a449fd70dfc037806b05113fa62cb81a503b13f963f683049fb3165c3974fd782063ea47eacf9d0f013f2e2fe864e9f8f03fc7a44fc189da3ea48d9919e9f53040c6cf4f998ec6209420b800700ed3e3e0f283aa8e871d0c0d64f8b85620bcc1cd4f7f8a62) (ReplayFast.packedGroup 6 0xbcc91980971556329490f83050fe21fcc41c87a9246f11cc2eb81c4a43f0d5c90f5233987a30cc90487f310a6367c2a88c1ca46340ec223825912e248547ae9233012e2aac9188cb8a46748c461e503b888e09644b892151eba041481d92330b2215f41cf82df0dba48dc39e8a45167948de5a88b4507da48ec91ac3570e3948ce12c8971242a111c7ae903b020a1c8c919873d246a0fb46d28db916122cf4170923724774884182523786ae0d644678a28a46b1c8c6dc8b42a46709645a892318dda3b42917c10508ea20dc41e884f0f56143c67f84eb031e162281dcb2316421cf4376919716393d76082873f0e7648bc81d8097155632942c88d00955708ec1f68aaa9a0304146d28bd70faa3d740c78d010fe540ee6198da50be648243f8888b207548be39d8105168a2c8c6d283ed16163d74910cfa70fe5487e38e8cb8a42b48548cccf95233148762fb86990cc9485612c8447242a16448f291e70be60fb490e91e8a42b485412c8723088e36e45cb8b6d15fa17cc1f6921d812e11d441a8887207740ec332521b812e11d290cc73f1e1d485e34b8648a42b096422390510be61cfc39d8aff16de2e5404b83ed08ea20d444386650d2e484e27186b4a0a31cec5cc42bda0a243b415e81a503b607741038124a4232ca439e8b2492e309644b8494fa40e253c907c73b18c5253e39d8c151652253c62d52078e762de2562cac90e7a2b1256ecae70e7a2b72788c73f1e2135ce5a79207012e35cc3f8520d98521cf461d5207969e481c5ef520ba4121cf45d79207163948265918bb5240f08ec8fec2e1061147ee615873d187947de65c873d194547c6612873d186547a657f873d15ed479e5b7873d16d147965cc873d1719478e17983b30735476e389894aa38b08ec883494f8476025c4a78a4892e3415422f803512e20aaa828c031006641427cac3e307aa1882496c057015d09664ee8f9504b224b2408c327102220028ddc8dd061146ce43c887b0fea214c7dacfb5061146c6138864ea3370084057492d85860b1402b892d015d441612882c29f6b1b242874fa790a61442555d1071c4611d212cc9dd04b22aac14e905508be0f847d885911f4d3ec678c873d0e7e319212cc259155744045554f518e7a32aa12ccf5113ba0a8412c8aaa9ea327747ca8f5120aa117c019802107aa049c7d88cb519822e7c61c8aed07da1cf40828d31232e32aa7d8c73f0e7632b465b8ba118762bbc88291969ea30a744ee8f510b22465c3698fa78b120e5404983c320aa0854954845e9ea30a8414e89dd1f2a415422f803300420f54093919b23463d440828f8b95e21cf45704f5188be0f5414684472362328c6158caf0be629241f688891f621cd43988fa71f6a0e443a9839507c21c8c2c48f8b0e562f441708703112213b463b87111ea146c639e8cb9187a29241f68d5f1111468e5d1873d1725466e150829d051a111c39f873b172a30b45718ca507da04145248d3111123b443f7857d1eba3e2c5e9425984b200cc8ccd05508bd09662fe86230c4209641ea917508bd465e2c88ed0a0ab12b482a51958a0a069c2c45191895a117a555c6bd0d6e12b43a94aa995522aac8c6c3ed2325462e39182f31b6d46261ed84b508bd3e562cb81a51f29460e0c78574a0b7416c5035181a3760e3a8bfc033004204928bbc88b149145c62768890a2df13fc01b516b87c64f128b3d1c50829458e4298878a2bb08d41138622a2af10047255151915a1fb44268305229f1b24286514da29646e46cf4f8b87663e2a26cc4d90bd91e8e3d181c4a28309443144c859936318c5ef8c85152216a47e051018e162912879c5ad0b5e30fa873c1050206287a860c03705f6420e28086eaa0e713bc50391b90a1531ce2db8c729ac7140409f8d62a0b71e8c67f4d539aa6218a82ac4b90d712f8e5f191c505cd40ae44888890cd53fbe39e8ba09f2b162436987210e5d3d761ad88009e871fd44004f3591222222798d0550a213c7611682c905613c6662a873b18ad3c4639d8ae29e1f1cec5ca49e793ce1cec4f04ef5946a3b9639d8a369dc303343974bad84a62eb2212c1eb084910460f584109dbf12e48734ecf810a4a7a3b0c4a90ec137c624f84c89ba302348804d898d1243026a8c04520b534fe0f68f5c99eb1bc4767448781ae121a663c4ed1fdd27763468d88916f129445b48b5894222d2457c159115d22a601d88a89347165c8a049898b26268a48ec49921e5245602190728927166c249477181e23dfa370c2d11ba10da62cb8df0819b1c8c013871f01960ac401291db24aa01b403589c50fa2039c0388ccd00521c8406693c5199e12843708cd10b9e147c0f4809f0ee20eea089c11306d1063602a818c8efb19d467a43b18d1e1a0c34682bd0762031405980b1136a008423143b18d1e1a0c34682bd08c2117c4da802101690af64d890ed016102de34180b68173015c12e40b7816e021c042808b13123b840448f1507623cfc48a868f0d1633c484180b9019e0aac1568227072a3bec798877d057a3d0a3bec08b010a1ab425e8f4113b618d479b42bd8e6e27d411d8932817302dc4c4808501161a2c1d88f3f122a0af448e877d0172130c359847320563d0a3bec085016e022404589891e2a1a3c67880871dc2030c15582ad044e3cd205cc085011602e479b807113ba)))) (q (q (ReplayFast.packedGroup 6 0xb8438185f7243a1544444917118e12a86082868b0e5a47dc27185ed03ea084c2a581c5150e31ec3d3884f1f5125c612c8835107a104c2238097020a1a2c4b88cb90ac215446528c7d1b3e214442a88390f5648da4b8c41304b21cb441a883d012e1a2c34783b10d1a26d40829189232a1cfc6808ca521da138c09385ed1d6e3af4109854b028631f42908ea288270964347868d136a104c564873b158a15845634413906a20f412c868f0d1a1a2c810872d0e52111c0828971154217cc11d8af322021cec8ca91fb0b0a2ecc17087030a960c242098c1a963b13b43a74af38d1a1a3c5798af90ac21cf4613920b14be4872579c73b0d1a30d490e8fbb11112a86082844723e21cec6188af917620b843818aa115e61c2c38e850d06ae3d0c42a4af39da647f46174aa189da153460c4971820a1a3434590210d1e1cb4619823b12e230f42a88c1d1b3e215457c87f524112a5e08291b31bdd25c62f991890126111c39f8c2d12e2185c32a84e3186e17b4579821509721abc068497190e221ec44387f51492345c904483d906a0964347868d136a25c441e8aa50e764404551483d907a2a5c1f685f3106a111c0828b1c953b48844004a9784b21a3c34689b5106a25c4591873b22022c8241ec83d04b125c63478447107a17cc4b883ed16722a8455286ff243a222443a86150caa2a8c8078551152e2a7417091709673111c08283ed0be62c766af8837111211c62388afb8cca130c34b86ba95f30bcc6d283b30e1e0dbc678834c95533e9c43c49718d1a1a3c591873b0e7a2c842b08b1c907b1a2c3478b450e761cf459c8b42906b0964347868d136a0ec42238971155220d441e8ab495e72be4326483d8e7644045594835888e0964396868f07621a2c34689b512e22aa45798afb07da17cc04b8475106e20d441e8875110e1eac8838a490cca0ad414687d5031e070c0e0810103ea3c8c51b8b6b86fa0f1a57dc44707622aa43468b6f0e7644045b64af9812609bc35d84ad23992bce5cc873b22022e5a554c68d0e5a2bcc57c8afb156a2ac490e8889111a21d4427883b246a29143868aa895f70fb42f9809708ea20dc41a883d10ea221c3d591070c2a292433282b5051a1f540c781c302022bec6b98b6b1e471cc47914b6b8ace28da57dc73b0caa2e7257ccaf30d1a2dbc5b5921d1112223443a883b23ce158491a4af38d16487c5cc45858e261c8c04991e31b4a16148768e07231600da4b8c2590d1e1a34345844715f22bcc57f83ed12e21cec8808afc92e31a3c3458af90be625c457d8665111221d430a865515fa15848f449b58e5a0af44da52358bee48d41f6861508ea195404b8ab2a46b1a34918cb6f0e762db290fc73b23ca15845cb521785c20c0a90ac8dd061547f679a921ca3631b9c45151998e260d428cbc71323613e2e7888f8aa29f33c44a54fbb8fde213c8a7830884b3277412c4e239f763ea26c7c7190c2d35ce5d186991735345e1468da493df0ae45244971a4a62bfa495c4751c461862329c3ed012e48ba12cc97112561c8c4f7825915ae1cec39e8ad5242e2b3212cc9ef04b2318c391873b0e7a31846dc859118a509668cc89ef12e2462412c8723088e194c6b991970e7a36948fe85f3242a08ec91880971a2e36e42c8857d17720e7c17086dd1b1e20dc4448473243e19926c7c7ef246a0c0a68bc723242a1cf491880971b4a24ac5dd8fb105c216443ea872f031e48cc33287311a2e363c91ec057016948ce444888f0fde1eac18181c106ae24f2918cc13242e304290acb27242e48428fecc59242e313a8cbc9ef088e09648c489710ca61c8c6328db90afa0e7c81dc6dd148935ce5bc8b770e7a1bb48cb8b70953f11cc26186ba8ca71c8c38b8fb10e7636942c88b791652316c5de872f0be608ec17086fd06b61b5436686d106060e643f887eb074621dc44587f7064e185c332825f0c621a5c3298c5e93df25c449589ef153e2bbc39d8aed0dda1cf48cb8ade953f466412c8971125627bc6b98723088e40ec54f91fd242a17cc11d83ed220e21c443c888710761994238921f8d2e4cc290acadd242e2b928fecac5242e2b1a54fc72315462a9439e9217153d40ee495873b1b4a2a945648ae7157e08ec170835b12ff25fc8834f5d85c20d6c1814d73956a1c8c39d8ab30e7a485c556492b8b2e24aa4f7d19904b225c44f7903b020a1c8c22392151eba487c04b8d730e7a3694918823b07da48bc23a8591106e2f3c3f791fca46332d490b8ca09ae704146b9521f8e462d3c5a6873d1676485e2c88db89ebb48347ae8c389e9b0f847a65215820a1cec61d8d73996e36941f68d72a0772e8439d873d173e2e447aec6ed232d27be8cc89ee95572d4439e8b3c93df48540828971231209642238f5d2076487c39e89ef0b2215f41ce839f07460b7c36e86e705e6485c04b8aab19462f343819235060a1fc43f5888b0fee48741938c9f04be193a90bc73d185647c45d7920b0be61c0c3f5874f09da154460b49ef84b225c490a921f2076111c7ae81050e46024c90b809715563b446dc86d523ee27bc1cc84e3076a17b410a905501a1485e4b891890e46111c91885f3047636947688db90d9a1b445d982e106121fc4445921d0cca485c61a52318e4636e4618521fa076111c12c8971242a3d7408292310b2215f41cf82df0dba) (q (ReplayFast.packedGroup 6 0xd7451640cb819635cc39d873f191d032e7a8920901953cd608191c281973fbc3778fb1106a47ec277844b1e6a1cf45068a110d163b449088be105c23e541f3840707f6032c8b8839f031e41ca7cac68b18323e543838cbe9e6b20d48fd844b1fde3ec427786ef13ca2784657868b1da248445e882e10e063cd47ca8651080e0fec1239194a4131cfc39d8fef1ea21bbc7d88835185a13bc3458ed1089648445e982e10dfa0d6c7ca83e724113e567ca8621031e17bc8da9152a423478c1d99210a46b1c4c91a52458d16194291bc68b0c5148d6214864ea467081c5b54f35994e3cd459c5209a13641cc4288855031e20e43fa920908ea0c14181809501fa08e40ee872d0c4548be456871aa44320e4428521f985647f46469153195548760ec81dd01aa02c270fce1f140e30f42258cc0a42b13bc8a9521183960f0a906d2091146188a70fc4ef1c3d482e12b8628a4131b9c3018a3ca3fb32342778c54a3e3143c62a51e98c6e34e28f3c4b108aa123212cc25922bb12dc2e640cba2ba032a152d171073108de0138237054a03427e0c5af1f81032e0659194a3b7023c0168a3ca3af1bdc37e86f917b547361d9814306952d4e37e86fb16a52dee5bd8b8b0b522e025bdc5af0b5a2dea065c0cb055546c651e81d903ba007c10480b0a3570e6c1ce809122e1468e25f85c6a32b45c401b81a1834228f28c5cb3525662cb28b8c2f905f600da8acc08f011a07728abc44b2009453e5408359179d3cd62fb8f34a2371bec37e8bbea21b1df437550ed87aa117a810c35b06be28ea7f7c5a111ef1bbc39188f69f770d7c87b4f2ba23644342368f2a9f4f0ecc179835512960db40a14f958c4246c431446918d22455a7a8c6ef0d22289a7a1c3b31b4a1c541b5914e9e474c0c2224ee787c618826afc7ed10b12cee1ea846295bf216c430499d8dee1bf45ef4989933a096612c855704b2164c27b8589031e26241d886f11e46357c77e8af90abe2b7c7f78b9095bf2cec56f873d15dd2cee59d920d0e7a2d3c5ef8ee715212cee6148b3b179e3b9c5404f23876220d277ec68f1da10ec612c855b07613b9e04b8b709da71abc35b43b1876226766af899c9ae7323439e8c9c9adf16dc2d68c769abf20ec12c4d1799e20e62680ca3d0dba192251ec39f07360b2c155497186b60d7c51e483b8de21a342cf8ed08b0b020422243b184b230d412c89890762155c7c543b192e209642c986f11da21a3c1d8855715550ec612c89711312164c8ca86f11da21a3c1d8868b0d1a13dc2c48d010b0a17cc8c4818f088e08ec2ab91fb012e20ec90e86650e7a1a5c3988ca71dfa2c7c12e82250c992d063f7887506122d0430c458589ee164c2c486f11da21a3434590210d1e063c8ca8447168630c404b883b243a32c42c28bd516e22a1c2ac91f696e30b8407f83592356070a41dc88f111a1eac41d8b709a03164c27b844716a230f465c823b012e17cc49583e70a3a155c2ae8caf1526047c0fc8021163e117c8be8ee698771cec55a497192e2096461ac557136925c612c897113122a862ab8f1092e3096439d855709ee164c2c486f11da21a3434590210d1e063c8ca8447154217cc61a85850e7e30b459f8bd3012e08ec170835b060625c43f84c358be61bc4768868d0d1e1cfc6168b3f1952025c11d8655125636841f388790a3a1ea407e81c2985f180c123862298331a2c7254bb1a42a37ba5b8c09708ea070c5a0c3e701fa14721dcc2f307720e6259cccaf243a329a58fc59309ee017c583c05b0a392bee3458f9495bb1a3c35c4901920221e2562c3ed152d27be1f690728acb20e4445910713de11d212cc2590aca1a344cec99d08c12a8665c8a9d8e7e3292513c72322b126d690c91a2929f0fb46b7483d84e2476a41ad1d70e763d423eac0d5015915964ee85648caf040451b456584b20fa682a846084b30fa412c8c630e761cf4630856118a5096612c868f0d1a26d41f4856515ae1cec39e8ad50ac22b322b2c56504b21a3c34689b507d2462439691950762111c32b87d50be620d411d883d012e253c57c8a270e7a025c2b0897117721fc4170830901fe159c52e4a27812e2ef417089710fe20c2407f856714cd25c641c888b15f611ca4a7cfb10ac6152c0918a651886050c07f8ea31d6e148475e483d8d1a3054609873d0ac2304241ac68f2422158459347d58d16316c62c873d0ac2313a32bc56507d20964346868b0d1e1cb4223873b182a316c59480970be608ec32b87d51b4a063c5de82e106b648cc18186650fe21a5c41c8a9e8caf0a344a7465389c61aea2b2c3e916f21cec5bb873d0ac22dc2238c28d14910fa612c868d0d1e111c4da83e908e22bbc39d8aed0e7a158456f44718d1a1cb420984710aca194c61d920d0e76158461c45658d1632dc39d873d196a15846504471820a1a34345868f163e2d045a783ed0e761cf45a68b3b15f215945838a2706b22a72209cba10e761cf45cf856117210fa62238835107a104c1f485f304760fb4883887110f2221c41d847087031c2c1c0871c87d30964347868d136a1a2c1f48ae715ba1cec2b08ae487d3104c41a883d04b21a3c34689b523120ec43968447020a025c91783e912e21cec39e8aa115f22b14315870b0e3a0e040918eb71d7a3afc25384190cae2bce4418826958b15843458bcd193e) (ReplayFast.packedGroup 6 0x9645c18565057a32bc6558b3d172617cc11d8b1d0dd21b5437382f905e62f441bd8b31185647f488381a50b2e163443884472312221c59c86650d2e340258ec259057a2cf42b28b93047632ac2f98caf1706068458e91fd16622f448f1818f183e36946788c4e96630b8438186cb0fea0c24181810306ae242c5414b1d84b22cf411d8cab0be6279465781a51662478c1cf88a3147a30ac5e88cf1046e441c170870318ee2c7443842bd84b20af45554b91812a11d21b4c2e10e06224211bc1a5073e08d401a859706d213f42e2858d046e468422f42bd9706159412c82bd05be1b5417989b5106a1cf411d837b23f60fb4883887910f6214c3fa8fb50606040c91990f6857b2e0c2b28259034226d441a873d04760af46b98b9117c2478c0c78c7123f6305c70f4c719b4a33c41bd8c4f8d9a3d0c7d34b9184b20af46b9873d0aca26d45c18fcf24662a4a15ec2590e7a28348ed85651706032c0d2859707360e7c4518a3d076a007c01a8b31057a47ec930840d24b20fb410390930bae4112598c1a5073e28f411a8cf11146476c8d0837b046e1b4c76c927c8acb09645c186f3106a2aac2f98b9106f630ac1f689b124d2112c598818f0aca487a4d8c2ed0de6069488e839f114626c466b4b9185da096441a86f317061cf45c88c9d06f630962388c3c983f0dec615921f182f47748834c118d1a12524a5c2ed1a9e06844a54bbf87da2aa48834b9185da06944519184971b13fc6db4b8384b23ec24a5cda507660d94678894b0e2a47325bdd273098d1596430886310ea1592598c2ed23fa32ac1cf88a3051a0c5433580fd1112213c8f84b2b86fa0efa57cc6bf0c2d22ae170835b0e9e240c30888ab0606184c38d478b85c20d6c3c5475b93ba2eca3aac9dd18410e0627386ba86f71a3451343778e1246fa12cc5510eb62be4065872304b2157c7008c85252617241bb8ca1179a31c46528a7d19124a144c481310b6e455c61243778e461cf463e8bd7196e2a2464981310b524a144c49005089630ca12cc75b15f2032c391837719422f346388ca5189e2cac2769285184a0dec5c682591912112c2db857110c2213c94c8fa90bee29f41c08c9e86f713b43ad8af901962f341bd921114fa063c0d28131191216dc3aa43778eb62be406587230e7a31f45eb8c5b250a30cc1bb91e504b2324c7e7856715110dde65b82ed06ee484418981a501fa4534649475b8ab61d6a595c7030e1231e23adc5510eb5220e90687ea8eb7220c57c92970eb6314c63a8b9116f62f3c1708a81229e388a3adcaf91106482494b8d17195a2cc45958baf160a2d545df8bb908960fb411d85b709e61d6c6f74b2b95f2220c90492971a2e2cc465685c913122dec38185f325262e0c1708c1109de1d3c44888711096218460f8b2b238a305a60fc4ef0b6e3ea42b8844b14a130466088c4124c629725c1cb690896499a598c5f31662319c6238bc51706307c38484ed251132b663c8cad191e2e5462b84f30be631e459f8bd3185a1c2411d82e12402441a947c70905c2227293dc92103b1220e2ad8882990b380468b84f724f5220e2a88af90e464a5c942825911062dee10391ac91071cf495e8c8516f64a3c5da8bc3177a290c2258882990b32145d0528f8e7a4af42f98b7b05c24afc7e78a59251e29ca95fc73d188a3054947c44b251d4af65c58c6f17964aee6268a7b25730b841ac8e22a2c7458c88352b784760fb488392b110f14ad646e8dee86c316dc1b052b190a6426a952d2a519594aa68b18deea51f1c24279928e8eb71d6c43849019202441a904c72325093806176811d06ee0c4a6afc3051abe149268bc6ed0e4606942cb82590e1a0da427e85550b8a2fdc70082fb241123f647e850e983f2e0c8e28c1e92970bcc68b894a86c34a641b052a5991e30b42388c56834300c40d0527f812649fa950c2e106b2040c182528b89d62d0212cc1a524fa1ba451e84f70dda165c768872304b24a144d192612516173294cc2e10e122242904c45f00421524904529785da0ddc9088313038e0f1a949cdab028a00c4948c2fb14794a3e8da914a96f72e045b784f308962b7c5bd52858b464a12945c207018a3992944c2e124014a1e1f3861894d316b42d78a68a50b1a346dc52838be6199a700c7231c0228f215ec597034a0af42c5527d8b2e06946a1915da2ba163293dc1a51016350c22a85cca4f308ec4d252758fda1e42268c4d1272949c655786649d87143c8b18ec29f9f0b841ac8fcea4df08ec90b447188960fb484d907310a2063c4458471073d47768db887083970f7468840cb8396032c17691dca4d3323c39d8d72a4c7112c9315267972a2d545be8a2d24c704c42db9004a4c3007c0189208a4230bb41bb9210a35f0b8427791aea4bb07640ed925b80aa04920e5c6ef03953fbe0818f3083971a2c7688fef039646b25bdcb81146e2d745bd919ea29b112c8a6494989da252292ccd7d0f8a076a92bc0c50b9926c62cb81a50e460ef47688e65018a26c45fb89a2a4ab03d40a24adf95be452a6a7c3751a9d494e25b8460a49f13fc3755249895a1182908c8a3062148368db8572a413049490e519589e616a48cf48838206453232dc8830cb5189620386249c47040c711503b83164d7a7f7c68b20764832065c0cb0b2e23da7cac4b708bd032e06589b49ea3))) (q (ReplayFast.packedGroup 6 0x9e4558909004e0dec1b0920f133a1cec5d08b4f17be326c11d82e106b613bc30840278196009c17d857286ef16dc1bb437b81960d8439d847105be1b5417d82ed05e60dec2b98921091a2c2c5e58b5d256e2ed2246c97109de227444f447186c21cec45580cb0b3a2424013892113ae2c2c5e58b5d08e208ec5da84f50d1a137c1f38cfb134612324ebc0cb12e211c4277889d16de26c63469098934712dc2a585ce92e32e2c44e84ed1297152c63749218be62de45de8b29189a08ec37e878b09e6152c622490981962406106850a913f13bc2f98b5d113e2dba455c0cb041a0ecc1b583c0804f06940138900913f1bf4484461186061fcc30892b0913b17cc455485985c249e241dc7130c95171660b831086ef13cc8ce436181960ddc16f86d505f60bb4179885906f608341b085730b8a20ec5a68c39193208ec1f6909b10aa1fd45ac83029077083441d854b09de17cc44e84f5120608ec22a8b50913b16741f68c3d0ac625c241dcb35184208ec1f68b590ae917165b68b9f16b62e245d183ed0be613bc381890286c3032c6308c1316ee2eec63285f30ae6312c225854b188606841b04573841a16740d2889f24b9149600d812522b1142e1b983c686ef0ddc2a580ca89eb4aa484d4377819616742e28859041a0ddc44e8525190630e46608c9909da0fb42db850b109646dc2b9818f23c624045ee8d4f09ea2a3a292c0cb041a16742f98921129624040c7852508e20fb459a8c6d10762e22292cc2118362db40d085b70e0215cc29288611766213c1d98fa907820db452b494b819608342ce8d4f129625c423883ed18da13b4285885110ee328488349719842306c52b8bb30b6e13d2490cc2519392406065820d0b3a28f4930889fa0760f1a44ec0cb0b8a08342ce81a511390dde2e28859188631946308c130be6227c0c781a5189606842db844b22a62184431888b14920a346d28bbb06ee4a645328d4f16ed227e065820d0b3a22764518a3d23620f1c0c2918524c12166065820d235920ee276823b12011716065859d041a009c26f85ed0b9e12fc06585c389be1a3435c4525a5320b84430889d0ae6214c0c7927a89eb13b4384813106ee14940c7885903b2213449044558e021c0c5e042f9905a210212cc4f306ed029606285ce804f06941cd83b523b6032c0d28a3d014a009c06884550b86268a0d0c4ef09e6310a08acaaf22a5032e08a80cb03420964651873b19490af64b88b5706ba28ba0d0c73f022a096406591f6822b096441a82f9057a17cc08a81a105e61ba412c84f50e762cfc11d854724fa345a2bad2b506050be615e85a10be604540d082f305da0b7c3748259167a27944f08b9317a208ec5a0883710c222246578703107632b461585c5191a13cc2258c770cca2ce434b873105f215d428e818f07ce2e440ee45c5822a09640d082ed17261ba415e85a1167a0b7c2f9823b168222244f089e5034a350c93e858d0b8a111c4d8866516721a5c17c42bd89ea0af408a81a105e61b5416f82590e763ec459f8bd306f608ec1ad897f185913d60d082ed04b226d208ac11509e9224611d91bb1bdd045639f811485f30bec17c86e7023600dc2158d010726321208ac1150a8e0af208ac2bd0b4217cc0d082f305be1ba412c927d13ae2c245968b350e1216a4279889f11222164430919f2316045451449d784b2068416f82ed05e617cc15e86e924fa275c2d0823b1682218439e8d73190e452c41d844b23f5275e2d08b5b16fe1c245c485a909e6227c448885910c2467c9598a35022b063c08a91ea9363168428e81dd08fa275a0d0c1a109eb096441a41a18342151c27a873b0be62c740d08c1f1aa626c459f4d5384b236948f1828d031e31e4934883b09e630b42258d5322a526c64d8823b09ea17cc58e81a1183e096468bd11b0e7631e49348bd309e61e2a27ac5f30342307c2d089b1163a096459e8c8d0476345c27a8caf107630ac2258e0116820b847a18bd09c032184444866b0cca0a343989183073d345e4d88b1d04b22cf411d81a1183e32342f98c7709e6345c5e887091959345e58e82590342307c6468c7709e636948f1828d031e32bc6b7883b0ae630ac431844b22ed32b617086cb0fea0c0c1ac92331505327e38886eb089b181c87d42378d1a0ffc22641a184b220d42f982bd13622c740d08259046e1cec7d89269254a2cfc1bd84ef04761b3464f8f4317a622ae37e88aa993f0af463c86fb0f162f4c6d28cf11f4d08de2f982bd13622c7412c81a5046e478c93e911b09d61cec7d888ab17a5313e304826b0c9d26c664f873b1361307e11b8c4e936326c458e8c1f172926c658e8b950de60dec4d892a4994308e48c24c9f963a096415e8c1f17252c7639f8b1c990b071c1e14b1d857a151c58e4c7590ea1fbc185830301fa1b1c943851c963b2c74638c3b3265d2c7639e8c7104b22c740d08c751746063c64392b310c2330427985f325322f8263ac56b11460e7c2e48c87174633045a88be119e216a427985f304760b84384814920e21b2c7ef87f506420c0a638c25918e235cc11bd1db034a228c51e839f19e208da638c73d04b20af464e8c4f89ee49f258ecb1d183f04741b98312982f0914129803697071c4c13886070846193a598c8a3038e0c4a58ec73f0579159616982cf0c990af612c80cb23ee) (q (ReplayFast.packedGroup 6 0x403c13b896f1cea0dfc0638091011e1c7474386dd21e20c74745529989e6112c94c88890cc91216048809309094d9e12682c2a6af4d5c5bb50f78e7643da9b2c6d526c341ec47a535f897a042a9adc7290d794d6607181f102694d5e1f68b6ca6a7160c2e3534d81c604da9a5c21b04cd4d2639d8c5aa68f1b1c181498180ee2604932516589364594932448389061ff29a2c1ef20754cf62358f7496d7084c5b54c5595c2041462a533995061cf45495337946a08ec543533595aa040c55953319a3e00c413b532d8e524c92995c6d520f638c2993c26d05114c9627386bc963b29a458e8a84a6470b8c148838ea63b0dcc1df44f18de213c21f0c3e10afe4f1298dc05501694c6606c8216a33b467401b47b9897e12dc3dc4f4389fa3d0a98ac557081907fe2e981fea627018c6bd531185324d72983c6f10e42164c39753058e5a0b128bbc04f22ed464e02b8d7c8a47464c2768522a5ff0e9c1728388a5f713cc7b850858c0a421226fc5a10a390f4626f83d0a5f31a9c3dc52f781220b348dd52f58c6a217a979c711189e10ac01b52ef89522492866c2cd05613dbe1b5827105053d9e7b390c50c5e43327b3c6350c6244ea7b0cf611d6d3d6e7ad8eaa9ec33dbc0db8f609eb73d6c0db8f66847f27cc498823b12ad011602282bb047e354269dc03b1a75026601d8098a5db039c09a52eb9c0e0aa2973c4b70b06375274bce990ada3a5a101cd5504054b962b590ed896e375216ac2b705a93d1e25690ec9c8b3d1c0a98e44a5c70d0c19b83c49b6b087415a8db4a5bf05340aa8eb0903f022440f52db903a1dca969c0f102854b460288124a0cb12d41ed8d1090bf217c8328418a59b1a2c35b525d8d0a4972965c4ab0d494b2634782c29fcb040c7f252c792120efa962c10510014b0e16890caa57f0b841ad8e22901f017c407825ca57b126426452b780be097295ac6830d6d4ace6368037021a0c4a958c64d255310e4144460784aa4912215c6070856193a952c6e50b1216341f18f94a52f12dc22e52938e2618143255055a0aa1aa433c528984aa4802943d2450d7a1adc3118629096617fc35882d124ff10fc142527d86ca472a8ffc5f310ee222c8ff8616a4f7017c81f5145894612742559144854f18dc3189114853b0a9c14e80caa4f3018c9c642d985b2132442487e8a2af00f407281b5033a455c03b404d88d20132260c0db00d61302933c09105920342932c4a1079e105a931c0f1211536a60f88da8a4c3035c256847b015e008422e525d8bfe19ea87ec59321f9496612e8284a49f1d8c03b521fa67e0fc2908d1a9037d483e33b845ea41b100c80b520985c61d3a900c2eb2309279e7f589e68e8b1d1403c51ffa50608e414682c2a3fb1a3c35b51f1815e0b1a674c68919d147ae3458e4b8806392a8f2ced107753e6624d8f98961f0c8458751d3829a474a2fcc5a70bf142163419084846f167c11b49fb8b2227ea0d1c59703450926349824882cf03a40b3503d80ca4992248c0652079123e248872d091d477600280150942476e3b58416a3a7078c81d4de582a63e648bc88a10026000c6f251cda29e032a8e4c24d062147163108c2f1c2146fe0828780a377037497f485d89de0404286885d23a146c604780930b1946765d08cf4a3171abc35d51838db61b7407d517781a602c21fec60107fa18823bbc5970eed455e915875e891b1bdc24651538c861baa3cfc20d0f3d440e277850e8eef1ddc06846038e26193a27dc4f709f64762124c6030492188a6b7cf1d0c961a9c35782b0991b01740924b919ade2e4464643e589fe0f92490c715249d096e88189208497096c1254bf386761baa4fdc5c113f520c66618bf31061453e391889ea29b1fd4459871aa10b1a9c33d50838e22420a83dc08f01220e7a77dcefb210a0adc83d51398d16188a81fc093207d3b163908ba11d8925c625885cc8347068c4b84ec589fa3b1288dcbf70b1543ee1488388a1e7017c31050998d1623b25f9d1ff252a0adc5f94181808e0602157c227055d41c61768312a08b03c468f503f87aa00da81dc0e302693f7e16983ba8bf3128c2fc4fcf85860f0c7dac2cb05613e9e38f91f5207d3d0e1f0845c9db3050c1a84e1f8dca1632246d1030919380616986b09a0334045a84deb85d63b124ebc5970a0a068c4eb8d4f9f2a16324ebc59713ae162422f81a322e9092e1258c6d1a9d354e3898ba10dd5353e08783129a9300f403b4d4386a2345e07a86ea9a0333041488c0e99eb1c548414cad8cfe1aac1544c858c461b9c3008603062a3206087803698db0bbc178803697430bd45d04c479ac6472467a4c4580b23522620c3310dd53096299852b0dd5307e59f8b370b522cba5d0c2f7006d2e7e35886ba972316bc6364b31a1e62cc25a7cc2d0896323a59ec71523a52ce609e834a966331042db8c4694d329a453a85b714d52c7653d85a914e52abe0349138945f03b407786ea93c31a2438f872e88ab1bdc22a4205840a03424ebc5970b0d268e17182e1174d104610f8410933b028c0ed49718a0a1622490c6f9190124261da80d091571a2438f889f8b3a1cba44ec0a305891d5e59883108c2300ac29245738e7613d65ae835d146d009e0658557004d0dde38484f3089616dc3ab8376891b1bfc63f447189ae13a46f5437b8be619921b0c4b924fd) (ReplayFast.packedGroup 6 0x24064802f0a963442004c12d0a4a403c7949289001201cc6664525860e04b2193c6dd0dce1922183cbf711e90b061388288825b0024039812d1f060b040048f83025a0dac03980c9018e006c016828b04ba121438742c1803600b438982711f964962096c12d0ffe0df41e382131e5104b600487ff12ae25dc170806301260234041802b003623a468f8359060e243c08f80ff10021fac3fb8e6705820ef40968f4f1f3e3ac47d080e70e890b061d18093011a023c46182c11e920c9c67e81e91a690c1e0d980090ffe255c4bb88e906b200ac68f8073018e0234048802d1cce1dec1de828904ee18ac18390db21ea3c9c15b8d3a860f0024039828b04721ffc4ab88e906b2024c04683071fe23a84763430792ae23a41ac82e10056053c0988307138e1fcc2a38853137214948e1859713a104b60318093011a020c0478fcd20623b6c817812d0e8b04c41e7803b23ba1d12461c0731186053c0ac8fc4918739147ab47ff818e0244047900f148a399c36e90f0864f1c1c19383290c6a415a0b0c98505222732004c009090a05843c9c0c9018e1c3e35892cc82c3058400485fd232d058600484850192399c0b08e01259917a68168f268583404c7b041619cce002437787ff02c223d4160879312622844387868b04f23b441e386bd0bd239f23ffc0c70122023c40590f08e1f0234048870f0ffe38dc15a8e3c8fff0adc15c8e688f271a2c385c5fd0e16193c32882790e390b0613d924482c3023404888c28013031c016800902c21ffc04082c104ee399c47a808d003602440168bf70f263c8412e479397ee255c474802b00360a0c1de877b121e047c07f8792858302043ff8e6711d225dc063808d0122023c87883bb10162fdc13e827b12ae0b041ac8931047e41d484082b71ded220622186ba90171b7489747ff8192031c1bf871d0e1624ec2218b9e8f2702340478ee91eb63d8431a92ab0cba22143e3444f803600ac08f8d1f011a023c4af899911f2234c49f81311f8d0e862e683638b2216320b0d00f001205840bdc683033105865028a110192031c00d8091005a023c8f18f83132624c41488161047e09747b789fd0d621a6483f4161811e478c4c98f8312620a44004836b13e60c6417f82eb0a16480493e81f504f603f40bd89dd11d226a41d089fd0cba1c4c326888106a21a5c3ff812b25060d8c0b0879311110e862278e5f0741113e049809121d218d485343a188ce27cc017801b012226e420683ed21ca18d485140098012403c7458a10863b403c4f9400980120c741d0844f0c6a29144fe444f818e0324048808f089e1ac41fb86e721e2399a227c0c7005a09dc0498e770942023471c808f1cb60244737806913ca39ec31789f90cfa1a0434486870dce24a44d090f1089e025c2128e72889f023c72d802b01ca039c7238e5102da347a1d0c6d90dba031c01682770122023c87883a1089e0fdc405897287ef024c04883f6901727e4505898f0c6a0e9c739444f9c62031c01682770192024433086b1089e202c4f2863512de28041d3898a93cb39bc3318e7a901739fc3318e8e889f031c016827701263a3472b8e771ece0c944b74009818e02440478009089e1b7438990f0889f27945d2844f0256002418e80c70122023c40586e50dce150c878900f0c0a024c50889d1140a271c2908e9f089626a42b78e7c901727945d2844f0256002418e80c7003600b4327880b0dd20cf42a183bb1f062fdc880823f04ba271c2908e6c901702443278009018e023c40549e5801227948808f2893cb031c0498091011e16442c686db0dca1ba4327880b84e243c2227c62b063a032422789e5174a202c66685cc9017250c2b580931cae0f3c250808d1c6a00bc00d808f0a3e13f420f880b1042103441690471ca92e960648ba493cb002429789e49ae306dc0fe49e58192024c015808f029217342e783430b22387c301444f8012024c048808f089e39747408e531d0615b472c444f9ae2002472c831d012600ac047844f1cc23a7c25381ed1c9a347c0a48555142216b42a789e49c9b18ac049808306320d0c69b8e76889f002472c831d0056113c2258e4d02921c4c19a83430c06181438e8a049c9b393472cc0c7012600ac048808f1cb243c468f81490aaa1ba42c789d09cb3024c0478713066a0d0c30186e50b1e1c744e84e4d879e1284315802b011e147c726841e889f0c741e784a1001218ac015808f089e1064726c82723f2393468f85530291393618c83432212396c2b68e78889f0f3c2508e91089d35c618e8e590126395c1e7808f1c9a129c2b6808d1c6a18ac74b8453089e119c2368d711cea395274bc4a71d2320bc94d84189ae3024c72b808d1c6a00bc00d846708da39542ad840c801300246b84e8b999a39f639e89e49ae3399c3898d709ccf23d471dc091011e0e726b8c2710c9e1b9c1a640098122023c1b5839d00112fde048808f1ae11c3e71d8e67057639f218ec31d22022fda18ec31d17ee0dfc3874bf7999a2fda73ac02f003626a42068e5f8896250c4e84ccd805e006c271856f262a11125fbca1113e633340648093005e006c04789e51cbe2fdc2e58595128626a420689b907da3a4272fc08f1cbe024c74c8e970b5e27444e384fd0b1d1c3e38e80c9018e00b449d870f0d6209dc74d86311ce90c764fe80c7005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac06c84411d6a10ec2218eb71d760f2c24d8ebf0012333425f80d1059a0b4475684cb1d5533f60bb934099d7086c24d84bf09723af475c808b19d63a9c0f38ce71a7133ae045849b00d233ac413929b23f24a7c13081f103da0c6475182951d4933ae1e7841919cf18d475f4af580d200fc03c875d244e48b457a8eab04364bbc1308ec1063212fc25c8ebd1d7237dc93281f103da147c7518dab1d492bd6757803f00f21d74913849715ea18ac4f28ec1097e12e475e8eb90116499428f85211d4605cc99892d306863a9475981eb24f12bd69468eb909721fa476044c1894e130475e404d8796126c0048ccd0c262bd431a8eab05a2339c25c8eb9125234640264ce781b201ac0684af595ea1062666cec10ec23aba5d2c4411d692c1616684b90cee117c23080350afa0ac477e82aa95eb2bcc32c4ab180ce1dfc69c8751002a114a54dc08920952a5600a87ba944b11dc7a344c18942126c75c8ebb01261302120c583230d081631892ab0f8e204c12086610cc63ae41029186944314c496942418012090424f84ab1d763af45108005043e3ab416584c1075e38ca510c631266606b2156c63107220224043800d1d5a3a946d781ad072a0b2c15987c7055a204c50cc6610d3d0e460338d391a9a47b410c821f10d20acc756869f1b4e33ac33083911479284e31885b392d64f4a102c0bb02e2130c1028de31d4e07840f385b2840b12d403886311b963ab495587c7245a204c3ae869f0cc2462423b8eb526fe10e471941718c6202ec75d87611d6e01c425a83db040a284c75981711b963ab495587c71092204c264869f08ce198422f4a1383e607ac2d9cebd0b063a92102c3db096a457c9e284670cc213241208869108d05c675d87611d6e0f6c25a80710c6202ec004825f19f233dc1028ea503c207a40f68ea71d463af429e857f0af241940b88143028e007418c8d5304ca18143e392a510924f420b8c0d902e20a22102c6310176097c2c18ebd03e2079c7518ea701e208146fa8ead25561f1c4248813099a16cc351420581b2030c004820521b20a2229ccebb0c5625ac004807319f233dc9e9849b093e127475b8ec11d7a01c45008ea701be16d475990630a723a8a4b5c001001a25aa29cc4230852002431d862b00e214e418c8265245a1d749b18079029600e40a180f51aa5280621484bb1bfd27e69b18e328a73052429c80f30b711fa675f876185ba18bc24d87e30fbe1fa494d882b109236b420e87610d46132426683c9079e16bc33084671d723e5475e49e59d5e3afc4efd225104e1d949dd8dac93b30b4c4658e00939b126c2548ebb1d8216d42708ace938f14bc75e49a182f241121d2cd4b0749267e05181de93371a3473249998622472c02d8120931f2a245738c5b180a2174649498b8d1e4d9a4c3cf791f220ad47cd4985a1960a2a4bbcaab0e7625ce39f8b3e92df195c533495f8a821baa4adc95b12be2a6c0818a9492bf03fc0808af492b728945098105144124fe279852285d30ba4494413982a604e249dc3cb1b5924e602a8126925311a495e4927a4e6132248bcdbf0922241e009841691f3286456881031561195e87386571569234e5aa8b0504762f32465c6e70cea43c22b8c4ef1a3a15c2207c5cb081e0342463c0f70351230e34186ab0d6d1e2e21886208ef70df44b347598dfa1e2a2b7c759061114962d09158889f006c0168f8304b9032606480c70d610026004873b0e7e113c2b189ea8a1b13bc080850c889f1494285844f00121cec4ad44c58522024c0468091011e025c78a8ed70896064c4c7444f889e155c3bd444f85fe1494004808d0056006c047812503ae38ac46180090e8a149417f801b00560494046808f03ae235c4658ee9001200bc2e8856f262a138c2a588c71bce12644cf844f098a195442189a125e209c49558f5a918f02340478f731eca06dc75d48c380120bfc292808d011e006c015812503ae230c17f801b00560494774873f118d232e049808d011e33f47b148c79b063e0c34584851a4610f44ef8927202e0a44373907b130d230e345873f1a46241a3ffcf8320f6032c37383f68a4b14943bdc0090e8b1cfc48b45258e1e1494004802b00360244016808f1f06083412e811f0e8a0e0c71d91e3077a1ffc3bd855711ad1ffe3ff88c706b6232a3ffc35f06ba24e23bdcf771f2e36d47c647458e1e006c01685251f06097447a8d230d0603240638f6f09c62e7a387c68b1a45149618392010e8a08e493e80fd017e1c3c10b811d0a4a1a0c346877b0ffe1cf44de8a0b177e26aa3ffc9b313be2efc4cd477b93b21cf44fb4525860e49f4900897d0a4a389406480c70126023404f883123be09ec987930c8e8b4a24183470f860e49f4015801b041a339a292c0bf0056006c0e882170b3204821ecc08d01220f62291c44b24e215c2096c4331831002609680091e51103e39080c90126023c88d40098012032401791010aa23442096c5610ade26a47c18931012204b48428a050012024c046801b005a28443cc890f012e103c4e8844b1e2a344c148899317ee148c2cc8ed10d1608fc12e8efa8a47255c4878093011a00ac00d89b9024e041475c440f8ade26a43cc890f012e103c049808d0122023c4a1859113f646c42c589b9138e1ba42d384e30e0241ec4c982911e2e3c542348522825b) (ReplayFast.packedGroup 6 0x3c475281eb07460b6c75580f501e6038401980310d0215042088eb90e6e0d0c8b98ead0ad638f2208c0330422150429e8eb701e23a9404381eb05b63aac03380f301ea00ac01280d10d021dfc3a883cf0d62019c67c8cf70cc2114c2b587cf0dd619d420847cf8a7e173a2a0c21101e23a9404381eb05b63aac033803301e603d4015802501a21a043bf875109a249041d180e1006233e467b8ebd0f9e3ae42b68d3f070a3ab41a186750cc21bac22983cf1d6e150414a47cf9d4a1cdc3dcd3c508be16542c4473780ce198433b841188223ab2340ccf919ee1a0475e84a709463adc75c86a5852a37ec4af468199f233dc29e8eb709363aec34084a11d711a0627084e9159e1bac29f85cc8a7b14f414a44d18fca38da131c66106863ab2108cec101e23a940f582db1d56019c043821109a24a7c94d82630a3e14c475b8637075726fc20f426381e23a9404381eb05b63aac03384d11a9a21a41318ebd075618fe3188ebe87571cdc96586610755098e16d8eab01e23a9404381eb09a200cc1318eb70c6e18fc8718eb08c7f18fc0bc81468c7f0b6c755863701e23a9404381eb20b1134607980f1095612a42528ebd1d6e3ae48c7906484233b0416d8eab00ce03c4012802b0c56134436c87110e26051c1d58211092e12ac24f8ebd1d76134c2e642118cc218ac7608ea503d60e8c0438033003a00940188d4d1af621a43d986a50e6e3af410884b70f721a0434491ab055108460a581eb004a00ac06885cd0ba208441008ea6875703c475281eb07460b6c755806701e600c41d544d18c563b040788ea503d60e8c16d8eab00ce03d4079803119f233dc375860507570d0c756821f070a0eac14d86631d722a6c01980250056125c24f845f09a23aea1d5c08701c21f3c95792412652067c25484a50ad63adc8c38eb886870e6c15842db8c7e3adc03480f11d4a395c1a18eb303d603cc07a8cf919ee0d243758319010e0b6c76089d31d76126c6a68b3303d600c469683ab1d5a0e0c33a90cc93a703c47528e5706320d0c759863f1d6e0b6c7608025005646ec97142db80d207ac0438025005600c42548d4d1666497c02689d301a2378c7538eaf05b63e3c1598d2d07060aa475649d39d7607ac25893511d7918fe0788ea51cae0d0c75981eb01e603d467c8cf706921bac09f8319010e00cc31f829520ca34447608eb9092e12ec75e858f0ada1cdc4e9934e9caf03d4079803119f233dc13b8e571d6e191e31f86470dd5395e67b8cf901ea03cc01882770c7a3b040788ea51cae27947194df788a60e0c6fb4e579d8212a4034808700223a9c75781e1248d39564f28ec09ca741dc09a8ebd0a3e17342f085df01bd39466d4813302763af428f85cd0bc23a9c0a98e4da5be09f47194e459d76378c06d8ea71c66054c9b14cf5806600c437086450ce60bdc67a4bed807e2fb40994cf599ea0a5271acd3f1d7118f631e91529c5738ac28285ce9bf712e43398dfa99d7079c71a4ce18ec64d8a5f9c2f701ea2fca248c491082d33363b38ba5909222e245ec43b1c65204e21b8eb68fa7127493c47bd8952127c7188eb68d4738cc3518ea9007e4c4415982b51d5a08b46708cd505563adc31586770fa63ae2351c1f504f20f12102c071001203446e582cf1d5a3aac7578089043e1a8c1028d3885af191414ac4bd1a21087624c83cd08a101363f48eae8023004413d8ea9043a3adc75f804d1c8d087675780d91d7e00240088813199a087425786ba843b004413d8ea9174a3acc75f800901b201ac068926704da3ab414a82b5043a3a9416b87bd11793336168935e90273a8c0088ba51d6609f47588eaf063e33aa265c27d1d610046008843b1d6d00462658ebd08823ad46668eab1d7e002406c806b0c6a0f2c2538419104e4a6c8fc884325563ab416680111d46042c8dd84b91d76099e4948eb880233aac75f863508823ad41e584cb1d7a129c20c882723f24aac756882522f2333400883211d6209fc4098ea88023099c0088da8999b3afc221843b1d76333475b4ba5859e0364035827b1d523afc0048e4501a23adc72684b31d7601360268ba49c9b3334723c4431d752bce579865c9c8b01ac06c8009059e03442578d8d897a1aea675c1ef087648fc7194813859a024406c806b25ee3aec67580d08d47002431a86311d6e3634760469f85923ab404482d11d820194067849f0efe4ca4409922b0d3e1a8c33187371d723af42e7856b0b063a946e28e3d870a067a71dc52d1d792bd657a82009b033a8c1a18eb29a2f03cc68b4af58296054c68f8ea2866707c40f681e71d463a94753829515ea38ca09bc2cf19f233dc01880f7026e1bac67a871104ed04de07080310256023c28f82cf00de1b6431e827706320ccc7588d81026e1e3471cd25f1c6f0b747574d819d4605540ab8ea71c66132c06c8d810a8538d624e91609c6310dc75d4e2b8cee387e1d085ce9bef19841584dbb83ca21ba6d7c089253d352e6938eac9403126c24c849d1d6e3ae475e8a0120c934ee0bb8e33027a052c18c8d3b1d76126c24c849f1d6e3ae4760843320ca3ad4315864526aa352c7554d3b892e04f421b8d3b1d6d352e90282649a3b12cc68e4d3b894e3af468ec5df0b9934660b9934087af0f5c6dd4d1380de33e467b935d00ee3aa401c8225008200dc1eb8eb48997)) (q (ReplayFast.packedGroup 6 0x5c475180e10eba494491681350a3e10dc75d849914023ae41088eab01be0c8c315813302e23a8c012832525563acc6e58eac864738c401983231a2238ec0b88ea303e2127445e80330646344428f81711d46038426881351b7e45e4000924e89a304cc18c81711d46055c0a984331d623a9c75a8041079a1046755832507c30ef475943cd99aa3ab40449278864704cc18c81711d4600c40678497097612f413b8ebd1d823aac0f8843b064638ca099c1711d4601940998497097612d42578ebd1d723aec0f8808b0efe212421989291d6904ce09991790ec610ec719843307234dfc75a421182e200c467c8cf7093e12747608ebd0dc233d417b824107c203ea09dc079000a0982099c1711d4600cc67c8cf704223acc09980bb03e2078c0f48ebd1d4e3a9407b80f902763aac2968d11072216e46f18197832e3b021c8c0331a2218ac13287c70417212426685d10b9904ee167820a826705c475180e1006604cc09d421182e23a8c070803303de3b74099c1330a3e3444315843b1c66054c21b8ea71d7628041088eab0c8a1aea108c96b1a6d082e015802501a205c4751803319f233dc0f881e303d23af47538ea5041603dc323852d1a2108163ce92f1043e0c94130417181c200cc67c8cf701e203cc07a8ea5010e05c410282111d820b4c16682d11d663ab4755838500ce0f341c88eb70a7a3af43528eb91a7e128c911439182e2084476082d11d560e441668ead043e339c0d6439182e2084476082d11d56019c0788ea505a63acc1668ead070a087c10280cf010e038401987bf25e24abc915929f0536067c250866107210f360b882111d820b4475582cd1d5a087c1698eb3019e03c475280f501e633e467b862b0b723adc2a08ac1035908461088eae872315ac9e28eb884230e4475b82111d5605c4067803304de14c46884391872238cc03180f11d4a081404384a9248d0e460788ea502e2084475582cf1d660b2475683851b6a09ec75443438fd2391a191ca131d7d0b6e0a5936284231ef4033820501e23a940439246840b05c406780c301e23a94012802b017607b40f081eb1d7a3a9c75985b500220b3c7608e331d56065c9778eb6832f081475f4171804a00ac16d8eab064603440cb8ec106863ae42088ea701ba3abc10881711d7d08460158025064603442088ea71bc6065c7608eaf093e084475982db1d5603c47528087079a0e42208c1971d8200ac012832301a2104424f84e71d750f361e68eb706863ae4315853120c910460788ea503c20b6c75581971d8218fc16d8eab00ce03c47528087064635344348d7b24820d0c75c81971d82084475980e1006634dc18c83bb0706067c2b58a1927890f360cb8ec105b63aac0788ea50c6e12a41e68ea703c2217a1e6c01125de38ca1a1c1971d8212941088eb305b63aac03380f11d4a021c07980e106863adc1e6813f231e0eec75e838303da488c69f43cd86863adc0cb8ec1094a111c19182111d660b6c75580f11d4a03d407080331a2218ac2088e1f1d790d0e0cb8ec105b63aac31b84d0832f00ac012832301a2084475982db1d56019c0788ea5010e03d4079803319f233dc27086610e6e3ae43e783430d021bac33a88cb1d5a0c6409f821f1a4e1efc97892af105a4a7c14d819707990d0e1918cf719f203c407980f504223acc27087371d723a94070834706860eec1c18eaf05ba1f849158d3f1d7a14fc71547cf99ee33e407880f301ea084475984e10e6e3ae431585b909a23ada39bc6730cee0d0c37544e18056009419180d104223acc16d8eab01ea03cc078803319f233dc700862b0b723adc2688eb90f724f1422f90190af2119c27091e51d760c6424d84c91aca0992268c2db1d5603c475284a110be078475380110e8638ca208c067010e07b469b8d7b063249041dd83831a7d0f36330860508a60a541e78eb6874319cc3dc4343868e43c2191c2db1d560c8c756849700ce03c4752808707423adc25d84b5097a3af475c8ec103da15b4331877f0ea20d0a1d0c2db1d560c8c756849704223acc03380f11d4a021c07083a11d8212fc25c8ebd1d7207b46bd8d4d248247e469f8d2707060c641dd43a1843e125c0788ea50f7618dc3e38a9b105207b41d08ebd079e12dc75c4323892e0b6c75580f11d4a0c8c0f681e11d7a3a9c25f84bb00223b0475b89251c650c8e24b82db1d56019c0788ea5010e35ec6a6929f0efe49048fc929b0ea2098c7608323096a3adc31b8a950743125c20c432381e23a94043849705b63aac0338d7b24821dfc3a882631d824a7c94d80e100623ae419182b1070634fc75e84bb1d6e18dc1e7841886473ae47608497010e019c3bf87511a9a21a433083430ada3af425d83231d6d0d0e24b8453079e0f3475b84331d69098e24b80e1006212f425f84b91d6e3af475c856d1a7e0f3c6fb421185b63aac03380f11d4a021c07980e100620e8c0f5821109a249041a18497097a12fc25c877f1d6e3af475c87510ada34fc1e7838504c6114a1a1c4d1248208440788ea503d60e8c16d8eab010e03d4079803119f233dc208862b0b723adc2a08ead06860e8433086771d7a3ae4253856d156115060f580e10066087c1c28a9b2556067c25087bf0ad63ae495793c50cc20a6a1d0c3430cea19dc375871107421f3a208c02b004a034426892410422) (q (ReplayFast.packedGroup 6 0x98c75e80fb1d4a033c097808b1d7204de2c185ce825f03e475581711d46019494f92f1025e3b041668d4a825f04cc75b863704c903e61318ebd01f20b2475682d11d8202240b88ea300ca0b3c75981ef0efe1d4409b929f24d6033c070812f1d4e0ab46df88a11c990ab628f85ce826f03ec75281331d6e15ac2c188b51d7104be0088e3301f20b44760813313ca3ada07cc2631d7a03ec75280f901ee05c475180e1004a00ac0188cf919ee04bc1568ec10c7a081425f827701a20c6496e81e303de3a9c7598137042a1732156c343055904be15681331d6e04bc0268ec0825f05c47518323025e04c41318ebd02663adc03280e1040a12fc6bd91791ca10c8e15680fb1d4a03e407b81711d4603840188cf919ee0c8c71980111d4e078c1a18ec10c7a081413b831920790d0e099804d1d6d0c8e0998eb702e23a8c28f82ad04c63af4070803106860c8c0f18ea70a3e04cc75b8e55079b12fc6ff43ab896e4d4a1a1c2631d7a03ec75280330116000475c8077096e160c22e87670b8e119c42483278ba2131a191c065207a1dfc41183191052001c13b862b11310ab61318ebd01f63a940b88ea300ca00940158ebb0f8a12c475380d103c6036c7198153055a147c2ef85c70b063ae4045886f0eba3912156c133155e3ada131c0fb1d4a0ab419183190062098c75582cf04ee263475680890c5605c475181f102663adc032933a855b3acc156832382663adc07081711d4636a43c7882903e2148420b800f25b90ab61318eab02e23a8c0f881331d6e148418c831f1d6209f413c8e331d5200fc03c8767079a49e4414862b2065081607d8ea5006600c4044808b1d5a081475c426382e23a8c0f881331d6e1484111d06d1d7d084631b9068840b12e433b82b1034e4f1207dc1331d6e05c47518065010e07a41088eab055a18ac07d8ebd0a42129c3bf8829075503ee1318eb300560094156821102e2063c8c181331d6e03ec2508eb9139a193a07dc2631d6600ac1028025064603440b88ea303d2021c0c7806501c200cc00e932924560c9c18c83bb070645c40cf80fb0ad6088a193c08704223aac0b88ea303d20ab43158d3684c7084475581711d460c94131432386463b040b88ea303d2021c0998eb700ca125c25c84bf0efe3ae475e8829064d0ab61918ec102e23a8c0f4808702663adc03283430efe20a415684b9097e3ae475e8327879e148420b42ad82e23a8c1088eab055a0c947598319040a063c019801d004a00ac19381711d4633dc67c818f23060c8c7608205055a0c641088eab064a3acc20f8ebd0056009406881e9010e01941a19329245603847b483bb0cee0e0c71a441f805600940688033003a00c47b489d9077645c48608e2b073d0d0e0b88ea304223aac15683251d660c6410283231d82063c0998eb700660074012802b092e12840688eb91ed219dc193c3bb22e243c2156c20504223aac0998eb702e23a8c012802b055a125c24d84c101a2378c719889b1d4d0ab61318eb306463b040b88ea303d2021c0998eb701c2009401592dd0a3e148475e85b51ed234743cd4263840a0c8c76082111d5605c475181e9010e04cc75b8065004a00ac018834326524e841568327245620b428f85211d5a0e0c75e82630562034433086771d720f3c22983858ad602921a1c1331d6e05c475180250056125c24d80d11d76036c6f18e3320c63a9a102c3231d82084475581711d4607a40998eb701c20b4c1668eb31d5a0c941c28205055a067c253849b0ad63af475d85df26110c8e0998eb709520844755863702e23a8c0f4808700ca35343bf91f910520c8c75783430f7638cc00a8005083e04c4926432382663adc25481711d4607a404382111d5618dc69b4211831e084421381711d4607a404381331d6e0c8c76084cb05920b3c7568eb3055a0c7c758827d1d7e38cc317929c89970c8c760808702e23a8c0f48065031e08442138d7b22f204cc75b80e1006209dc18c82f7009a4b746d480fb1d76147c75e8505274d0c8e04381711d4607a4032818f0422109c6bd917902663adc070803105a209dc18c8322884f04cc75b8171004a00ac01884970952129c7608ebd05a209dc06882f701f61414111c501014908460c78171026608442138ebb04460b3c0b88ea303d204cc75b80e1004a00ac25991bb01a23a9c72280db0eba38cc92881531ca5109e75781711d4607a404381331d6e019424d9246864f05c4751808703d201943da42ad82e23a8c04381e900ca35345998d2c84473acc0c781331d6e05c475180250056084416882ad092e126c0688ebb1bc6391406d8ea70eba3abc71992510446054c18c86a2855b05c4099818f042218ac75181e9010e3adc03280e11af645e415683239b523af425f8e50855b05c475181e9010e04cc75b831f1d6209f494e8e328423460c19386490dca03ea099c1711d46019467c8cf7064608440998eab055a3a9404381e91c723532156c0f701f2191a099c13302e23a8c1928321055a3acc75881e308230ef475342ad855a38cc10883230c5616ca156c13302e23a8c20881711d46004475381e304220c8c012802b084e01fc75f80d105a60b3c7608eaf055a3aaa208ceb3064a0c7c2658eaa842322f4099831902e23a8c018821102ae054c3de8eb11d4e3b04370841084234d8c03980bb092e) (ReplayFast.packedGroup 6 0x2fc0088e3300c603e40268d1f0e2a0d040978eb7027a1d7468985b11d7a129c15693b9000201e209ec12f1d6e004471980f9009a347c002851f00c6489c9a08ebd094e0ab489a412f8a620012026c005033e052c0088e330b5605e4002813d0a3e013475e80110006030c036862b130901b625392270839013607c874a800b000c05f80111c6603e40a4814302963abc0028eab06920d049bb8d12800b001475b8ce7002238cc0028eb701f205240a18d3b0e85001607c8003002204cc21b80de800703e40018eb70316001425d8ebd03ce07c47538ea3040a04ca002c0031d6e062c0028ea303de3acc03681e91d4a023c03881f11d7a16d40cb4005840a04bc75d80031d6e013475580111c6603e40a481430632052c108875d245a098413280050c5641946ab8eb905d23ad2108c01113f108160c580031d6e081475181f11c750816001819f8a623ada0c5c19f1d5a024403680031d6e01c40268eab002238cc031818b253e022c75c84b501a20b3476082050c5625aa102c04d1d5618fc4ed419f80da0044719806301124a7c0c5c0111c664ba49bf8eb5000610cc75b412f8006204a036c0031d6e01b475e849d1c6101b60018eb70a5a38c40088e330176000c75b804d1d56126475c819f20c9000e07c812f0176000c036851f028634ec0a4412f802238cc02682051d5501b6001806d031612840978eb8831701341118eaa825f04bc75d926d009a3aac0088e3325de3b0475f82cd0c6a3ab495587c7245a20a43ae93bb0835000e0978ebb009a3aac0088e331d462c3c75882110c5608bc76087431a6a129c75c8ebd01f6062c1f0832504ca1f0c91691790eba3b740018078831704bc75d85e30a3e17741d58579031607745c3422f802238cc02692ef1d550846751804d1d5600447198063045e3b0431b84a90422276c69c8d3710de00140989060845f3a8c0978ebb009a3aac0088e331d7e18d44ed87431a6a4e0475c8ebd01f608bc75692ab245a1d749bf843d1d6908be97b8677005227747ca412f809a3aac0088e3309360812037c06310de4a7c93c93b90eba4bc4002936302620982026c12f05a23b04757829b1d76127c1648ead01120b3c75980c700de004471980f904c63aa4112804d1d6e099c75e822f0c5610a413a81491d4607bc34f4267802238cc03180f903e61f4c4378039107e099a14dc12f1d5e0b4476082c91d5a0b3c7598333019e0c8c9218089002238cc0318d87102a20ac4378dbb0d4207cc0f58ea707523af475285e30b960a6c86e856b002a22dc75c432385a23b040088e3309523adc21883228667004471986610cc63ae451283239b0a3ad2131c03f00f21d9492f9280825f04bc1918eb6825f098c75d806f095e04bc068432384c63aec0378ebf1d5e0044719800901a212cc4ef8ec084c701bc75780111c66018c75f800901a2125c13183231d6e1d847608333097e12e413b8ebd1d720ab4045924684c700447198ebf01f2114c75b84bb096a10b475e8eb904e209ac0a4842f04c5114e31580111c663abc3b08ec109723ae49469225104d10be0f88ea2884f010417443cd863209f20bac17500f109f69a5803f1065099e01b83d307b6099c75a40119c8e0f34755827d00220f1a1e6cebf01f2109c75183cd085e3dfc75b442f893618d4266884325364bc43a444279d7e004475381e308763adc24d92f4883f14c40a143cd80223a9c07c85d319fa3af21a1c49b085d0cce76084bf1d7a01a424b8225045a3aa4756881f019e0ab4199432389863632156c1f103e63602131c0630116125c9be92791bce00e41e99174845f10cc2968eb520ca01041748eb8843f08bc1a08276833f130c29c8ebe82e317fc313413982f2050c68f852b0a663102099c173028503ee7538e3301f604cc097c0091d7d03ee07d8153017603e403780711d563adc44d906309420c647598eb926c61d8c09783bb0f663714752838315ea17440b841339d4e38cc75781331d56087c75982ad0bbe0c647538e3301f602ec24b8cf919ee17342e582630a3e1c542b584fd1b8a3a9409c87870f1a48ac599925f033e34b41c18ead24724baa156ce3301f6054c3514263892e098c2e6421f9d4e38cc0998eab092e177c2e6821f04c7437475c84a10a5a3ada10fc4970b9a147c07d815301f237147528171070622841dd9179067a0d143b18d12826703ec44d906306323acc1dd83830266371475284e502e302ec24b85cd2612147c2b590bf114104ce24b80d101f233e467b8393025e3ae42508eb709ca173498485350a7615ec2dc86eb1da219b47b4412fa1ba1e7c84540fb85a20b4c75590631d6503e60998eb701f63a9407c84a70942126c75e8eb91d76177c86e40f9825e03e475581331d6e05c4751821f1d4e078c111421f82663adc07c8eab002238cc102cce70e8504be0998eb702e23a8c28f80f91d56098c75e812f03c63a9c00883cd1c664bbc760412f81f23aac0998eb7025e3acc10282cb05a63ab47608089043e47a2102c51f055a03e4755812f1d6604cc75b8ce701f23aac07d8ea502e23a8c032803115363ab46d382b323da3aba097c1331d6e05c4751851f01f23aac192812f06463b041028ce701f234dc7554323825e03e475581331d6e18dc69b82ad84c63af407d8ea5004a00ac0458eb9096e160c05280d0825f)))) (q (q (ReplayFast.packedGroup 6 0x4152350c0310d411e860f587a08f1b128480e4787893601223b0d22910611d5e3cc87fe87a31a341e84751807601e2215c7110855096e38b825a8e971a3c16347498b26341a191c1cf06451d0e0e3832e82a31a140a841618d064be2066c71f01ba1c841698361019a0eb40048e21011e35dc8ad8e2f0ada1c8c6ec808d0e4a4bdc162929502c236f2241c0d709051cde3478fce8d4b0bdc6a146a38d0632b2350c01d13ad1a7e17687568d271bcc6f546818e463e9a12dc6f704b519d62ca91e68cdb1a4c88243b18cc20ec2328c0d50ff9192606a909e8c7f016c8e3462783d24bb204cc2b70131189616686771751185626a85dd8d5a1aea2ecc68f09e116ce0658695144d16c610483c68b5f1a2c992453da3fa14f40cf45ab8de227fa26cc59b09b110262048c188b030fb427681011c1d15ee08281be8af3185c46e85348a83138c2b4453f831a389229ec4b3077e0f1c06e8d608a7717fc200c401202d14e60fc8131064914d6171830882a741247f081531ce109de1678276822b112c08a86648a531a1c513434f87660bcc1a741718d0a05c2272c49b09911386580900f1659130602383ef25b6026a25ac23b10e61fb49a3861685fb14bc969423184e2190c31e823105f90cb616984c103b6023c0ef80eb0a6a12d419686f30de20f1c27084e501be061496844e185a613040ed83c72612069496a432d8a6a12d416984c103b6077c0759301011e12fc19683bb034a0e4c2e785011da21c442708528865b14d425a84c103b6077c0759301011e0ecc2c085010e5e1c4c27086eb065a0f1a29ac4c103b6077c038806b0052130429a93090a763a7477086b30d161a3478684448a6b12fc29c85350a770b4c0d283bb06da0f1a29cc3c7003203ac16984bf0a96173c0d283bb06ca155c09245358a9e173a280c4bf02b63802270c44d00a21acc06f44d189363792265c1e303f913062cb859d261112d62da808f03b61e642cb9308895f05648ab44538caa402221ace9508d63a4a217c91f1fed0c3e1878dda883723e420d8101020a28c220dca6101fe2dd2208c0d501650fce3098077202a0fca1f0c4ad08b90f4e03c849b20210ea60ed805503b10e4602d805703b90e261f68ec286e303bc8b7434986e209b41db8b388683199c778838886731d4c700839886671a3c983432f81d606aa191c0d505e3015405742db85e20b6c2ad8547190d0b6e17882db0b3e164c2cc872d0646308c61e8c2d09e6157c2d48a5903f2403c5da919f10b621b470185d8864716642c9851f0b920c8c17882db0a320cbc22584f30ab632bc2ae85a922962a4c430886703f2216c3d5919f17c249f44da80ff23a23ef44c48c0e865f156c64e432581fe0d640b2927510010c8e178855b19810bc62cc8717106a164c2cf859905e21cfc5a742f18e2e0b6c28b85190b3e164c2cc872d05d21cfc93485470aba31e4542832305e22e541af80ff0d6e0c9434b929917a50c961b583e91f410bc62cc8a850b2649f45e9835d06e60bc2191c5ef0be6405c65242f198f22a145e9813120e20c4c5ff82f1032605140d78fcc85d31cfc61642db8b32156c7c542c989723d7a15ccb91195d0ab602381b71b9e067214dc68f1335089639f82250e3509d6346915482b71c7c0ad4267a38a30bc68a8e112415005e355801684c70fb430a42618bfa1892117d20100b649f2112c6f7044a323a116c05304b9089637b86fb1295088e3478d22842310a47e5420586ca0efa0cfc68f0d79065e0198021023d062e04984b701a1002e0058f251dfe0ad478d415d98d616bc645413da2fa173209dc6ef201503ee171823b26460a443eb81b9061103e60828fd50a21030614892fe815b2efc5e7406f8d120a8c33f406d88ae0572026c0d70159004634982510ca1003624e81f310dd002e00590d70572421a005c2bb056e41f2003c47b1afa00848c8400580b240fa001c003000e001475b800b1bc6280424e8e3a8017004400180df000e204c002c0051d46000c008849b0952129c75d8de31d8203ec75e4007800e004471980051d46002c0ab8eb102a61042005ceaf26ee0842003ceaf002238cc03180051d463acc0f7800b253e4bc4437875d000e3aac192813a800f001c0028ea31d6607bc0088e3300c6002c437875d009a3ad40068039007e3aa411280030186030405f80111c6603e413b862b006e40fc1e98eb91a6a3ada006c0051d463acc0f780111c66018c005886f0eba01ba005c0111c6600041d74007800a3a8c75981ef000603040088e3301f20c640038eab001a0224045800b1d5a3ae4116806d1d6a49ec754813d1bc63a9c0a98bec827b022c75c8003010e3a9400580010632001475180110986037c037875d24a23b7428f84331d6e36a475e812f8bc20eaa037c01100f238ca036ceaf26ee0136008937f1c6500360028ea303de0044719806310de1d741c880051d4607bc0088e3300060c6406080bf01f233e467b92771d620cbc19c800d1d5200fc93c400d844a0f5a003c319000a3a8c75981ef002238cc0038eb508663adc0378001001a298a003c04126fe49e43ae800d245a0982002c005033e001c3ae804d1d56001428f852f1d7a339c0364007802238cc07c800705b6347a003c04d1d56001428f8319138e004471984a700f204ec00384350f8d0136002851f0006) (q (ReplayFast.packedGroup 6 0xd6c39d923b0c2637ae4b7854b18f9379655786ba9bc727746f1842b020a1cec5eb8bdf177e2ed26f1c42b0e762c2c11d8bd69bb71cec59442118e220842066c50b263a1adc0668e2488eb488423a4d779aee0b0a6ecc1052475373e06a82c49b97163407e818f0385371606b892c9b6b10ac51740cd819a1af2693c12300052f4e171856e81f31c5c39d873f0e3226d478880f917fd28be39d873f17a51b7e379824d154a0de44c586e30621083e1ba820f121110b6356842d0c9918a6517812088170d7c7f743fd803a102c31483fd0dde002431086e50dbe1b6469343ad875a0f1a6d4c11109bd10ae21580091b1f0dac67ccd8319f20efa6c6c6a91ba9361e55786bc9b0312f42224295852a1ad26bdcf95131135de49682c48c53002431486230816305a6b8d1fd033e35be1d683be8ceb19d42e64aa98e462aa26b6cd7922ee02cc05a84450702359601082949ac31644397442b98e210aa6afc217078510ae21580091abe4cbc1db836b255a2dac1e381f5042a034426b935b0d7a1aec39685010972197c2c585570856358432a873b15d6317c5468c0910ba325a6b0c73b131d357e2158d5792de19546a9c73b1a9b1cfc6544d4ba1fa12dc69f4d4382ce0d2a69fc4f70b261f4e3e980eb0b1934f611d895a9a77002476980d09a6f2b9c5a28097186534d634186a70d6933e61db8aaf89aa139c068453d8d764ea49ad863c88571c4c0048271155e10ac1b58cf90a7a0a0c160805304ba182467e4d2d8e5a1ada693c63f0a39345e02f8444955f00241b5853d1ede0b04029836b04e21c4c5c1808119f22abc12e4d1589ee3452557c03105ea3b62441c269051106be07581ae8783220c3c0427387660f02089c2730c050096389811305d6002493e802506ce48041388aaf06a210ac0a14d158de21c8458f8d68907b0ecc1b5883c9a271cec5734cf985d649f467c8d0781d20d42352c6a51db133f613892348adf13b4082856e99f32bd490044ff89fe31b267bc215078d33d6176918506e6094c451907119d303ac09042a592120a92673c2ed06e6472266ed31d0a1632b68f08216994b09bc1dd4c9f841a0f0a645c2911909298e18187f11116298c8fe4875852217cc7f1844b11124a2c81548058be6200c40288750fb2222c30c87d708da19aa642c44b09e6064c8c0857680e3176437885a100e1220e0c988828fcf44547969123223e3fcc3f3910e80531c241ac8028886b10d4721846908de3902640d1d903b9257e08e927c803300644af48b5803222d2282c0190a09248600c89208c7f006431f43ad80320eb229ec0190a79062e00c818a86e300641b8444d80321132636c019193d005e00c801698d700649364005803200121ebc01907ad311e00c927a988300646b04c238032354a60bc0191a29103e00c840e97db00649794bc380324bda152c01905492eb600c92c69743006495942678032099a3bbc0190eed2dd600c8c8496730064762424b8032092a484c01912112cce00c8c46961f00646364471803211c2580c01917412bd600c8c16958300648b84ab18032372a406c01910191f1600c87c4955f00645d645b5803216d2068c01901a1134e00c84d2806f006401b44f9803213e2554c59d21a2056c0134aa585da0de48e44a9d8de6056a54dc335028d2a5632f858a94c71a5c1bd4a61893a131a4a7c94f245d1b1e11d81052386214442a88770fea0c2418586c71b1d1ffe08183590ffd28d607992d887170e8c1c54491816a1242518c0b51af2015428e4171816a35e402b817085f70bec176811e8b8b00642e247e78a421f9a513c0190232320241dc273107528660748142941b345c0a14435886a38fa1f7c3cb07dd279e8bc8f9880e3056c065406b8202098a014c13105c2357a00ccfeb00521cfc00c4029941a1cf400cc9e700d601c42718445005200644ee8d832629284e2c98d6c93f3039c4fc4a018936105a4fcc56b033927962908f8693bf02ac34a82c693b3079c0fe49d7823a137c3748312933b100c0a847dd8412267207dc87110f64b5c3ee87f501f5274e27b8cdc939b1bac1cb92ea938f0df4107c20f078d26fe17282e316a90096019802524fa2eb4900499b88d6225a4b7c73b15391e163bc93030b361e124b5cf1d0585245e39d8aa48923025c001400f922e003c24846f78df61bda4afc4f90a392486490919c923f247c7fd84a31ffd247e25384a1200914162828503006d10be48f842f1d9a11bc801494b893e1332492c06f097233a247ccb930a6a2ff2465c1850a36048a45ec8bd03c207a47e948bda01a3f2245bc4b9241d1f9e3c387e70d9d22d604890249143021c69e43938726231a44dc29926fd22664c48748854f449415390ba90db2bfc1af8a2a90d32c2457e83591451217e78290ab056e4292419c03d02b201da418c4a7009201043c1482b81120214789426387da2aa41314827820a13b41f688fc822b13cc0c98114903f12e422e48138cae25bc56b80ff16f11ffe7ea91c28fd31fa499a810101fe2dda3f4ca65143a041451a45118a223e7429a47e581e60522371c6e70dba1b8c3748e071add1f4e0d4858c8def1bf437b8bc28f9f11543848be08f872e4464e45b383c235c21d6c0dd075914a629485b285b7168416d44af83c212ba3dfc1e325c11ef604493128f771a2c94347b58d06) (ReplayFast.packedGroup 6 0x1cfc5d7493583c2078c3e891ef1389245e5728c911806217462c44ffa10613fc01b4913a402335c1dd490197c2228e39e8bd0907b34b441dcd6f078d0d2e8f183b325a60d2a285c83b078d116622c80d08a0b14143188635222d1416859862f21790dd616682a8821b2cac1ba8289059e142c12289c7061a472402d810d05820c1c34f8af501a21414451483b9f0635c2361c6c318c5206e93e822f19d2478a3f2c0c3042d1f3e5868b1b15322c6442e8a228f8b385c7754711807a00ec00146e398f632442db8cb88dbf0a4459340cf819e0eea361ca9115de303442e8c9a889b36dc2268c228d431c847ec460789ee353c87e45c586061b0c38d44c58236044460b43d387960f4a216c1f509b1102e3e58d6c87e71bec3e7424b8dca092a1d0c96f23ed0de6304883a86df0d6440d436780661a821a8c33f0fc90c5603493b8854b0dbc1df403f807e0fca131c2eb133108860f3822084970f8c1d041ff83ce07fa08cc24b0231098637e82e1239e1c6a08bc68f0b55042e08586df0216339c08b420f9a7e117c0948d4a822f042c08b87110852313c4c5831523160ac208bc10b022e1c5c111856882cf0174206411782160934379897d06e64614130840b05161b8c3bc896c8217181c32b81170e260bac1388367069a0d4493e83b70a1603f4160816701b210b40858cfd13ba17bc107873b135627dc13189bc841f142c08b927d06ce0b044ee827105d61c4c1a88167085a0d341db80d90216024c41e895f1a7e1cec5058935132e26ac48984c513a9045e1528379060e045c28583bf0b8a00d434f82ed20e2083c1da8a3d0a0b1ab43a18d2d0d76141422c87c50b0d1a7e1bc8614854b0dcc28583bf054a1854176869f114633d44e985570a7b085c06c80dd0a7a0a223ffc7211c3613f4636466d85d61c4c1b3827106a21bcc09f8b8d15e9185e2f786e71942185a2e2c379161e1712130c69504c117165d080310b8909861b986f3049a339c8e486e30585045e12981171ad5095e12b826080e31c8c0384665a386367c637453f88522fb218ac68f049a0b1c4c586f30cca3c7437184390c9a0c54985853e8caf03e4215866d0d8a195a336c68f002209448a0866d19aa49fc0cf465781f2088c6ab80f90d1e195a362c4e7033d19964b582848487007c12191f08b5b2614144441b8caa29b21fec6bd08860c5a07cc0f90d16348c20d80f907fa1cec377868b239a10ac00486650d8a099c00e80330d421ffc00485ac8fff1c5c39f8a2f136a3ec49348a850ffe2ffa362d2330835199620d8d6701f10ff634580090b42483420183fd0dca36a460b45ad84aa2dd20aec15d0b5a31ca205c373081503e607c841b0cca1674271820d19f60f0c9ad85010d75167e2778f7088371b142718d830d8a155c36284e30856106c2b18916883703e436289b10e760e040598901085625fc2cf89bf0caa106a4dfc1231a6e285c001441b996630dc5a58c5f197a2e7420d823b07da2ec24bfc5630d89245e98e8cf51fbe1aea480c42b17ae19545ed459f86b613d21c0cf69070108de34684db0a8e167c1ff8237092a41947914875834e4a423acc08106fa0c5a362c0f90cca16bc9668d83096638041df837d1abd199607c8d56862f0a2c14490cb059e0efa189c39302520c4a07cc3170aae03e2205c11d13ae0c4c20283f9161d03e621580f90816032c1b98614881710ac18b80f90a8e032c30a835723d6277439d86f70196168438b873f145e26d44b78835185a2ffc59f89bf047617cc1488be310ea1d640c7926909d6457487e43178816138c6c180f90816240407c840b09c610ac8c585630a96327c39d83bb004e2e645eb8c7d18b64afc544411986220c5c08c8b0e881710ac07c80cb13ba48cc30a8373081610ac2ee868b0caf34ec35686b688171c5c39d873f136a3ec44b78c2d167e2a1411d83ed081518561df83bb0d5e09bc958918a8bbb030c10483bb078503e607c842b0012142c1b9931d054a091412985dd0c2a155c27c82170186139c03f86568c2b4c74285861519ea32b22eec0090102271c144826f155e1774068465787760a24176853c8c2b4c742718b6b231633d41dd43638d8a1862152c28319ae329207cc363248a30641fd840707ce002430a91eb0d1616bc96686af1a462ea4152871701f23ec21b1c65706c61c5c61a43ad9a5a0efc1d686bc8caf195c55083628cc71cfc55d46578cc60b841ad836313ba1c5c2ab873b0e7e25bc41a8c2d167e17cc04b823b24de1d642ba87f10fe613ac1f387d91072222c3d487d70cae19942238b4f0b26372c509466386c6155c6da46578d2e198c54f43638cae481c32b83630e762b5a1b1c6572692195c4ee8717122e25fc1ad92170fe2222c39d8fb11652318c60a84e3012e17cc35d87590d2e2dac275866514ce111c2258b71189a063c1b1497f88561cec5de49178476376a32bc9171876245c828897f13ba245c20987170e7626d45b78bbf16d6195a4bfc9dd122e08e438b873b15fe2dbc4da809709c61aec5b581230cae000c6bc9303088a191414249179bc6277448b842b1bd6344c170835b0e762b244bf8aee922f378c689823b122d37ae39d8abe9bc7378c6fb810506b64b143f988530e7e27746cf835b0e763cc46fd83ed1bd537ee60e854b185937de082835b258a1fcc4298d9f05c2))) (q (ReplayFast.packedGroup 6 0x185c1ad835f142a1564331461798761cec08a8239157e181617086fd229a0c0a2a7c1150472185c1ad835f156e198c50a83ed0a9e186c55c860510f1185e08a82390c2e2afc1709217134a1fc456988770fa5185e08a82390c2e198c37e873f129e2b3230bcabf05c2114c90b87f110ee186c1f685ad15a11816429918c85630ac4163450f8b6e24fa280c3ed0a1d0db63028c2285971a0c165827684870d6c1af8a38822b04543dd896f0486195439d8657022a1a0c4768d4c84c31a0c47642438a021cec121811525921d2c3bd87171f161cfc1b68a8506ae0dac07f8261145d140639d811504861c5c39f8f8b167e14043bd8a848a0308ec1af80ff096a0c2c45687f10e3621dc57c440b8e7e2e52131c0252431090e38b8025136a04565b58557022a4804091854b18e23dbc1318357048610ac27186531a46102c9ad828b0f361cb41df86711c020f1c280800b097207d432f895b0b163efc2208fb31f8611a43e7426396d6155c08a836b085648043dd812304c6285c7d24263822a4804131836b0856185c091908f1a7a3e9230bc11508564804035426386d6090e3478f8325920efc67b824307662ac47da801709ae2b72035c73b16f22dbc55a806b146d045630b81150e32098a30bc2630b030d5c28541158b02194c35686a704c60d5c1458283260633c400583bf0ef601fc08a8c408b03098c01287590e7613d2131c88704462dac39d80250aae1eec09186171026098c7be823b0a962d4c2c08b78910f195c440c6831a45181e2c9860687e7147c1f9424b8972092a118c025046121760128d68909b28cc4e6480584762012156c1e1055920f639d8b6e903708545c3445d8e76204a0efcb7303bd0f0607f83c080df01bc492845c86db0f1c1df917d01aa2ac2139c36d04e51ffe378871f0d1227fa34fcd790f96104498d80b314261a7a131cb0b1646098c594461797ae316c5448ae71a6e1bf438d88ad109a185c4918c7c8fa70fb430d47c5956a025c5b747a585a60f0a3cac5ff0d0a19fc6c6925c8e8b13b490446df86da242a361c4f714261d1c3bb44c58dca131426f46a38b42007408d8c808d3f16642f6854501491a4e1078a128cdb0db446746698e2e20d2332c1050d82454438d462989de1b2a107c197041d13d638b8fbb09e9186615d8f2685630b0c17880c3056101ae03586bf129d185e08087a5109a070c286818f13f6324a2f2c5910b1116b634186a72425160638d88ad109a253c5648c1d1246296229ecc7b192232d497d8c308a6f02d400e81a889d729e42258a5688f308a429b439187224872210c73f184d0f765578adc87130e245e0870517b10e26383870918fd0e06596809718350dce0a8865686e31f4c7ca81290b1107460e88cb486272c9c609809715a90c4630c8def0be232ea183c405142509de00b867a84c71bf44a742558822000a129c4bf0b9d09362f285df08f2161a122c0330f7107466018291168504761ee917503950456462835d1231043e0d285970a06116c2c6410d98c21b7c5f4410b92620a444c940f98e7a2932077c7211ac1033634186a30cf100be28c815a804b00942b1802501020dcc066802f154a03bc07c8da481df009401780cd06e6335c077907081f333c414440ef81020dcc0868316805f00941b9802f239605fc1e340cd86e61bcc0668bf702b620f43cd40cd86e61bcc017900f02b61a0c1d687451e5100be012808106e61a7c18b402586e6009467b92ad13ba0f1c1df84e31a46088c6c1856103ea1aec3cd872d0d2e0b4c4898239021603e418980cd04c600ac2da854b239603f40778589021e00bc5478a5714ca2efc543402f823a245c2f98115177e2f940178ac6822b2b546258be918260454621411d969a2bb465a8c8318c2160461c410f88561cec361898f1dd621c443c888710a64a0c3328b2905222faa085c373077e009427186bb05a61e6c11192ad0776155c67a40f98aae206a066c557004900be42e8c20804b0dcc012927d20e20c1c1df85ad19b900961b9853d201e0f1c1c08217023a15a41b983c70a7a0e0410b81d10de6056c08e89dd201e09dc07e8255049a08e401280f9106a0e847d88bbf23f5009613b80fd061a14f480789dd06e60f1c1c08217021e04740e886f302b60334392802504aa0914085802f0c1a1a4c2758745137228144f983891351042e13b830d0a7a403c4ee8373077e0f1c1c08217021e0744379815b019a1c9438a8255076e094c1228239144e2abc1b8831112420f5c21086bb2612111434b854300e604ac0858835074235cc8fd844b0f89042e29e8373077e0f1c1c0821713ba09dc37981d102b60ecc0fa80fd0e76042c3ca81630c2b1cfc542410b84aa093443b888b0c2e324c5a28c05186619a465b402584a609543798025021619b43ff89b9140a27444f989a909de0e221c0c4e700fe1e6c16083808bbb350c1e2453d84ee09341b98307078e0efc29e897d0b5b177406786151882220418b453d86e60f1c13b8307061a094c12286f319ba14f439186db0dca13e431442e9a3f61cec174453d842e1f9429e807f0b5925fe39e8ca68f8711041444777a2ba162222cc73d15190c4622c877684ef0dcc9008cd706220bbc98e82830c2a09da15ccb9105721f0c2d48c8692fb41c406581d1153925b639e8a8892d7294439f8a5692bf) (q (ReplayFast.packedGroup 6 0xfe430640b984d20dac1458d150171072e378917d042e072c06e84050516111428983f90a2e278423c440585160c7695b844483a343e48478f2d05761f9a096d0b3094e42e2085c10b1409002e005812d06ae185a096cb6b03a20c74202400b898a002c1388713025a3f2a270c78b1b0513160e8800b063b12143c9400b804a002c0e888e312a20d7c18e41d1804a0742246c403098a188222bc45d0fd10fae6e78d7684a309443dd41d18b02115c2b1845703a21c3c38b800b0e760faa0e8c4570a96115c3878c7106ae115c956900f00162e5c63d8ae518060b8c4408d2313ba194c65a81d10e5a0efc6188c8519ee310464885b509722a5222cd303247a0a2a188caaf0621115e1ab8cf908090fae1f58b9888a7015c3ea4405a01e002c1d043eb95120d7c65c43d984ba4adc58340b984ba02e4351437988a628fa1b0c96d14f90c46341854e850f46a40e2423f95da0414630415f98ba041457440fb81f6398c0ab8fd081f705540af8e4e80db14ac1f5400b804a01b4143900f011e16148f1899311d2002c5028f830be6255c004860f047e24c42bc80fb01fa040c48785251371002e1ec80250012023400d8091005a183c498825d00150a1e1ab8585050e4ab4807802500da0c441a7c5570fd10c46143822306ae0a1c956900f0b0a0094036831115662bf42ab8255824627745b683c7012e0952188c357050e4ab4638900f00da0c4458a8ac304762204605855717d22a5c1f689dd17c90c461ab828718e2403c2c2806d0c1e0b8c1a783bf07460edc2ab83610a6a1fc43f587f310ee4b5c4298415021a0c441168cf701a10c46956831107da27742a58ac714ae248c60d4361a55a403c18c823904763dbc5518b5116922c9c4ee854b091a17c4270882716410d3e44082878b0a01b41ab828708ae403c2858025069e26d47d8810326710d3e01289b51f6220d4555823b13ba47ec1f684050d922242183c73d181d0a1e8078286854b0ecc15242f788b229fa143cc710d02161403683570237046c2a3860f077e0edc2858d87155e1cb41e386bb050e3da410b411b93ba151c2d883bf076e03441e3811b05721724557850b0d7647d434b8361106a47ec5558d730be6148c22584f321de0a445f8411b8b420d9c361811b07f20c1c8ba422d804a142c7b782c10d5a0de4116428797061c4c3028271004a0d3c27c803704ba0bdc143851d88821472340c3570b0a1a0434a83b70d06361a34ac683078a085c06e86bc8d031bc42d0815a8ceb4b4c3bb430784d21f0a08dc11b060d19c637286e90d49197e969861a880b458c280434f84e21c4c00e807d080a3b6414386e9160d0bde17b80e9069d16162c2801b0c1e0d5c7c1865e81f708ec07d458586ae183c30b80810aba00942a9877b13ba142c9938aaf0cbe203c2c28d650d7519a68078fb08cc730f41f68c648cbf0094040877b1106097230dc5930691185e1388081051114464bf8cbe869313dc3bb406d804a0d242a586170a2201b42c0861b06be1cec091886d1026277408a923d0f8a000a30dc6170a2201b42c08ee50e7621b450f8a6714e608ec2b78c7105c6293230bc3490c2b0d5c95645118aae0d260128348869f09c48cc43498e7601b438b873f136a0d7c542406d804a158c036420780b60972036c73b0aba081c2c0806d0e2e1cfc93489b51f623c443638b3e80db1574103858108561c5c1ab8617069e18541a482a90e7e26d47d88f11167e2ffc082823b0a2215e41f685ef0be630b403688348c2f1574103858118e21cfc38b89b51f623c4459f8c7917fe08ec5e94207840e2d6230ac2f504d22cf213bc68304ed0f76148880526450db638f836c849f005c1ee40618152093c03e840502360182302c03105ea09a476c454f802e1ad2249c229006d0ffe01283ff0cae002422bc6830d6e1e6c3558aae87ff0ffc22b8357255a01aa22bc3ff09261cfc22b4493a46601aa22bd0210c2d114e3408cc288172274484416b82d643640ec43ff881601ac1ff85d9033e110c3e0440b88160ffc347845323fa1a5c39d8a2f0dfa4c7c8ff88b088a7088c1ff440b80d648cc13091d711021cec2058a2f0e36185438b88ad0fda4a847d843ff87fe114c39d840b12e619a442c8a2e88a701ac3298c9f05a6009c1dd43ff91021cec1ff840a88433c2431b8f3a8487155c121406b93ba01aa053c71f0d2a166c249872f0daa1b4405343ff92e608ec30d40a78546300449280a71211090e22b86870a8e0ffc33a874880d70094035406f85da35140378033035508567c18add077e0f1c3548215188101ae121806b08a6195432b82610841114e121854f00d6045411c860505c20d6c229842104c21cfc4d28c288c0b090c035895e8487221c2a7806b0486181207dc0fb1dd518162a7806b022a08e4302873b1769090e5b582428a9f20f4035c06b0caa153c32b82611aa5153e443806b8e7601ac2a7835b09ea2dac517454f8a9e486230bcf5116a9153e5b584f480d71cec2a7811500d6185c11c861b8e7e1c5c51782e108a6269465482611069185e11181150472186c32f8261247a18145ef8b0b1dd6025c43d8f2d0fea0df430b465f97b60b844d288811979186e2298da105c221ec3fa8b6b0c2f0c2c07f8a4280d71cec20585570ac601aa2a7c73b0a9e195432b826115d5153e61d873b0a9e) (ReplayFast.packedGroup 6 0x11de0698288847b39c430e906a84434ba43a84001806e42dc85c849d02ee3c0c06980d5047a39c40319049006e42dc24e883f000222840a581531442407a000c063108620fc9748221000201da11ec037099a42da0bbc037216e42e424e817720920364738803b02e908d6738803b006e42dc24e933c82ef021401b90b72172127411a8177044108d601b90b7107e131c2378433216105de031807f1ce1036e7c0813f216901b60bb8fe0806f035c06d8f031ce200dc03680bc827f06cc0db901f01d6422a036c037027e42f406e904901ae3c0c09a82351f0210dc03642358ec61ecc0dd81fa826b079c0f190b91fc214bc68e406da1661d8c3d9875d24a200dc09f90bd01b639c403180dd2092035c781806d094204b485a82350a3e14bc7f08627026a407c070901b211508d62ef83ab047a407a036c75d244e4ba46d790a100da147c68e90b9040e3f840b68a1880db105c0249265079242c485a8477116d00de06d8e7100c6035c781803b010a037482480bf1b32366c0a5815302b218847c08a1901d2147c298852f216604b485c81e700f21d7497492271b7636bc0248417215e428485883c900da08d402e8036827f036c73880d71e0600ec06e9049027e42e4254807709bb052c0a981590a5e1a02254c437216612a409f90b901b639c403180d71e06021406e90490eba137443781e1203d04fe09f90b101b639c403180d71e06037482484ab03ce3b3c34ad2e926fd13763af92c10eba04fc85890a901b639c403180d71e0600ec04280dd209213746dd886f215e078c7f080f10ce211b485a858324c647cc0d98099072a4282338c09d01360adc0d98df52141137625484a5216642d426e8f1e827f10c485984a901b639c403180d71e0600ec04280dd209204fc3388ecf25d2208c419814b02a61a0650c8f808ce3037482481e72172177c92b413f81ba412409f81e703c642e41ebc52f1fc104fe21890b3095242a406d8e7100c6035c781803b010a037482480bf1b32366c767886f25d21f7c41188330296054c31092a31f0214ac299813f20d6146c11483d7061a3232310d0491ce2054c0ac8d211f0114ee8808c508a2324d450d41518a761e540a8438b830a048a143c0ff06de07e4143415f8a22057c5ec80251736155c62e856315164ae42a58c7e837f0b9406083a710061fec7bd415f997e25fc3068c71180e2ba40128b9b05c6057c1c587eb25ae1fcc3d481bf03263254390818f13fa32fc39e8ca713f6186e2b1811a82bf2ba40128b9b01fe057c5458cbf0e7a1564653438b87162d246388c07004a2e6c171800b060608e411d87bb19610e2e1c5866d0a210e2e6388c07004a2e6c1718ae900162a2c07f87810fd61fcc96b87a9037e063c0c98c95066631747eb8c7f13f614420dfc38b037e185e0fa83c28c1b0dac95645dd942e0ffc3f445a18e0e1bfc5f04585893a128c8a145798b064a5a2a7c1830a6b146c646432d9ba20cb2292c5b5011a0cb2291c7af24561ec493580e70c4e067428f856b0b9112162428d8e8a3b024489c4517a2ce1e02289c4f30b6e0e1a1a0c3a7068113ee8d68189062d13e61bf850a89a70dfc3768683075a3b42262c71100ed0c460a18b391a3d0c066c1868b060246445128ee6860310f40a842af855e405c30085ff23221112157c15123110a76034808b09424a7a14ac3011919075e3cd8b9e8123131422e805300be0084113809109c627b469a86830a96075a048c227098a117402d805708f20abc14e809083af0a54222409181220c440eb8da707850c461048310898b1bbc34584c5229e11e2262c2af02a210f46c142af81960aba23cc2270552230c157445d844e009412e44058d1e0b149648add0cfa11ec6e2434d84760d32083c23b020d0fe611d82e30be6063c27d93231682200a1a6c02516b50d2e514829114950be613682f912390d1602b8dc5090e1a82136c49908d2131a116d1ed26fa0acc2339176840f49449138521094e241c83b41d180c601a4743411d832e047c5808d068237363c00c40b9855e0a0a030c72d075900661b5801900c204740308019017201fc99783b709a6034424b836b0ba2403c00592ad023610ac22e8fa482371fa41b5800b023502e605c836b051102e6030801906d602e408ed2ad024502e6136836b0ba2403c00580b900fe4ab426980d1092e115c08dcf971f4613349128846817309b41b5827104d2134c44082231bca1ac414592b71b0101862ab8019a01e15a4030807f00fa0dac00c8713170609c4580834d076e08b4068401986d60184807807f01720064378800b023a0d2c2ee83b701a20a0c0e889dd078e17640ad8de522ee1d1c6f984bf0c36046c215912312ba1cec60f411b86d6046c1d041d1823a0dac030807f017200642ee83b7040e034208ec36b00c201fc05c80190de201f4134826d04f64cbc1d9833d068a3dac06883f90222110401b811d08863d34807836b001627741e38de506461b0c25f81d108560ae479591fa87f301fc068836b040f45f41e340b986d6081a00cc6f100fa006413480b90a39081e45283c68033110400c406186d60b0403041cba66e28a2030c36b00c20a2205cc6db0ce10186807856906d60f1c134836b00c2142c103828a80c34cbc3788345067a09a41d9836b039613c42d080b900c21a2427c80190dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec0d590b100ea2dec04d407580b600dc85b80c508ce11ac6ea90b480bf003c85c8001018a030c4068f03215201d47c0805f0f3a029415982b701b6428480f81ed04660aa40dc80e51b2d029602f876d018603144068f0301b239c401d805b006e42dc367899b013a42c485a84671ba9017e03a8f81018603144068f0301b239c400790b900024a6c97480bd029e3f84079813302ee147c859822924ca017a03ac05b001e42e43a1901f03da030c062880d1e06021406c81491ce1016e2b58075014a407c06a8f03036e06e48248f8101b203b402d828081db00042b58075014a407c06a8f0303723e04076800f21fa049a06ac00f00021ba42b580a50b12165439690fd0b1e407c03a81b3017e035482481b51f0203b402a931b12720c341768b0f05de116c15840a580ea06cc01b90b7001e42e424e800101ee0e4c0d490af072e0bcc0f990a1014a3c0c06980d51ce241243de85d30f6608040a58620814b000403a81b301ee06a41cb90a101120e4c857800f217207cc01b90b7029239c406c90490ba602940dd82011f02052c02882fa829300dc85b800f2172127401d927880eb052403a417781e614c40994149801e08a203ac1492092036403a8f03001e42e40bb82352166017e02f90b4835711bc5bd81808293003c85c813f806e42dc0ff80a5801e42e401b90b7174a1eda03ac037216e003c85c849d0002035482485d300ea0f1407981e706a20cfc28f8d1f0b7e052c43587b703f901d601b90b7001e42e406a90490ba6034c7f0815309961ec497481ee801f0004007820920920a540a490b1014a39c4197804100ea0c440a490b1006e0824052832f1ce24d543ae8815065a412400090b7036e04fc80f90b501ee06ac2b5891c814b0cb410490490002034c78180a5036e06ec80f8f81118e01440c182fa814b05248588037216e034c781832d0002003c1049049052a06043b4818707920d441c980a51fc227e480f43c984120f12196c1492162082401b90b703660f240698f0308de06043b988491be242f419683c4879306cc0a490b10002003c1049049052a39c4197804100e90e160ce80e71fc105260a482f5888239c214ac1e503c642bc1a88fe0827f06ec09f4149841241240a48fe103c601cc1978063000200dc85b84332166126c14a936325d236bc850823305ea022c04390b5203e03dc00242f580e6082482484332166018c0a48fe103c600dc85b849b065e187a0a4c073065e018c1049049001e000401b90b706a203cc0a490af05ea0e147c0803d086601dc859875d09360a5400290b5011636ea1c2c001001e03cc0b68142865f082400780010dce1b746cc8d9b029628340a94209801e03146ff40db80021b9c36e86e90186366415982b70411003e197800f0a5a42ca007c00f2162034c7818047006e42dc237851f0f0e208441692c101b50cbe28f800f216200dc85b8e710a5a42cc02083d2801f00dc85b800f093610cc8594209909a42820f7d3631ce1003e28f8001006e42dc007852d0a5e42cc7f081ef088239c414b8f99209245e4313901f04120e4a0f7c00103de03641e4904883df052c0008e71068e053c7c080ed00ba146c1048120824f06cc0128126801f42bc0079049065e3c0c06c8e71007602142978fe103de49e2007d0af0a3e00040f283851ce214b429790b31fc2003c1e4c14d1f020094076854e870b00dc14b90b6865f00dc85b80d301aa39c482482978a5a0f24859420b893242d209fc13f1f01036e0698f0301b2412448a8f810136036c0d981b70ad6037e197901e8003000401b90b701be42cc1058f03052e03648248477216211bc02384e51086210494d882d25821e1c06d851f070911de220829784163c0c06f90b31ce211dc01b90b709360a5a23bc20b1ce23c0c11084670002082c7818037216e11ac85a846f21620f542bc901f018a037c85982952092126c0348dff0a5e3f840f48ece852b3c0c7388037216e126c0fa8295068e1ec44218427216211dc26385b308ce11ac254d01f25ce42d223bc0370bae42da06dc91501361e3406d4427893611bc264420b8002034c06a8e71068e4d8c01b90b70002037c85980d31ce2035482483c90936031410587668793147c29784d11fc10d1e82484dd1ce1037e06f831188ee3c0a06fc001086642c401b90b708de02546cd8d99018a14b421d8e7101be0c442f085c7084e127c85a90bd20ca15fc2dc4311806e42dc14bcdcd0ea100060008229806e42dc85c85d3209203641444001a172000485984771e060f2482480d900be08d485a405f81b239c401d8229006e42dc24e8f7521520364738808500d200dc85b849d018a02fc6cc846708de0d1c56790b121420f546ea845f0cc20a5c3e692af26864ba49948f59017a08f40f68fe10296017c80f80f106210a5e15b8069052e36cc10c906b188e08846d781ed03e2407c0788fe087930214034803719d642da1a3c46708de22dc1ea90b0852b01cc0fa8037216e02fc6cc8d9b25364ba405e814b02a605643108f8101d2286428f87150a561e1c50090b10792146c31f8294845342f4854808500d200dc85b849d018a36646cd894b19d6210c420883f20924ba4960886f001a228406c823d03e242bc80f8e71046a3f8401d80bd216a03c4338814b08ce11bc68f92d321620d1c7a18229188d) (q (ReplayFast.packedGroup 6 0x5a40074047802a011c0c18e7100ba42cc21990b126aa1d9492f82dd21510176023817f209205b47f081e3030639c403190b70aa6126c26885212172017480f8087253e027673880151ab501767388015075642d46ad829c808f42dc01f8015008e412402e90b1013a39c421d8051216600941e5812325a203ac0d980e9203e22f47f080a52172148c0fd40a58ba6081c3d684ca813b01748589049002a4d543b38849013a046405290b90ba6298208cc00108ce11bc1788f02814b005485893550ece212400080a51e060bc42eb8467099d029614b801526aa1d9c4248427216612ec2e6409d802a017485893550ec61ecc824803f0002366c0d981911e0607340ea901f03c207f42e990b9052e049c2b4405da092017404e80a51fc102762208e71002a33840d987b30f7d017601f805e808f42dc01f80150002011c858805d088210cc73890b3013a2e1c0909169217203847f0852113ce41da04ed0bb001242dc73890b3002a06cc0e781c71e06407c01d80bd0eba1d7c0c392c10136378423390b507aa3c3408c8535013a03847f081e9040e067497290b8808f00fc0a98e71087642cc012849b024606cc0e78f03008e0116237804482a7000410b80150366073c0c88f02824f0a6c6dc40d394a6295c32a8a54807f00fc8de80d282234a6c42184e481a7034c28d90b1007e42dc00a855d0a8e293c2378f0306460f1a069c03f216e00542ae855b12d6146c858851f01a642cc24d8069000211bc781832305e241240d981cd203e021c0f0811101aa39c2088c1e1002a4d543b187b30bae07f2069c55b0aba146c85885150a1200540008d99087639c485d804126aa00243ae875f0ece061c40c884901a611bc2348f03216a0c8c02a82f122be0f6c8c49065209206cc0e681110ad60db480f8d1f03c20e12069c01514ae0fd46f886570caa42f43538a54807f00fc2ae8547029e25c43a4403f8a36049c00a84ad088615742a384370ab60abc85d90b3007e0f848c8909101a6197c7f085210b9a42e201fc4431ce20054284851b2162049c85d843721660f2c01f906b055e157428c85151b3600d401281970bb20f620a7c0150b922c7485c413f8cae057a093c4670a120054221851b1ce242c4020843721660fbc40e876700ed034e537841b14e102fe012811b028d005600a828880b7110c738401581a60054093805b2092052c00085e7042d005609380bf2166126c00a805b2092052c6cc8d9b027e17440a68e71029e049c6cd8d99002a05341598b1321520a6411e414fa62e10443ea8f8108ce007402c814f098e42c47f088430796050c94d851f082d05363bc9035260504fe093805b2092052c0008216824f02fc859849b002a016c82481cf0392074c7c0901f024e39c40a7803d1fc204fc0a4805b2092052c0f690b91a3214bc07a86750b910526738808724f104fe00a805b2092073c7c081271ce2174401e80bf2166126c0ba4127802a016c05f80f7a09242cc24d806909861aec0e4901f077e374485c81ed01d9039e8599265083a42d41648504817f10ec14440a5804a02760748534802b00543e190b0808b249c04d4015802a39c48548f03044211bc3b6882f1086225c6a88df105660adc83590bd2142089c31282cd055642d4330821c802b3c0c2378047013a014c83590bb0c2642a46a880450eda005490f409da1760094781846f008e0f9c26190a90506029480f80bf09922104960809d05660adc8508d8308b902fe261805b2092052c000849f0936126424e90bd216642d485c83db0af20904453866f09290296004846f00b641240a58001014a24a46f884cf099242d485e85d1092e127462090b9215e062c3f282cd03661e8485040a588de011c4218841267e4b040c0809d036606e415982b71f024284091845d0a12183c1fa405b8296016c73880a51fc205347c0843b0882014422190b3216242dc1e5849b004a03ac80f80e701ee3c0c0db846f0356060405f82ad0ba61dcc2b8811d909224a207bc0a51fc2052c0a68f8100b639c402884412162110c85b843b21660f2c01280eb203e126c0f1806501db021c06a40eb81d6047c09281b3039a142478180bf88de1302052c14b014a016c73880bf01a7110c85b40bfa5a6147c3b8844105fa42cc85880bf2171029602d8e710296407c0528f81036a039422090b101a600ac221843b216e42ec85983cb01b6037e8598069093600046bf842b01be16d445a90af084a428206fd0b3217a14145798dac81b710ec8598069088642dc24d84412162407c7c081b503c2021c85c85d301b306ac78180d5845a42a2069c44121624d0485c8443087642dc85981430a3e02fe3c3929b108622e2052c05b1ce2052c074802525a201d62a3814280b707d40a5807302b2054c7c080e9083e016a02fc0250245016e03981f5068e04b485981591f02054c074814b0286147c0128535216200de020876b0091003e0128124800302fc00086dd00be412402d8f0301a639c403a81b3001e052c0ac86211f020bac02a811c801f016c78180d31ce2003c85c805f209200dc85b8ccd26c501d600790b900be04fc824405b801e42e402f9049006e42dc2e9849d00ea131c42287b303fe02947c0805f2092016c0d981b701bd01d601b90b708de01d485840a5806e42dc00790b900be41242e9849d0086) (ReplayFast.packedGroup 6 0x1b60328e710ef20174009800f075607642cb85c680cb013c85b849b000a42c41e5806900ba169c0099049001e3e040258447002a4d543c4875d244e061c3c3870500ca17441d5901f010e03940f081b5115e06746768741229213cc17185fb2369019600a804f216e126c034805d002641240078f8100ca04dc80f4065810e07840da8da280bb004c824804f216e0054022d0b903ce174c02281fd03661de4738805d1171011600290b1002a1ec497493551ce2011400a800521621ec497493551ce24a6c85c80132092003c3c3805580aa036a027c013209210dc02d4013801e3e0400290b1009600046cc8d9b00263c0c02784372166110c85d806d217a019449d406d88f612b404986b3002e11948cd845e80cb39c400a8782809f42dc14480131e06001485880930002013c21d90b3217601a41e5849b00ca044420c85050972310485790a905b20acc7a9901f03d603b2032c1890002004c781804f087642cc24d800521620f2c03490bb0126003c7c08467015e19240d9901f010e039406a81ed03d242e406f8fe08027001485880130a3e01940c4806d2166110c85b804308de1e1c24d81b32536210c193931880db10ec032c013012a001485880151ce2019429690b9014a45e43b1935480cb39c428f80052162003c7c08015216613143ae922724a2012405d812d20760f5a009c00f000a3e04009901f0372010c2218e712162012c00a817d1152119c1598098802702140078f81002a004c7f080e3025e42e40f88065086e42cc09685211b7d01960098fe1025e42e40f8800f1f02038c0328085000a42c40258015216e01b424e90b30876492c075406d8936003683b85210f1e20a40244005801e3e0400a80051e06003421990b3087a010c0dd81b92092407c2208e71098a1d740098fe1040e04bc85c401381e204ca002c3d5001e3e0400a8001002611f402c80af03661104738803d00ee1d7c9018005081a14242ae810901c603947f092d3203d001602c800108fa02bc7058249000a02447af859700d90246048843d216e1104009843321660274449849b21760164000847d015e12dc25c90b9034642f4282864d16760574330869c80db000423e8e0b07aa01b422f409180b2000423e80af1c160f546cd859d02764c52036cd9913c1010e0368043008b10ec8594043a16e003c7c080430936024402290b081231104036d0b7001e3e0402180151ce2064485880bd02fa1d743b3846708d6212485a800d086642cc24d84cd0ba201b485c83ab21da407c2b5809080db126c26680151172081c8248fe1026603c403640a5801e3e0400a851f0a624d647f04013886642cc02c847d00021ff470583d50a3e003c7c08015088210f42a38e71216e42ec206803d0936092403b809d000a1d7442180e1244e02940738fe10a5e068a006c3d50a3e024c00a8001010a10cc220843d216639c40e890b7217602f424d809d0eba210c9138417083a004c28280a509723f8429790b91882003485740a5802a3e648bc849b0c4e41dc80f90b927a215e2048c00f1f0206e4072875d0ebe061c9608091033902660078f81203e06e4738803d00c6039404380152162064485b843721660f2c45480bd21761d743af9227030e1d049608dad0432024485e819d03361acc2b58383051e0fa446182a9214102460078f81037200040f681eb217242bc25b8ab1012101b623590b50126119c0078f81203e06e400a8d9b0ba201b473888a9056605cc00780010286085c00e921d0b2e053a036c16f017d017e23d805f1e061db43b792c1010a49ac3d98099203e10e40364099801e3e040dd801503c207ea036c00f1f0201b42c193a70a3e14bc8e98fe080db42cc03490b9025a079c994405b80b601b485984ad001e3e0400a800101321d743b192270f6602940d981bb1e0602bc93084830f9600842c190b108be42e409683cb040e105c7f0851f0eea36ac63582a30771029600a843d216242ec49d90bd026a07ea04cc00f10663e02036c00f1f0200542218e71007a35540078f81203e07840da801503f5017e0078f8108ce11ec48a8f0280ab147c290805525a63f8202ac52100d900fe9aa937b04d9003e01f8557001e158c02f400f807e174400a81b3001e3c0c0e781cd2092407c04381e100aa42c404c90b703fa1ec497493551ce210ec85980690936036204cc0552162003c78181cf2092073480f81e1007e06cc2e88015088639c40fe83530f61015617a800f1e06073c82481cd203e078401f85d1002a06cc0fe87b125d200046cc8d9b26ba41ac245889e808f119c23e820b098d003e01f81b30ba2003c85880471ce201548248099216e005405e80a50ec642e43d989d88133003c21e90b08123428404c90a880ab083401f4047801e1104858400f836600fc2e8800f1fc2011c221843b216e42cc24d81aa808f06cc2e880151ce2064485b85eb2092011c265400f807e06cc2e8801501d205b49a090b9001e39c40c890b70bd641240f381fd008f1ec497480bc801f155c007403f808e0154781803f036600542218e7111520acc85482bb056e41ac04890a080ab0154023403f9a8239c401f808100bd015602a8487031a04666cc8d9b0e5d03ae738801500ed029600a803b017a1d7c3b192c10f66026c6f085b308ce12a202ec0151ab6210a007c0e900a2))) (q (ReplayFast.packedGroup 6 0x174008805f0ac228a202fc46700ba18541ab8097004a11642b08557008d0176012801100161c5c87b40478fd2349a008c54b004a017c2b0835700220d64023850b15f9011e008805f0ac20d6430a805d06ae0acc2ab87e904a9004602f80470c2a158402e800b17822d6c07f80650b3201ac5ea8011081221a45d980970d3e000c47b840904c22d6c5d582e317662f741078c8b179101ae2cc800b0c2a0d5c2c0886904c226c45ee8bb30d3e17cc04b8003032e01ac27b8371113233dc5c383c680d72ecc5ee8be117822f2423185b70a1e112c34b8f3f274e1aea032c00b00be15845ad861500ba2f041ab8bbb00ca2f54035850b161101ae491885110ee0d3403589b1176501ae1f68d8b0add019630a81230016017c2b08b5b00ba03fc023801110d2095c34884911765017e012835f001615ca023c02500be002c023835f0c2a01ac3878b56808f009402f86150ac20174005815f07122d6c5e080ff0aae048c5dd84ed1246212c42a88bb10ae1eac036804700ee024416f82e300ca2eaa048c4ed0ade1d3c11c85f70be22f748958bd480cb002c5e0838902be2f841cf839b19aa0e8c0a38f8900ca18dc290873880ef03fc005818f208a15ec0aa8f54808f15840af800b0712009402f8b5b0c2a01742ab812317822eec27689231096215c42a87ab00da1e5c1ab862d24122eac3a782df008e063c49e857a808f057c31a805d004a002c5ad80ff17820d5c1cf8cd5008e01cc1e381f50bc227940b1406d804a002c5ad80ff17820e24293815702aa071404a806d20ca10dc21d8433086a123c5d9406d9c92110c2208fb91f5e11bc3ad40659eaa18d47a5405f8ac2002c1ae83590c2a01741ab802516fe04c42ab8b770fd2248c42a8797062e0d5c039893d02c5017602e835906ba0094559405d80162af41af8025154d013e39e8a2c808f0d5c0058316808b00d4010825c807f3c6401f84f9164900fe1598669007e01140658fb106fe44048d6831709f64c62022c03f1366134c7d8403f9f622f9c01f8c530d0623b4334837f008705ec18b403f8cd22ee462b8fb10a7600562fb8699001d004e86582d10d6d003e14882e50681003668d8750800b1be42d04001801a39c40008005216a005421b8433216e004c858400d8876000600084431ce2003c7c0803d008e001485a90b3002a2602000c005216a011c859926510521d9c00080450366010c78190b7001e3e0400a8d4901ee39c2000c047001a42cc0229049000a42d40078f81002a00048b68e71007a2602000c001216e011c8598005216a36646cd85d1007e013c781846b22c9013e3bc814d09121e1201fc001216e001485a90b3094200fc7384001808a41242f58045209200340008173042d00fe0229049000a42d40078f81002a00f401f807721621d9c42484c708ce11ac3288f02808f147c0229049001a366c0998173005602fa006d0b3008a41240008fe1008e003429090b903122e1c0d9804f088603dc85b404f9e06110c021400d801a3f8400290b52166013c932405b897e380202cc3951f69013e0078f8101c6001485a83cf094200540008821104a20b48bc8451269a41dc3139345063242e480f90af011e16d44c689ca808f42cc00290b5001e3e0400a8e71007a2604738800d1fc242cc28f85212172003c7c0803d000a42d485984a1002a011c85b8dcd00ed011e02290490bc225c2006c00f1f023f840718005216a42cc2508045209200546cc8467008e42dc02790b108da3c0c2218e71001a42e425885e300aa147c2e383450501015602587830091013e7f08047087a42da023c467000a42d4022904908d611a478190b100b2192480f81e9001e3e0400290b5216612842208e71007a0522022c04500b642dc2e98005216a005402790b3008e42c401f843b1ce1013e02780472161013e00290b5079e011402d90b70ba6128c00a8469007e131c738884300aa4a6c500404780b6013c7818045216e174c0f380150002110404e87b11086011c0fe405b808a079c00290b5001e3e0400a843d2162012c22184371ce242cc03b92e90539015602285a7001e0152023c1b3008e1ff2022c0452171013e0078f810376010a022c0452166001485a800f1f02016c02e804f0a3e14bc932806d1fc101760078f8100b642c40258005216a011485983cf094200542e885df0ac2158c85b8469098e210c94d933f21760d0c1f8862b0c1e0f44069405b800a42d402290b3079e1284034800f1f02005400084411ce242ec01e8077001202743ae9227083214142da90af03ca36bc45a90a0809f001485a804521661284034808b002a42c402784431ce242ec3c493550a0a1d7409a886e809f01148588005216a42dc23490b3217613944218841253620b41a1891d0a0a15ac8d14045800a42d400a8433216210dc85b843b1ce2004e9aa811d0ecd00160078f81002641240228f030376010c21b80451e06004c824800f1f0206ec02180052162012c00a805b08ce017c0be8e70808b0114240847f023101160099049002a013c85b805d096e011202ec04f216e004c82480052162003c7c0805d00ca147c296852f21663f8424d804900db45ec8e9406580ba004c824800f1f020194859915f1e3e15ac21d901f095e39c2032c05d0026003c6cc80651ce21de48bb806d0bb607644f0858324a5) (q (ReplayFast.packedGroup 6 0x2ba074c15f0cae43e479690e112ba0b545888b470fc61f8414992f1258206b4000827b211e35440fb81b301d1017e48d900f062e23d40a184430d7605dc1df401182960d5c005805f06b200440b785d112360c5c0a184430d761e6c1df80c902ea05de0678c40817333c405c417589f2032c98c91ac82df052c021405f8296017a0b6c67b103e19fa0b4c30301f5058e173809c82bb18041f24111880e0fec58086ef085217f408884fe82af048c00488d71f49055622a83f3190d054e01f873d14cd053e92a80d50dd5053629c92b9007d05261cf8a350739050e06180c509ce075a09eca730e7a29aa09dc73d001d04de3f591b70a7904d6012811a825f09741b58604825b196c3b2412785c22042090c68b0dde039c8e6411f8e7a027207cc11f0ac203e404e411f94961cec526411d88c2225208cc9dd1af5031e06382ca82270fdc13b40d581e60352088c609022504262cd824c81f7003c07d401586d6142a007c4f924322e4c0078683002a403c1bf83fc801f48645c9800f0ace010a007c00f171e005690c91011725003e315841324322e4c57b800f16d2005404e80cb155a025c0848b950d3229141bf91ad08b21b7427d917d06723cba00ac41324322e4c57b900f16aa00545ca400fa4322e4c3468b95001e403c5aa400f88261a642fb921917262bdc4a6800f013a1bb4768837f0759042690c900f172503ee7878b9281ef002c1ff404b847617cc171829105ce2f8c2ba87f10fd6012c3ec888b25ae1f5c333866b082a06e423684a503d64a9a076c2e304760b9c3f887eb11164b5c803873321f5039e34186ef0bfe147435081508177267c3ee80fd031e0e92056c73b17ad02760738ba7015a00945b089a3013a2ff405d8567148d039e807809d17f902ee2ad8551007e388c5f740ad804a2d84021835b0ace2ff204ec73b17fd01ae2108f4480a30e0456c40298aae156c0148d73004a155c2ad83330b26250c2ae86f100d601441d0868b23d6100c0738ed1046e1a4a028c5570ab601ac41a89b506662aac2c9854700a23e2c038834907f20c1c5fe405180d6155c2ad80e50a8e15744ee89b501fe06cc1998aab0476197c2c984f7146247ec04b8003032e083c30388990176063c09e811f03862c7c02887a701f631d2035c55b0aae26d41998aab0b2613dc39080e50aba1bc4341899d048613c476883a1146247ec7c5823b012e03fc0018d3f088e1e6c2618473106e1fbc63a836f00d623e2036c0ad161100a64ee8028805f2b7c8ca402981ca155c2a3855b0aba03b4014873d013a00bc17f856b190e0ae4036883517c213cc638871f0d06303c27883c11f1500be37889b5106a2f84017927c813b02742ad855700b9027639e80e50aae151c2ad8c87106a14e438f868309e23e2a014c0ed0ad603942ab85470ab631dc65584f30e3e1a0c04e8bd1004a2e4c63b82b9005213c407f8ae0813b155c2ad809d0016155c2ad86830e3e151c63b84f30ad6039415c84f118e22b841e08bfc81db03942ab85470ab603b46158c7701ee04245e880251726112c63b86610ad632bc15c85c90e02144c28782e30e662ff41d98989225904261bb8cae81ef155c2ad85ef0be6483465140ed8a8e156c39e8c870aae156c02e85a90e7a198407285570ab6157417f80ed142247ec7c5844b25f6039c038886110c632e4607885b111629241719195051a340403692c90472298a076c5a90e7a03940fc80e501fe155c2ad80ed23f62d4404b87a325f503b6330856b0aae151c2ad86f10d1e0fa48fd85c905b6112c70e872e81cb1574072855b0aae4ce2075c30b0612002c1708a4081d3119c08a40e58e7e0392073c68b091903962ae85570e762a12071c40306e5037e3728920809f28dc77a8561009d036e63883fe81b3036425184ab2275036689b84a5227d004e807801281ab0cc40a240d389d62a3a05fd0f30c4502f612993a70d7102ee0188874815f141415340ad869a2f52052c6d5073d024638084ed11f900460a5801100bb00944da404380be0174021809106b20d7404ec025172502460058a832042009451640438ab6017c048835900ba0d5c38e870d14d62a1437a891b14fe297427680a5013a0c8418f80ad00862a02056c2e10bee1a641b48817117e21f439c85210c71010e1ab800b1236010a052c35700161c743868146813b017402f809106b20d5c005891b0a160c5c4ee8441088629448bb842f0f361aec25c80999c020efa048c02506ae017c02e800b145a246c38e870d16fa04c4285831713ba11042218b6922ee1e6c35d83bf1c02051c25c842e80bf0174005805f00d6024404c8bd08123002c1af80908133002c035805d004a2d541ab891b062e142c38e86d90dae1b6c02f83c7263211049429017175e2f34469809909be00fc2218103177e1e6c5e7409981fa110c2ad879b015a00fa048c02516a901ae39e806a80b30b140ed82a100b101ae012806b00d901de00583ff057901b600584f517c101ae012806b00be002c5eb8b5d00160d5c48d850b062e2c2c11d855b13ba110c5de8bb50f36040c5df8bde80d700941ab8d8300d61c7436c843d202d01ae005806b0e7e2d6a035c05f00160d7c39e8be080cb25247d4405f8016017451d873d14850176008861500be01742b08a1c80bf158402f805d002226c452b405f8b02) (ReplayFast.packedGroup 6 0x13c3878c7114820b840228083023228a45438239151e03ac44887f107ce21dc1e8808594ae441c03f4043801e010a025c00f0ba2009c07c80438086012a041c881267101fe2ab8a6480df009c07c406b85ce297c7f1405f8d161c3c0d280cb021e17fc05f851d00bd01865b68ab3012e2bf2007c099001e01ac32b806f00c21cec504406b80de022c035800f010e022438f868301320ffc06d800b0e7626545f18959240208bc1b2927d1c4a01fc042406f8116003c04183ff00dd0266007873b011627d2041c2392402003c39d836b000a020c5b588ea81171c3c0414085814e003a041c00f0e76029a035c9dd004a003c035842b0e76020c04289f5015e1eea041c7210106152c30d4085801e014c1b5850b126501ae00783ff00d601be04c800e80d7003c04186ef0b5e1a2c3dd86a1125a09446c192cd048e099c01980850cae0dcc2ff826100de10c406692c300d50216045808501123d0445b8f1a815f022c04286ef0b5e1a2c350892d06023d02053c73f13d10296440841281331cec4fa407f810e02242ce84e3035e085422e902680fb1c3c2ff899d08021692037c5ff02421bbc3458ed1010e0214044817100de2bec03e816d0afa3b5a03ec06f0cee4b32037c12102e21eec2ff868b02c219e44ed92c309c202ba030ceeb1b262d8a02cc47b1af900be92491910a061792007c00f0ac2003c05c8099005e280c0078b63111e2234404807d00c226444db87230b5500be01782ff016e01bc497807f0e3e0164486800f010e022c042872f01de16644e7905b136d01fe04280890de61ca437886ef12aa26dc4f880610fb61f5a037c059121a003c04280890ffe1a244db8061100e01f44c880a7054601bc07786f3014a340c4aa81a712720414692406f934e2434043808b010a273c50388670f5633fc4aa806f1b1217bc2ff823913e20fb4495407d810e022486a838d071e25541d182e5040a25d2030c059121a003c043808b010a1ea44328cff140e25544e786f301dd016603e800f00b2280c45586d1004a255403083a30b3a083404183c706ae1ed403f89910176031c068407f8d120a8c2054059804a255403e8061001e1674106866100fe27c45b1888f101243544c88723076a410434786d500b211c40518e6b0a4a1ae203fc70f001d01f6497807d1406003c012895500fe02e638789f080ff0214044895280fb22040074061993e003a017c02512a9003e030800f00fe00942b380b9019200bc2ad88d4805f032406f802f0ab6154403e402f90ce202486a808b0ab615444bd89ad054a00bc4b040df8ab62502064c0c9009e022c2a8900f128a00bc49b40c98116021c503886710122184427907307ce219469984ef0dda3cd408290d5119a23041528529119223444f788e10aa2405c46c85ef251d02e605c8551138102e62b388db0022251c05c855b135d02e67d48fd710aa260c3fa82a52542259203ec0870116281c8a589ac801f01844f189c90aa2270c2798087011600942bb800f10ce202486a809d13d20a940128969001e01f44e185490aaa00fc46f81031a6501f604385b704b20322030c07d00c202e4064c56711bd02e603080250dda02e404c86a10e7a244205cc0b7260e451c05c873d137502e60438085020a33fc3d3884f1b3e159c2a888d880c3018401282a50dda02e405b86a10192154406f891111de23fc7e088f281bf021c04281f9020206f43d3884f1b3e251414389628193021c042800f12d22dc448240b9804a02e4064803e8173018401282a50dda02e4064c0b7260d02e6042894112c202dc14386a111f501ae4ed8087010a022403580b91daa3c047828b050c5e3c2a035c9db015e021c04280891dc63c6c582806a8173021431886351e7a19dc41540af811602146828f0680c301840128087010a02bc007809d120a435440387a919fe156c01f40af815e1cf44ca40af810e0214807873d12b224444bc90d5050e201c47587a90abe33fc4dd4099804a02da03fc73d141d01f6507873d13c501863768025016e1a8202fcac1073d014e39f802501f603dc11d83ff085612d445680318856002c38d85c50d7e2392016c3ff12dd006e1da87e5078500160a5801b078e00140168d830a161e6c35d80cb042e4c647b48289051609ac322831c805b0efc1da83c701ba085c3ab8aae800b0f1c2b085eb0296004400d8c71110233dc956870f077e0e8c28589b10d7611642ab81230bba055c7d28fa3175a195c35684b9097a057c18b8fa11f3e11040028de70c6a2ecc0938b6c8037006c0bd801b04c20c5c1df801b0d0612141db8d87089e0a2a00dc50b00be01840298031005a006c47a825d1edd00c60a5805f00c2014c285807d00623dba029cd83087e3062018c05304e21c4c12e812f006214fa03ec05f00c201f435d83bf11e210e42b2407d80be1abc478406180be0a24160826f11e1017e02f8143062e4c9c28591d5051209a4993828b0d16097495b801b01a237945578d8080bf052c03e805f050610ec22186bd0d764d6c39283bf05a2016c0648f6b0776046c38a8269067a037c2a1405f8022017c28580b913ba45dc074814b04f601f428583c701321af46c186bb26b61c941df804504ba016c018822b019201fc03e89dd0a16018462080cf097a046c59c854b1666476498c92d10721026621c84d50132)))) (q (q (ReplayFast.packedGroup 6 0x26841228144800f129c2d384a3004210dc159802b006a001c026817900460034168807f066e092c0a7852b184a03cc04c821e801b169c01184a70946008421b802b056600d4003804d02f20034039814f184a03cc09c407397e604e2006c4a70b4e128c0108437056600ac01a800710be289412589a1063201d4039800d21a501d67898f33008234ba039c5a7094e128c010824b01e22b3c23383e30dca10dc011802b056600d4003804d144a05e4049803b05760adc83c90e50c7e4dfc7c9875f010601cc96080a7013603740d9821680e7129c2d384970946008421b916b159e1b941598035000e01340118108809b343c6d882b71b9100d61668677055600d44ee88b680570acc87a802b0cee18940038619211100ae87a82b321b617a415a80af211100860108437222100860bc843721fe0084015801d01c203cc07a80f1206e013402bc33b0a66051a026ce0900460acc375877d21d20adc79b80d7188a01340ca91310366449c03d86950f390086011843721fe38240bc82b325b2449c010807300ae4b4c06a8133028a40dc82f8319066e0cec8628d2b03623edc874830f0efa425437582bb0a0e3cdc0c6858a80af008c21b90ff1c120acc295853300ea43a415b82b51e6e42540468057092501d601184371c121df409c4073886e0acc2a3817925b2449c704802325a603540998145206e417c18c83370676431469581b11f6e43a428a910c804305e403a8023086e0acc039852b0a660084874877d087a0f92010c0211c120acc15b82b51e6e4254622815d10b901ce010803502f24b6489392d30266051481b905f06320cdc8628d2b03623edc8748125223a0dd2019d2b5000201e42d384ab094e008c0438085092e01cc88b803309b6117a019c03307c604e2043c43701b1021621b8e1480f3000425384ab00f210dc80040798002169c03c8437123d01e600084a700f23fb415980b680f310dc000c001093a129c7fe84a320061e6c039c9dd2311000615984a7093a125c2d380b90002444c2fc817900f201cc54d92d3225240e40a38319066e024486381b121d501ce2fc8179093a129c7068023092e169c03989a1049630940798d1e80e738340118319066e0cc404890c7184a43ac5678073088a11f40068f3880f3024c0bc8e0d004601cc31580790a560214863808706320cc46b1844d04fa345c84b40879c1a021401189a10496202c61240858a5605e4011807300fe18f4079844504620f5476f814880f3383401192d3049601e486383370c86053a03cc25f0c06051a000c0b9094612742988433010a446488583db20ca010416b862b000201e43ae922d035a4aac10d90df0c4a4232042c4330a62008c251849d092e05e4045862b0c8218ec32280851c3244cc864814f00820c643194085892e127425180230116108c322862b0a6205e496984330b4e02ec8c387b90ad643f40a380f50266021c0449067010a0c3c7e184af2085022618c862b04ca1f1c4428088810f433c861904d204610ac2578f85061e41bc309812d010d02ee24b849d0946008c353808a8173008c25184a7093a12ac24b85a71c5244848a2913d02f2022c29883db25a6035405c87b90c8e4a4c0a340b98db61b9492a83370c9502de05b8fe70cee18940038fdb05763b2a05bc2b3056e0ad47658fdb015f015c02c408382b2020a053c2b30efa413c82f9053056e2b3c23d8eee813308c40128988812319dc3a9408b8a6205e48328d111c3200cc1ef831a811318ac35386570cb9021e03c861d0082424a042d2d3004612742d385851c4e433c84e9065049618ac32083cd029d020e0dd81e70baa20ca03fc337134101be07d89a302d1012e25880d0808b1cf407d4043a67200e6012870f0072088c0e540398e1e2a1c012804f007228744d88a5701062a3c562807e80731c3c2ab804301fa2a1c106859d1362295c0418a8f14ca0fb401c809503b6063c0228a79220646e490a4045841a167401c809503b62a1c4d88a5714ca0fb4012804322fe03f40418a8f0be6013c0d28a9301f20b8c0488a710b821d348c88cfa8073010c4d8802522fe059c5438a5714ca0fb407e820d03661744041804506ce496c96881251dda38fc01c8202808b295c0418a7901a611d4881404381062a3c54385f3041a16744d88a570f3e076404a818f008a01bc2ab8a6507da010c53c80d30095010e07c820d1362010c0418a93010a17043a68cfb232200d439b408594ca009402782e314e213b4380890280df167410681d9031e1e7c04a89b114ae020c54787231fd229e4069804b0bb22992025c3ed1aea4852022c59d041a07640c78083151e2a1c4d88a57004a013c51483dd00dd010e021804b01fa011404280ab0f3d0216012804b01ca1fa2022c04b04720094027804510f61fd404280f905ce0d5c956834e810b012c02180250e46021408b87e8810b1c8c0228871236e295c02580fd0086020c547859d041a1e7c0ec8fe9057e063c53c84f1242a2992025c239004a013c4d8804510f61fd407540458e1e2a1c0418a8f04720212021c083151e1c3c5438239004a013c514804501f20d2c171804301d622443f887d9111626c43eb8a4908da295a021c04501f228a43878a870ba2020c5478025009e239c0214045804a013c514870f01062a3c54388e7008a012c1a74045804a) (q (ReplayFast.packedGroup 6 0xb8440087eb0fee151463d81311ef60c941d1861680df048c39089f30a8a006202bc72300de31641d0803f0bce0f0c1d98bd50e460e8402b8073007e1644003807500ef00945cb407595ca2a1c0808359235d01ce5b583a080df045c1d0406595ca03fc0828a870ab23162000c68f0001018e5ee8c0b074e330202dc23b0615000600086a080af00048684055800209d2027c00102b5012e00091cc809300048a7403f80023bf201ec0010e5d00ee0c983a4805b01dc0164037800214a2016c0110085003e387921906b628ba004ca450dae4a12003c0090aa2003c0048561004a001c004813b006e001c016873d178900b6004855b0ace00b4003803b0e060b8401e8a690b7a16ec598801102623ea42768fe510961fe43a7832b0bea17c4037403d8e061cf401f8a750262019201bd00f001100b6003800918d2159c2b0855b14ee32246248025170a00447e08fd7178e0a945fa400f80260026004800f044635ca007cd73166a00f45fc8001000e003c2ce8025171200b4648804901da00da024c615001d01060008aa8807b0004007802d15523242010c5ff00fd003e0078009004100d67fa91be801f403c0074021801e00946b9866d006a010a007c03d0042003c0208009192235cc0078bc905c22b6c625810504462cd411d83090fe21fcc43b88530eaa01161f683630a0101060048557001e35ca01ec009001e00b2010c025001e00245c4400d801a013a00ec0250019003e2ad85610ace1544007801d000e00ec39e802114e9003e0038025001d00ee39e8c6680431cf4010403782b63262016c70f1ae5003e2b0804480131cec003400180021ca40cc4001801e0004395872926b6348c99684b100121ada007c00f0da21b3401b864f0dda00b46e18ded1b3a37e431a815f08560ffc0458658805b1b5401d839b007a003c36886cd006e193c000872b0dde1bb437887290de61b4c35e86b71a4627742738041236216345578017088e4644297855306aa45fc3d28217050a077411c8095005a057c37786ed010a012408f83a71145012637786ed0de230f465c86631255010639486bd2762000201ec00126b6138c39480570d6d00ee01e80010076160c39480bc807b000401d854b21b900ee01d808f00021ca435e86b709ce0b34025403b801e1b4436680370c9e1bb4394867f00763394669803d19e500ee01d843d26b500ee00086d5001e1b4436680370c9e1ca433f808900b60e6401d86ed075e37246eb8d95007b18d409f403b807a010401d8d311df2343201bd35b09c6139c00084b10e561ca435b82d1081d003e21b935a80130b4c2074001801201249ad843d0002374c6c28e0480031ca435b843d086e139c1ab86ed0de201542a0851f215a04ac03a80011b8e372402083cb094e476a000c001094e003c01b8de8801f129c0f9800e8003018c6fe8ded26fe07cc974889b000201ca02ac43d086e052c0bc81851aba371c6e48d471a52129c290805481131ca435b4075866a4cac0ca4009a6b600241e3817309c60f1c06e872b0de21ca437982170c220242004d35b01124d6c39480750d6e0024716407580ea4d6c39486b70012356203ad35b00ea148439484370d6e384c004c009107501d69ad80490e5201d40a5808d00164d94048c83b0d6d023621b843d1bbe20c46ee40758dda1bc42a0404999de01d466481f126b61bb4378808d0a82052c21b843d19ca338c29084a7009220948bc903b198a05fc0c283c6811b01d49ad8089886e42b203accef26b61bb437887290112150428f853119ca01a425384e7087a1adc6798ce3001201240ca882919be07cc03a408982f2336c7428088811721fc9ba40898de6004437786ed00ee010a043c701074e4702042c5f10bee32d2041c1df03b501fe28e815080271a2c35e844300261a2c61786b7201e1b841bf828880271a2c385837f0512004c145407d8e0a1d1203dc16301f501e65178900806300c42a587170e7e10ac005873b00f22cfc02983a113d600c4638807b0e361be46548c19248a426423c8835052236f4088407980621cfc215800b0e76151c01f871b010a03ec03e8665150a1b7c57140318e7e10ac005873b006201e463c40318106002c215807f0e761c6c37d825b010a2e0401882391edd02161b2850a8107002c215807f0e761c6c37d8b2f010600945c04083847600c203fc70f0e7601e463e407d82061b0203dc73b00f600945b3407b8e761cfc04e870f180a10ac005873b0e3600c437c82391ede302203cc6fb0e35003e007831480eb003c3bf4073801e4a7a037c00f1a71016600791ec80af12fc2e6404d804a00d61b58004806713642da85c2805701f481440238e7e01ba010d2b91789007652d8bb71596053461f4007804a2e2c00e8bcb000e32742a885670ab64aec637401d804a2e2c0038c9d00160a942ad85510ace2fec6268c6f1fae29ea003c007004a2e2a003c00700422cdc00e8053004612d445682248047195c32a85ad192d008639f8223191d0076005835b179500361bf8004800f324c39f870f191d000600080790066129c2d384a3004210dc015836b094e169c2518021086e00ac0bc8023056600d40038673001a007496c814107850076159801d01e603d402c804d0dd500360bc8056800f129c2d384970946008421b802b02f2001c36d833b0a66) (ReplayFast.packedGroup 6 0x166c608844101d1039600080a501c6166c2f680e508a64c0c07380e98f920152073c37900a903961098043002203941de8d0900a90396685805481c7155c0309231006600ac04280df01560386387801881bf037410985ed019a426c428885510721eac90d81c10ada3bcc6bc905c81bb011c22b81231af210447b640a5800200cc01581f5085a48c4387801909c617b40668599010a02ac84d88511072486c22580a481b715ac2e740078b12001a06cc58b000d035e2e0800681ab069400340d38b2e001a066c591000d032627e8006818f1c8400340bf8e02144a002c025000902f603a8083074e019a034c2e305c201a2035c6bb1bca0b3c9548564809f1c3c01cc0410031005e04c809b006a08ec0354001807200543628001053e3e0c127400f8e7a003a000c6c5007200540278f830d1e005c089840515ba19f430580010b460f8201cc9dd23fa02f4330819f0d1e135470083c300721d4c1f54039807200f40e98bc3260902f67c1868f033e47f499284d50d5e0342007c00f18a90066007801880c3003c03040bb801e0c4a021c00f008502e6007815480db003c0364051801e0142023c00f008d02de007815e815f003c08540ad801e198a055c00f26ad02a6007810c814f003c68040a3801e068204fc00f188502760078bc08137003c5f84099801e2dfa049c00f182502460078bb2811f003c60d408d801e2b1a045c00f154502260078b64810f003c5ad4085801e2dda041c00f177501fe0078b2680f7003c61e4077801e321a03ac00f18c901ce0078be480df003c58a4069801e2eaa033c00f17d101960078ba280c7003c584405f801e2b0a01fc00f15e100d60078b2c8067003c57e402b801e2aca011c00f15a9005600780150046088c6554029a4222002013c36f01fe484200ac8350aae003c00a8c0b169a00942098027003208ec014883500560b9c3f988530fe221dc630823f008a26c461c402b804e009401a8834805320d40078029004a104c5a68027003208ec00a8c0b140a16741068615259e063c0ed83a9255a327c01580b100630dac8f0402b993e08348d080328053003c00a83a3265e018a00ac0250029009e00780230e1e32aa00ac00f004632ac0138aed0e1e0052013c00f004632ac6388bdd08261c8c5a6870f16d6015400c802d008630e411d926f01fe1fc43f9887710a601142ab8c608047003c39e8cc08037003c0144015804e0062007c015001e1c8c01f870f1b064b34345807109aa15749838e4b0056006c3584015802a1c5c01183a0801f003c0118015006225ba011c557007d003e01f8557001e151c01f400f801e1bdc01f805f01c61c6c45687ed0f7608e40128022807f00fc1288066807f1c5c0348fb100ce01943dd8239007e0b8437e8069001e3d743fa873b0e7e22cc38d865706e6039c1f38dd915c50196033806900de00c601888ad0fda0094007873f18e201943dd406f945e01a63878067802a4d2402f80670a96158c39d803f002a2a245eb92bf18f9019e033860d00bd019e02f803f001e019c443866480cf0054689403f802a00fc1314065847201ea02fc717002a0e8201fc70f007d003e012800f06b6017c387921880bf003c1ad8015007f1cec01f400f80160054056800b001d014e21e8c18802b0ffc00a873b00be0ffc01888ad0856002c012806500a612d40524065804a0ffc1b5800518e200c445687ed00162bfc58b8a2b05ce08e44b3405f8e76017c029897280bf0ffc1b5842b006222b44398eeb047226c4956811480b3161c0034057a1fa001a01fc0251731008602f8020807300e4221819e807300fc39282c326420b1c05489df0566330c02b8b5f00ce00e428891df1b22016201cc7210e3e0ef4324809f0fa2118492993dd007100fe9198725007e3a2413f83bf0b62477c6e08c40807f00fc02bcccb00161c84003871f0e46088c1e383bf0ec2033c05480ab0c92172c08e403f807e1f2404f844719b201a4390871f0566330c4ee846124a6125c2248058807f1c9c39087250e3e1c8c15983bd010609e40b58511014602ac661869b23be149466883e900b2128c6674039892e016200cc073074201bc03b83a105fe006401ac563005900665728077003231640828039006a300a00cc03f0032001a01fc07705fe0194016803918062b9402180ff0f021fac8db83a11972064c1d285450e6a469463d401980ee0bfc032802d0072300c572804301fe1e043f587f707420b8c65c89f30e42151463d808700322f5201cc3a10a961c8c63d803f18e22f541d080390dc6013c34185ab0b3a31645728cc700e900fe02b8043004a2e5c01f86e30e460e8402a853d10c21fbc03f8ae518e20dbc5ea407f8742015c0218c7b007e1c8c65c80551862001c65a860d06ee2f5202bc05724662b9202bc05700cb15641d04057804a2e5c01f86e30e46316408283a1042609cc03f805517aa04dc400403f874200e602b855900ae164401f84f700e627745188b4315ca30c404b8073004a00e45cb80650005015e0398ae518b2015c5a189dd1862025c5b5804300e62b9408085910a96138c63d892310aa1eac0e281c303ea063c2f691e30b4e331c5ea407f802201d65b58a8680cb0194039c02523ee48cc3068b9717aa010c2ab8c59257201be2a58c7a8073048c5728039005a03f45cb806f17aa))) (q (ReplayFast.packedGroup 6 0x240004007a2020002002c01d0001000e384813105c200440818fe50f221fe40b28b030651000600d80071f62002c0008003020600aa000c025000e26d4002836b000e012c0038003004201a40028357004a3ec41be80431c4603143f592d700021fcc429800f002a010400f80190f764b3413c86970422009c01b401f805200ca007c0030e3e1a0c8e1802280070014012838b0005002e01280071369000e4ee800f005a009400080071f6226d4174800b003e000c91e83c3076601e417087bb006a006200fc007000225dc7d882e90016000c6bc80b5016648f400f80c30552261c01d802e805b00040038411001e002c001400f800e00944da80070061002e4bb8f8b012e0ba2003c007000b00140218563001e00e401f8047003200f411c8049001600b401887f10fe63ec443b8853008a012e4ee82e88093003c47a800500860efc4e380cf188201ac3ac400f8072011c0028043003200fc01e823918e22dac03c82e113ba0ba40078fb0808f00140218047009100de00a87f11116199c01b897680934b346c184b301020a2416880530d61011e13084850eb100fe002802a807b009400b89b480770f9c91b4039800a1dec0214037814e0a4408f402d85ce00b4185402180420004065403585fe00a4007c2ff001e00ce1f6830923661fcc429804480630bfc007c00f0061001e1be80068063028403a4029936a08ec01440278bee02da010c0270d0a0082017c3ed003100b602f810500cd008600087570042009a015d2330085009e01c8037007201c40129233005a010c0008039019600ac00c868304c2009c02e80b7005e0fb4174402f82060372015c04f005300044bb40218042012a013c0491f61008e069803c802f158c003c031004a158402180110066088c0158023110200544d88055000e0e8c0268017019a00d41e181f5004e00bc0c780290075009e01f80270762063c06c40358ac2010c111888100aa001c0268015002200c406287eb0fe64b5c4298557017a3ea42a58040802f00c42b082230056008c4d880430022220400a8055000e005c06287f310a61fac96b87f500d2143405e85450172010427986cb0be6038200bc3a3078607d401d83a30062200401387f1031e222c1ce828d0e1e00642f992831fba1ccc03d400780aa26c42b0802b0046088c02180110062001c01a804d002e1fac3f987f70f520f0c0fa81c5007e0b847bd80510a8a46bc05d40358ac2010c026800700aa158444089b1002a00ac0118025044600cc021801100621c3c00c803b10020b843f887eb11161fdc7bd855702463eb4023823b0a9600d2023c70f003217445d880ad0e62138c1bd82f91f5500ee3878019012201b45628060800f01542b088811362005401580230446010c0038c710076155c0668561110200540198043004a00141d883bd00b217b406485408077004401880170fd61fd43fb803b00f6024417087031ef61c3c04780190a8a17cc314809280771fc4445844b0e1e00641bd86970ca5005e1b7830b0e1e01b2003c0550ac2010c0088031000e005c002888906d61fbc062400780aa26c4440802b004600941118561006600c4066800700de00bc29b8129000500be066805701b2011c01784110bd9001e0638015008600443c082e3074a145c3f5818f015e0a4496b8057000e01fc0648e23026a010200bc055136200ac0118561008600440188017007601ca00bc0550ac2220400a822300860044018844b0e1e001400c836b0be60dec52480c500d2029c3f580bf0e6246dc00b40558ac226c40158033004a029404a403f80c6025c048402b8066138c67d4023844600942b08043002200c4045802b007e023444080150e1e006411d8bb107da155c011403f8ac200fc00a871f0d0e166c01e403f8ac2009401582230116010c008803f00be1c8c02a403f807e03b407040338ac200044d880b106d61584021801100621c3c00c803311020054032823b1762016c04883ed00c3155c041405b8062158438780190066010c008806500b61fac3fb8881002a01841708f7b0746469a032c56101620dac02180110066220400a80610062018c17088010fd61fdc7bd83a3193e206c1e14061806615843878019136202c41b5803100c2035c04e808f006a0b84448855707da027a030c5610e1e00642f98033136202c41b585a70a96027405c808f05c2112c1c385570145010604e803500ee030404d40178e1e00642f98661004a010c00880171fba167c2a280a88067158401280330a960262019c56100860094058836b010e220400a806500661c3c00c801100c206fc020808880c302c41b5851f028e15840218025010e04c44d880ab0b4e00c40158061198e021434f800311963b22062c069060902c62b080de80df01bc04b807281430194082803e8063009401885570ac2158c22b403181fa1e7c0688c9f0f3200c405085b50ca500c607e879f044608342ce81d901a20f1c64f92fd00aa02c406280310e1e010406a80190a9a036a068c20d0b3a17b407e879f044613648bb919309ae13a43cc8c9f01a20b3c14240df800a010a06ec05b11ba041a055c70f0032155c05540958aae0004030923100ca0254019802b010a1cd438780190156037406f82130f963bca04ac4e30002029407180e5012a166c3468c110882039c3b0803c81cf) (q (ReplayFast.packedGroup 2 0xdfc0008567002e001c0018143042e46b2001c001123615847fc8567201e002438e850b0dba4d840018005027a0034007800b05ed003e00d8152801b0004009836080170004005918d0be2212c03e80f909a6032a001c00b0036003460e8a59176a000c60a400d800a1cf4528400b800200942b3800c8013) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41359 : (runProg 6 (evenMask 217) (s41359,get4 s41359 0) p41359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h8 h23 h64 h79 h84 h94 h96 h100 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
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
  have good : Claims4 f s41359 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7277,(R u1 Z4 1)⟩,⟨(R (R Z783 u8 8) u32 32),(R Z4708 u127 127),(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨(R u100 Z1750 100),Z5573,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2541 121),Z6608,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3797,(R Z7512 u88 88),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4885,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1960,(R Z5810 u127 127),Z1960,Z1960⟩,⟨Z2771,Z6823,Z2771,Z2771⟩⟩,⟨⟨Z453,Z4088,(R Z7718 u88 88),Z453⟩,⟨Z1302,Z5213,Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z6052,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),Z6959,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z586,Z4390,Z586,Z586⟩,⟨(R u96 Z1439 96),(R Z5389 u127 127),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2334,Z6328,Z2334,Z2334⟩,⟨Z3412,Z7097,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3644,Z7326,(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z4768,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1793 100),Z5730,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2607 u116 116),(R Z6668 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z284,Z3837,Z7568,Z284⟩,⟨Z1054,Z4932,Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z5839,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2849 u23 23) u56 56),Z6873,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩⟩,⟨⟨Z488,Z4220,Z7762,Z488⟩,⟨Z1349,Z5266,Z1349,Z1349⟩,⟨Z2207,Z6112,Z2207,Z2207⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6986 u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z631,Z4536,Z631,Z631⟩,⟨Z1499,(R Z5414 u127 127),Z1499,Z1499⟩,⟨(R u126 Z2393 126),Z6424,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z7131,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,Z7387,(R u1 Z39 1)⟩,⟨(R Z888 u20 20),Z4811,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5754,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2656,Z6725,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),Z3975,Z7606,(R u71 Z319 71)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4971,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2024,(R Z5871 u127 127),Z2024,Z2024⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4275,Z7834,(R Z540 u79 79)⟩,⟨Z1381,Z5299,Z1381,Z1381⟩,⟨Z2235,Z6176,Z2235,Z2235⟩,⟨Z3317,(R Z7025 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4591,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5479,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2428,(R Z6496 u88 88),Z2428,Z2428⟩,⟨Z3501,Z7162,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3737,Z7474,Z87⟩,⟨(R (R Z938 u20 20) u23 23),Z4863,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1921,Z5784,Z1921,Z1921⟩,⟨Z2719,Z6773,Z2719,Z2719⟩⟩,⟨⟨Z387,Z4027,(R Z7650 u116 116),Z387⟩,⟨(R u57 Z1239 57),Z5040,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2072 120),Z5996,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2959 121),Z6926,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z567,Z4331,Z567,Z567⟩,⟨(R (R Z1415 u20 20) u32 32),Z5333,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6244,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3353,Z7061,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),Z4666,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z5508 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2487 108),Z6546,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3546,Z7217,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3596,Z7282,(R u1 Z10 1)⟩,⟨(R u96 Z798 96),(R Z4719 u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1755,(R Z5580 u127 127),Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z6630,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,Z7524,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z4893 u127 127),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1968,Z5817,Z1968,Z1968⟩,⟨(R u126 Z2807 126),Z6842,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z462,Z4100,Z7735,Z462⟩,⟨(R (R Z1313 u30 30) u58 58),Z5220,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2136,Z6064,Z2136,Z2136⟩,⟨(R u57 Z3034 57),(R Z6969 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 Z590 108),Z4399,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5395,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2344,(R Z6360 u88 88),Z2344,Z2344⟩,⟨Z3425,(R Z7105 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z7334,(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4782,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1799 100),Z5734,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2612 u116 116),Z6686,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z290,Z3854,(R Z7578 u88 88),Z290⟩,⟨Z1070,Z4941,Z1070,Z1070⟩,⟨(R u7 Z1996 7),(R Z5846 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2854 120),Z6887,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z492,Z4236,Z7777,Z492⟩,⟨Z1364,(R Z5276 u127 127),Z1364,Z1364⟩,⟨(R u108 Z2216 108),(R Z6126 u88 88),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3204 126),Z6995,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z646 u79 79),Z4548,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1569,Z5427,Z1569,Z1569⟩,⟨Z2402,Z6440,Z2402,Z2402⟩,⟨Z3456,Z7139,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,Z7413,(R u1 Z43 1)⟩,⟨Z897,Z4822,Z897,Z897⟩,⟨Z1874,Z5762,Z1874,Z1874⟩,⟨(R Z2660 u116 116),Z6741,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3991,Z7618,(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5011 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z5962,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨(R u57 Z2947 57),Z6909,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4284,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1387,Z5305,Z1387,Z1387⟩,⟨(R u108 Z2271 108),(R Z6192 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3321,Z7038,Z3321,Z3321⟩⟩,⟨⟨Z680,Z4623,Z680,Z680⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6506 u88 88),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3517,Z7175,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,Z7489,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z4868,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,Z5790,Z1925,Z1925⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6795 u88 88),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4044,Z7667,(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),Z5049,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2076 120),Z6006,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2963 121),Z6934,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z574,Z4343,Z574,Z574⟩,⟨Z1423,Z5366,Z1423,Z1423⟩,⟨(R u108 Z2291 108),Z6260,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3372,Z7070,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R Z4671 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1717,Z5549,Z1717,Z1717⟩,⟨Z2495,Z6570,Z2495,Z2495⟩,⟨Z3551,Z7232,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R Z7296 u88 88),(R u1 Z15 1)⟩,⟨Z802,(R Z4732 u127 127),Z802,Z802⟩,⟨Z1777,Z5710,Z1777,Z1777⟩,⟨Z2563,Z6644,Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3818,Z7533,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R Z4900 u127 127),Z1032,Z1032⟩,⟨Z1973,Z5826,Z1973,Z1973⟩,⟨(R u126 Z2815 126),Z6856,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z473,(R Z4119 u127 127),Z7748,Z473⟩,⟨(R Z1336 u94 94),Z5230,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6076,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6974,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z602,Z4415,Z602,Z602⟩,⟨Z1484,Z5399,Z1484,Z1484⟩,⟨(R u126 Z2377 126),Z6392,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,Z7110,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,Z7356,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4794,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1845 100),Z5741,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2620,Z6708,Z2620,Z2620⟩⟩,⟨⟨Z296,Z3862,Z7589,Z296⟩,⟨Z1075,Z4947,Z1075,Z1075⟩,⟨(R u71 Z2012 71),Z5855,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2877 u127 127),Z6891,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z503,Z4248,Z7797,Z503⟩,⟨Z1370,Z5285,Z1370,Z1370⟩,⟨(R u108 Z2224 108),Z6138,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u64 Z3219 64),Z7003,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4563,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1579 u23 23),Z5458,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2409,Z6466,Z2409,Z2409⟩,⟨Z3471,Z7149,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,Z7428,(R u65 Z63 65)⟩,⟨(R u84 Z903 84),Z4852,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1894,Z5769,Z1894,Z1894⟩,⟨(R Z2664 u116 116),Z6751,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4007,(R Z7634 u88 88),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1174 71),Z5016,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2057 100),Z5976,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2951 121),Z6917,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z549,Z4292,Z549,Z549⟩,⟨Z1391,(R Z5312 u127 127),Z1391,Z1391⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6210,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3326,Z7044,Z3326,Z3326⟩⟩,⟨⟨Z691,Z4644,Z691,Z691⟩,⟨Z1680,Z5492,Z1680,Z1680⟩,⟨Z2454,(R Z6516 u88 88),Z2454,Z2454⟩,⟨Z3524,Z7188,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,Z7498,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z4874,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5796,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2749,Z6808,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z424 65),Z4060,(R Z7676 u116 116),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R Z5056 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),Z6020,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6940,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z578,Z4355,Z578,Z578⟩,⟨(R u84 Z1428 84),Z5375,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6272,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,Z7076,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),Z4687,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u36 36),Z5557,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),Z6578,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7251,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7309 u88 88),(R u65 Z19 65)⟩,⟨Z811,Z4746,Z811,Z811⟩,⟨(R Z1788 u36 36),Z5719,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6654,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z268 u8 8),Z3825,Z7552,(R Z268 u8 8)⟩,⟨(R Z1047 u23 23),Z4926,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1981 7),Z5833,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,Z6866,Z2836,Z2836⟩⟩,⟨⟨Z483,Z4196,Z7754,Z483⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨(R u108 Z2175 108),Z6092,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 Z3089 64),Z6979,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨(R Z1495 u94 94),(R Z5407 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2386 126),Z6410,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R Z7119 u88 88),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z7378,Z35⟩,⟨Z864,Z4802,Z864,Z864⟩,⟨(R u100 Z1851 100),Z5748,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2639,Z6718,Z2639,Z2639⟩⟩,⟨⟨(R u7 Z310 7),Z3875,Z7594,(R u7 Z310 7)⟩,⟨Z1082,Z4957,Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z5862 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),Z6895,(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩⟩,⟨⟨Z518,Z4256,(R Z7821 u116 116),Z518⟩,⟨Z1376,Z5292,Z1376,Z1376⟩,⟨Z2230,Z6152,Z2230,Z2230⟩,⟨(R Z3237 u61 61),Z7017,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z657,Z4584,Z657,Z657⟩,⟨Z1590,Z5466,Z1590,Z1590⟩,⟨Z2415,Z6476,Z2415,Z2415⟩,⟨Z3489,Z7153,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z7455,(R u65 Z68 65)⟩,⟨Z909,(R Z4858 u127 127),Z909,Z909⟩,⟨Z1908,Z5777,Z1908,Z1908⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6761,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4015,(R Z7642 u88 88),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),Z5027,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R u100 Z2067 100),(R Z5988 u88 88),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2955 121),(R Z6921 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z557,(R Z4311 u127 127),Z557,Z557⟩,⟨Z1397,Z5323,Z1397,Z1397⟩,⟨(R u108 Z2281 108),(R Z6226 u116 116),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3337,Z7054,Z3337,Z3337⟩⟩,⟨⟨(R Z701 u94 94),Z4652,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1695 65),Z5501,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2476 u44 44) u46 46),(R (R Z6528 u88 88) u116 116),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3531,Z7203,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3782,Z7505,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u84 Z998 84),Z4881,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1953,(R Z5801 u127 127),Z1953,Z1953⟩,⟨Z2766,Z6815,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z431 65),Z4080,(R (R Z7695 u88 88) u116 116),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5202,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z6032,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z6950,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4367 u127 127),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1434 84),(R Z5381 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2323,Z6292,Z2323,Z2323⟩,⟨Z3385,Z7087,Z3385,Z3385⟩⟩,⟨⟨Z771,Z4696,Z771,Z771⟩,⟨(R u100 Z1740 100),Z5564,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2521 57),(R Z6594 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3574,Z7267,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7278,(R u1 Z5 1)⟩,⟨(R (R Z784 u8 8) u32 32),Z4715,(R (R Z784 u8 8) u32 32),(R (R Z784 u8 8) u32 32)⟩,⟨(R u100 Z1752 100),Z5575,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2542 121),Z6612,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z194,Z3799,(R Z7513 u88 88),Z194⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z4887,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1963,Z5812,Z1963,Z1963⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6826,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z456,Z4092,(R Z7720 u88 88),Z456⟩,⟨(R (R Z1310 u30 30) u58 58),Z5214,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6054,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),Z6961,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u108 Z587 108),Z4391,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1447,Z5390,Z1447,Z1447⟩,⟨Z2336,Z6340,Z2336,Z2336⟩,⟨Z3413,Z7101,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3645,Z7327,(R u65 Z24 65)⟩,⟨(R u1 Z827 1),Z4773,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1794 100),(R Z5731 u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2608 u116 116),Z6672,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z287,Z3839,Z7570,Z287⟩,⟨Z1058,Z4935,Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2850 u23 23) u56 56),Z6884,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩⟩,⟨⟨Z489,Z4224,(R Z7766 u116 116),Z489⟩,⟨Z1350,(R Z5267 u127 127),Z1350,Z1350⟩,⟨(R Z2210 u44 44),Z6120,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6989 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z632,Z4539,Z632,Z632⟩,⟨Z1553,(R Z5417 u127 127),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6426,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,Z7132,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R Z7390 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z4812 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5759,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2657,Z6726,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),Z3976,Z7607,(R u71 Z321 71)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4977,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2030,Z5956,Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6901,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4276,(R Z7835 u116 116),(R Z541 u79 79)⟩,⟨Z1384,Z5301,Z1384,Z1384⟩,⟨Z2241,Z6184,Z2241,Z2241⟩,⟨Z3318,Z7026,Z3318,Z3318⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4595,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R Z5480 u127 127),(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128)⟩,⟨Z2429,(R Z6498 u88 88),Z2429,Z2429⟩,⟨Z3503,(R Z7165 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,Z7476,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z940 u20 20) u23 23),Z4864,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1922,(R Z5785 u127 127),Z1922,Z1922⟩,⟨Z2735,Z6779,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z389 1),Z4028,Z7654,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5041 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z5998,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u121 Z2960 121),(R Z6930 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z568 u44 44),Z4335,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R (R Z1416 u20 20) u32 32),Z5336,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6248,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3355,Z7062,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),Z4667,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5534,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2489,Z6548,Z2489,Z2489⟩,⟨Z3547,Z7221,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3608,Z7293,(R u1 Z12 1)⟩,⟨Z799,(R Z4720 u127 127),Z799,Z799⟩,⟨Z1758,Z5582,Z1758,Z1758⟩,⟨(R u121 Z2550 121),Z6632,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,Z7525,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z4896,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z1969,Z5818,Z1969,Z1969⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6849,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z464,Z4108,Z7743,Z464⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5221 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6068,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6970,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 Z591 108),Z4404,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5396 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2345,Z6368,Z2345,Z2345⟩,⟨Z3427,(R Z7107 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,Z7337,(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z4783 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z5736,Z1805,Z1805⟩,⟨Z2613,Z6688,Z2613,Z2613⟩⟩,⟨⟨Z293,Z3858,(R Z7581 u88 88),Z293⟩,⟨Z1072,Z4943,Z1072,Z1072⟩,⟨(R u7 Z1997 7),Z5848,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2855 120),Z6888,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z493,Z4239,Z7782,Z493⟩,⟨Z1365,Z5278,Z1365,Z1365⟩,⟨(R u108 Z2219 108),(R Z6128 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3205 126),Z6998,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4552 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1574 u23 23) u32 32),Z5429,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2403,Z6448,Z2403,Z2403⟩,⟨Z3458,Z7140,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,Z7417,(R u1 Z44 1)⟩,⟨Z899,Z4824,Z899,Z899⟩,⟨Z1879,Z5766,Z1879,Z1879⟩,⟨(R Z2661 u116 116),Z6742,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3992,Z7620,(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),Z5013,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2054 u8 8) u56 56),Z5964,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6910,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z546,Z4287,Z546,Z546⟩,⟨Z1388,(R Z5306 u127 127),Z1388,Z1388⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6196,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3322,Z7040,Z3322,Z3322⟩⟩,⟨⟨Z682,Z4624,Z682,Z682⟩,⟨(R u1 Z1663 1),(R Z5487 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6508 u88 88),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3519,Z7176,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,Z7491,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),Z4869,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,Z5791,Z1928,Z1928⟩,⟨(R (R Z2744 u54 54) u61 61),Z6800,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4047 u127 127),Z7668,(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R Z5050 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R u121 Z2964 121),Z6937,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z575,Z4344,Z575,Z575⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5368,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2295,Z6264,Z2295,Z2295⟩,⟨Z3373,Z7073,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R Z4672 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,(R Z5550 u127 127),Z1720,Z1720⟩,⟨(R u108 Z2498 108),Z6572,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3563,Z7235,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,Z7300,(R u1 Z16 1)⟩,⟨(R u96 Z803 96),Z4734,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1779,Z5715,Z1779,Z1779⟩,⟨Z2576,(R Z6646 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3821,Z7541,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,(R Z4903 u127 127),Z1041,Z1041⟩,⟨Z1974,(R Z5827 u127 127),Z1974,Z1974⟩,⟨(R u126 Z2816 126),Z6857,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z478,(R Z4120 u127 127),Z7749,Z478⟩,⟨(R Z1337 u94 94),Z5231,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 Z2164 108),Z6078,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z3059 121),Z6975,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,Z4416,Z609,Z609⟩,⟨Z1485,Z5401,Z1485,Z1485⟩,⟨(R u126 Z2380 126),Z6404,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3434,Z7111,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,Z7364,(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4795,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5742 u127 127),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2622,Z6713,Z2622,Z2622⟩⟩,⟨⟨Z297,Z3864,Z7590,Z297⟩,⟨Z1076,Z4950,Z1076,Z1076⟩,⟨(R u71 Z2013 71),(R Z5856 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2907 120),Z6892,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z514,(R Z4251 u127 127),Z7803,Z514⟩,⟨Z1372,Z5286,Z1372,Z1372⟩,⟨(R u108 Z2225 108),Z6144,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u64 Z3220 64),Z7009,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z652,Z4564,Z652,Z652⟩,⟨(R u96 Z1580 96),Z5462,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2411,Z6468,Z2411,Z2411⟩,⟨Z3472,(R Z7150 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R Z7437 u88 88),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z4853,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1897,Z5770,Z1897,Z1897⟩,⟨Z2665,Z6752,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z361 71),Z4008,(R Z7636 u88 88),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5017,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2061 100),Z5978,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2952 121),Z6918,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z551,Z4299,Z551,Z551⟩,⟨Z1392,Z5318,Z1392,Z1392⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6212,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3328,Z7047,Z3328,Z3328⟩⟩,⟨⟨Z693,(R Z4645 u127 127),Z693,Z693⟩,⟨(R u65 Z1689 65),(R Z5493 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,(R Z6522 u88 88),Z2463,Z2463⟩,⟨Z3525,Z7189,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3776,(R Z7501 u88 88),Z141⟩,⟨Z958,(R Z4875 u127 127),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),Z5797,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2757,Z6809,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z427 65),Z4063,Z7677,(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z5197,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),(R Z6022 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6943,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4356,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5376,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6276,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,Z7077,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),Z4688,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1736 u36 36),Z5559,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2512 57),Z6580,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,(R Z7255 u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7314,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4747,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1789 u36 36),Z5723,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6656,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R Z269 u8 8),Z3830,Z7554,(R Z269 u8 8)⟩,⟨(R Z1049 u23 23),Z4927,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1984 7),(R Z5834 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2842,Z6868,Z2842,Z2842⟩⟩,⟨⟨Z484,Z4200,Z7756,Z484⟩,⟨Z1343,Z5260,Z1343,Z1343⟩,⟨(R u108 Z2177 108),Z6100,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6980 u116 116),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z620,Z4528,Z620,Z620⟩,⟨(R Z1496 u94 94),Z5410,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2388 126),Z6412,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R Z7120 u88 88),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,Z7383,(R u1 Z36 1)⟩,⟨Z882,Z4806,Z882,Z882⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5749 u127 127),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2651,Z6719,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),Z3880,(R Z7595 u116 116),(R u7 Z315 7)⟩,⟨Z1088,Z4959,Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5864,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),Z6896,(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z519,Z4260,Z7822,Z519⟩,⟨Z1377,Z5294,Z1377,Z1377⟩,⟨Z2232,Z6160,Z2232,Z2232⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7020 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z663,(R Z4587 u127 127),Z663,Z663⟩,⟨(R (R Z1605 u79 79) u127 127),Z5471,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2418,Z6484,Z2418,Z2418⟩,⟨Z3491,Z7158,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z7462,(R u65 Z69 65)⟩,⟨Z910,Z4860,Z910,Z910⟩,⟨Z1914,(R Z5778 u127 127),Z1914,Z1914⟩,⟨(R (R Z2690 u20 20) u36 36),Z6766,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z367 71),Z4019,Z7645,(R u71 Z367 71)⟩,⟨(R (R (R (R Z1206 u8 8) u23 23) u32 32) u56 56),Z5034,(R (R (R (R Z1206 u8 8) u23 23) u32 32) u56 56),(R (R (R (R Z1206 u8 8) u23 23) u32 32) u56 56)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z5990,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u121 Z2956 121),Z6922,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z558,(R Z4312 u127 127),Z558,Z558⟩,⟨Z1398,Z5325,Z1398,Z1398⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6232,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3341,Z7055,Z3341,Z3341⟩⟩,⟨⟨(R Z702 u94 94),Z4655,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5502 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2481 108),Z6536,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3533,Z7208,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3783,Z7506,(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R u84 Z999 84),(R Z4882 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1954,Z5805,Z1954,Z1954⟩,⟨Z2767,Z6817,Z2767,Z2767⟩⟩,⟨⟨Z436,Z4083,(R Z7699 u88 88),Z436⟩,⟨(R u121 Z1280 121),Z5203,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z6036,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z6953,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z583,Z4383,Z583,Z583⟩,⟨Z1436,Z5382,Z1436,Z1436⟩,⟨Z2325,Z6304,Z2325,Z2325⟩,⟨Z3386,Z7089,Z3386,Z3386⟩⟩,⟨⟨(R (R Z779 u8 8) u32 32),Z4703,(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨(R u100 Z1741 100),(R Z5565 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2522 57),(R Z6596 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3575,Z7272,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,Z7280,(R u1 Z6 1)⟩,⟨Z795,Z4716,Z795,Z795⟩,⟨(R u100 Z1753 100),(R Z5576 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2544 121),Z6618,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3800,(R Z7516 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z4888 u127 127),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1965,(R Z5813 u127 127),Z1965,Z1965⟩,⟨(R u126 Z2803 126),(R Z6833 u88 88),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z459,Z4095,(R (R Z7721 u88 88) u116 116),Z459⟩,⟨(R (R Z1311 u30 30) u58 58),Z5215,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6056,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),Z6964,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 Z588 108),Z4392,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1461,Z5391,Z1461,Z1461⟩,⟨Z2339,Z6348,Z2339,Z2339⟩,⟨Z3422,Z7102,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R Z7332 u88 88),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4774,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1796 100),Z5732,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2610 u116 116),Z6680,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z288,Z3840,Z7571,Z288⟩,⟨Z1060,(R Z4936 u127 127),Z1060,Z1060⟩,⟨(R u7 Z1993 7),(R Z5842 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2851 u23 23),Z6885,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨Z490,Z4227,(R Z7768 u116 116),Z490⟩,⟨Z1358,Z5270,Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z6122,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3197 126),(R (R Z6990 u88 88) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z635,Z4540,Z635,Z635⟩,⟨Z1565,Z5423,Z1565,Z1565⟩,⟨Z2396,Z6428,Z2396,Z2396⟩,⟨Z3452,(R Z7135 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,Z7403,(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z4818,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5760 u127 127),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2658,Z6732,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),Z3984,Z7612,(R u71 Z322 71)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5005,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R (R Z2051 u36 36) u56 56),Z5958,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨(R u57 Z2945 57),Z6905,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z543,Z4279,Z7836,Z543⟩,⟨Z1385,(R Z5302 u127 127),Z1385,Z1385⟩,⟨(R u108 Z2269 108),Z6188,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3319,(R Z7036 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4603,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z5481,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨Z2438,(R Z6500 u88 88),Z2438,Z2438⟩,⟨Z3505,Z7173,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,Z7478,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z942 u20 20) u23 23),Z4866,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1923,(R Z5788 u127 127),Z1923,Z1923⟩,⟨(R (R Z2740 u54 54) u61 61),Z6787,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4036,Z7660,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5045,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2074 100),Z6002,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2961 121),Z6931,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z569 u44 44),Z4339,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R u96 Z1421 96),Z5338,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u108 Z2287 108),(R Z6252 u88 88),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3357,Z7063,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),Z4668,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z5540,Z1706,Z1706⟩,⟨(R u108 Z2491 108),Z6552,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3548,(R Z7227 u88 88),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,Z7294,(R u1 Z13 1)⟩,⟨(R u96 Z800 96),(R Z4730 u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1763,(R Z5583 u127 127),Z1763,Z1763⟩,⟨Z2556,Z6634,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3808,Z7526,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z4897 u127 127),Z1023,Z1023⟩,⟨Z1971,Z5821,Z1971,Z1971⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6850,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z469,Z4115,Z7745,Z469⟩,⟨Z1322,Z5224,Z1322,Z1322⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6070,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z6971 u88 88),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u108 Z592 108),Z4406,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5397,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2346,Z6380,Z2346,Z2346⟩,⟨Z3428,Z7108,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R Z7347 u88 88),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4792,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,(R Z5737 u127 127),Z1808,Z1808⟩,⟨Z2616,(R Z6702 u116 116),Z2616,Z2616⟩⟩,⟨⟨Z294,Z3859,(R Z7582 u88 88),Z294⟩,⟨Z1073,Z4945,Z1073,Z1073⟩,⟨(R u71 Z2007 71),(R Z5849 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2857 120),Z6889,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z496,Z4240,Z7784,Z496⟩,⟨Z1368,Z5283,Z1368,Z1368⟩,⟨(R u108 Z2220 108),Z6132,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3207 126),(R Z6999 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z649 u79 79),Z4555,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1577 u23 23) u32 32),Z5456,(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2404,(R Z6452 u88 88),Z2404,Z2404⟩,⟨Z3469,Z7142,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7418,(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R Z4825 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1885,(R Z5767 u127 127),Z1885,Z1885⟩,⟨(R Z2662 u116 116),Z6748,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3995,Z7622,(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z5014,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),Z5968,(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2949 121),Z6911,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z547,Z4288,Z547,Z547⟩,⟨Z1389,Z5308,Z1389,Z1389⟩,⟨(R u108 Z2274 108),Z6200,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3324,Z7041,Z3324,Z3324⟩⟩,⟨⟨Z683,Z4636,Z683,Z683⟩,⟨(R u1 Z1666 1),Z5488,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6510 u88 88),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3521,Z7178,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3760,Z7495,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),Z4870,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,Z5794,Z1931,Z1931⟩,⟨Z2746,Z6803,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z421 65),Z4056,Z7673,(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z5052,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z6012,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6938,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4348,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u96 Z1426 96),Z5371,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2310,Z6268,Z2310,Z2310⟩,⟨Z3375,Z7074,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),Z4679,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z5551,Z1729,Z1729⟩,⟨(R Z2504 u128 128),Z6574,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3564,(R Z7241 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,Z7301,(R u1 Z17 1)⟩,⟨(R u96 Z804 96),Z4736,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1782,(R Z5716 u127 127),Z1782,Z1782⟩,⟨(R (R Z2581 u54 54) u58 58),Z6650,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3823,Z7546,Z247⟩,⟨(R Z1044 u23 23),Z4921,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1976,Z5830,Z1976,Z1976⟩,⟨(R u126 Z2818 126),Z6858,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z479,Z4191,(R Z7752 u116 116),Z479⟩,⟨(R Z1339 u94 94),Z5233,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 Z2166 108),Z6080,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3060 121),Z6976,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z611,(R Z4419 u127 127),Z611,Z611⟩,⟨Z1487,(R Z5402 u127 127),Z1487,Z1487⟩,⟨(R u126 Z2382 126),(R Z6406 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3436,Z7112,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,Z7371,(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4797,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1848 100),Z5745,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2623,Z6714,Z2623,Z2623⟩⟩,⟨⟨Z298,Z3866,Z7591,Z298⟩,⟨Z1077,(R Z4951 u127 127),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z5858,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6893,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z515,(R Z4252 u127 127),Z7818,Z515⟩,⟨Z1373,Z5290,Z1373,Z1373⟩,⟨Z2226,Z6146,Z2226,Z2226⟩,⟨(R u64 Z3221 64),Z7010,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z653,Z4575,Z653,Z653⟩,⟨(R u96 Z1581 96),(R Z5463 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2412,Z6470,Z2412,Z2412⟩,⟨Z3473,Z7151,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R Z7438 u88 88),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),Z4854,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1899,Z5772,Z1899,Z1899⟩,⟨Z2668,Z6756,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z362 71),Z4011,(R Z7637 u88 88),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),Z5019,(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z5980,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R u121 Z2953 121),Z6919,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z552,Z4307,Z552,Z552⟩,⟨Z1393,Z5320,Z1393,Z1393⟩,⟨(R u108 Z2278 108),Z6216,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3331,(R Z7051 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z696,(R Z4648 u127 127),Z696,Z696⟩,⟨(R u65 Z1692 65),Z5497,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2464 64),(R Z6524 u88 88),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3527,Z7190,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3778,Z7502,(R (R Z162 u8 8) u20 20)⟩,⟨Z961,Z4876,Z961,Z961⟩,⟨(R (R Z1949 u46 46) u54 54),Z5798,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2758,Z6811,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z428 65),Z4064,(R Z7690 u88 88),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5198,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),(R Z6024 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6947,Z3018,Z3018⟩⟩,⟨⟨Z580,Z4363,Z580,Z580⟩,⟨(R u96 Z1432 96),Z5377,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6284,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,Z7083,Z3382,Z3382⟩⟩,⟨⟨Z758,(R Z4691 u127 127),Z758,Z758⟩,⟨(R Z1738 u36 36),Z5560,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2516 57),Z6584,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3570,Z7259,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7320,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4749,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u36 36),(R Z5724 u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2596,Z6664,Z2596,Z2596⟩⟩,⟨⟨(R Z270 u8 8),Z3833,(R Z7559 u116 116),(R Z270 u8 8)⟩,⟨Z1051,Z4928,Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z5837 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2846 u56 56),Z6869,(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨Z485,Z4211,(R Z7757 u116 116),Z485⟩,⟨Z1346,Z5261,Z1346,Z1346⟩,⟨Z2187,Z6104,Z2187,Z2187⟩,⟨(R (R Z3119 u116 116) u128 128),Z6981,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z621,Z4531,Z621,Z621⟩,⟨(R Z1497 u94 94),(R Z5411 u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2390 126),Z6414,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,(R Z7122 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3679,Z7385,(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z4807,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5752 u127 127),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2652,(R Z6720 u88 88),Z2652,Z2652⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z3881,Z7596,(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4964,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5865 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),Z6898,(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z529,Z4271,Z7826,Z529⟩,⟨Z1378,Z5296,Z1378,Z1378⟩,⟨Z2233,Z6168,Z2233,Z2233⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7021,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4588 u127 127),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u96 Z1638 96),(R Z5472 u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2420,(R Z6488 u116 116),Z2420,Z2420⟩,⟨Z3498,Z7160,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7465,(R u65 Z70 65)⟩,⟨Z915,Z4861,Z915,Z915⟩,⟨Z1919,Z5781,Z1919,Z1919⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z6767,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z369 71),Z4020,Z7646,(R u71 Z369 71)⟩,⟨(R (R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32) u56 56),Z5036,(R (R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32) u56 56),(R (R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32) u56 56)⟩,⟨(R u100 Z2069 100),Z5992,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2957 121),Z6923,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z560,Z4316,Z560,Z560⟩,⟨Z1404,(R Z5326 u127 127),Z1404,Z1404⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6236,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩,⟨⟨(R Z703 u94 94),Z4659,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1700 65),Z5504,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,Z6538,Z2484,Z2484⟩,⟨Z3534,Z7209,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3789,(R Z7510 u116 116),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1004 84),Z4883,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,(R Z5806 u127 127),Z1957,Z1957⟩,⟨Z2769,(R Z6818 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z440,Z4084,(R Z7706 u88 88),Z440⟩,⟨Z1282,Z5206,Z1282,Z1282⟩,⟨(R u121 Z2121 121),Z6040,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),Z6956,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z584,Z4384,Z584,Z584⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5383,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2330,Z6316,Z2330,Z2330⟩,⟨Z3388,(R Z7093 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z780 u8 8),Z4704,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1746,Z5570,Z1746,Z1746⟩,⟨(R u121 Z2535 121),Z6602,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3583,Z7273,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R Z7281 u116 116),(R u1 Z7 1)⟩,⟨(R u96 Z796 96),(R Z4718 u127 127),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1754 100),Z5579,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2547 121),Z6620,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,(R (R Z7520 u88 88) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4892,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1966,(R Z5816 u127 127),Z1966,Z1966⟩,⟨(R u126 Z2806 126),Z6841,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z461,Z4096,(R Z7722 u88 88),Z461⟩,⟨(R Z1312 u58 58),Z5218,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2131,(R Z6060 u88 88),Z2131,Z2131⟩,⟨(R u57 Z3033 57),Z6965,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z589,Z4396,Z589,Z589⟩,⟨Z1464,Z5393,Z1464,Z1464⟩,⟨Z2342,Z6356,Z2342,Z2342⟩,⟨Z3424,Z7104,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,Z7333,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4780,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1797 100),Z5733,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2611,(R Z6682 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z289,Z3841,Z7572,Z289⟩,⟨Z1064,Z4937,Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2852 120),Z6886,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z491,Z4228,Z7776,Z491⟩,⟨Z1363,Z5275,Z1363,Z1363⟩,⟨(R Z2213 u44 44),Z6124,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3198 126),Z6994,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z644,Z4547,Z644,Z644⟩,⟨Z1566,Z5424,Z1566,Z1566⟩,⟨Z2401,Z6432,Z2401,Z2401⟩,⟨Z3454,Z7137,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,Z7405,(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z4819,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,Z5761,Z1871,Z1871⟩,⟨Z2659,Z6735,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),Z3988,Z7613,(R u71 Z325 71)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5010,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R (R Z2052 u8 8) u36 36),Z5960,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u57 Z2946 57),Z6907,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4283,(R Z7840 u116 116),(R Z544 u79 79)⟩,⟨Z1386,Z5303,Z1386,Z1386⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6190 u88 88),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3320,Z7037,Z3320,Z3320⟩⟩,⟨⟨Z679,Z4616,Z679,Z679⟩,⟨(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),Z5482,(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128)⟩,⟨(R Z2449 u79 79),(R Z6502 u88 88),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3506,Z7174,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3741,(R Z7481 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z943 u23 23),(R Z4867 u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1924,Z5789,Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),Z6794,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4041,Z7661,(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z5046 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6004,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u121 Z2962 121),Z6932,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z573,Z4340,Z573,Z573⟩,⟨(R u84 Z1422 84),(R Z5339 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6256,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3359,Z7069,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R Z4670 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5544,Z1712,Z1712⟩,⟨(R u108 Z2493 108),Z6560,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3550,Z7231,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3610,Z7295,(R u1 Z14 1)⟩,⟨(R u96 Z801 96),(R Z4731 u127 127),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1765,(R Z5586 u127 127),Z1765,Z1765⟩,⟨Z2560,Z6636,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3809,(R Z7529 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1028,Z4899,Z1028,Z1028⟩,⟨Z1972,(R Z5822 u127 127),Z1972,Z1972⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6855,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z472,Z4116,(R Z7746 u116 116),Z472⟩,⟨Z1328,Z5227,Z1328,Z1328⟩,⟨(R (R Z2161 u46 46) u58 58),Z6074,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6973,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4408,Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),Z5398,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2347,Z6390,Z2347,Z2347⟩,⟨Z3430,Z7109,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,Z7355,(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4793,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z5738,Z1817,Z1817⟩,⟨Z2619,(R Z6704 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z295,Z3861,Z7588,Z295⟩,⟨Z1074,Z4946,Z1074,Z1074⟩,⟨(R u71 Z2010 71),(R Z5852 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2858 120),(R Z6890 u88 88),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z500,Z4247,(R Z7785 u116 116),Z500⟩,⟨Z1369,(R Z5284 u127 127),Z1369,Z1369⟩,⟨(R u108 Z2222 108),Z6136,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7000,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z650,Z4559,Z650,Z650⟩,⟨(R (R Z1578 u23 23) u32 32),Z5457,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2407,Z6460,Z2407,Z2407⟩,⟨Z3470,Z7145,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,Z7427,(R u65 Z62 65)⟩,⟨(R u84 Z902 84),Z4850,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,Z5768,Z1893,Z1893⟩,⟨(R Z2663 u116 116),Z6750,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3996,(R Z7625 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5015,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),Z5972,(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2950 121),Z6912,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z548,Z4291,Z548,Z548⟩,⟨Z1390,(R Z5309 u127 127),Z1390,Z1390⟩,⟨(R u108 Z2275 108),Z6208,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3325,Z7043,Z3325,Z3325⟩⟩,⟨⟨Z689,Z4643,Z689,Z689⟩,⟨(R u1 Z1672 1),Z5490,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6512 u88 88),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3522,Z7182,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,Z7496,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),Z4871,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,(R Z5795 u127 127),Z1937,Z1937⟩,⟨Z2748,Z6806,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z422 65),Z4059,Z7675,(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5053 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6018,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6939,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z577,Z4352,Z577,Z577⟩,⟨(R u96 Z1427 96),(R Z5372 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2313,Z6270,Z2313,Z2313⟩,⟨Z3376,Z7075,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),Z4686,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u36 36),Z5552,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2507,Z6576,Z2507,Z2507⟩,⟨Z3566,(R Z7242 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3627,Z7308,(R u1 Z18 1)⟩,⟨(R Z806 u79 79),Z4745,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1787 u36 36),Z5718,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6652,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z267,Z3824,Z7547,Z267⟩,⟨(R Z1046 u23 23),Z4922,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1977,(R Z5831 u127 127),Z1977,Z1977⟩,⟨Z2825,Z6863,Z2825,Z2825⟩⟩,⟨⟨Z480,Z4192,Z7753,Z480⟩,⟨(R Z1340 u94 94),(R Z5234 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 Z2173 108),Z6090,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3071,Z6977,Z3071,Z3071⟩⟩,⟨⟨Z615,(R Z4420 u127 127),Z615,Z615⟩,⟨Z1490,Z5406,Z1490,Z1490⟩,⟨(R u126 Z2384 126),(R Z6408 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3439,(R Z7118 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,Z7377,(R u65 Z34 65)⟩,⟨Z859,(R Z4798 u127 127),Z859,Z859⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5746 u127 127),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2632,Z6717,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),Z3868,Z7592,(R u7 Z308 7)⟩,⟨Z1079,Z4956,Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5859 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),Z6894,(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z517,Z4255,Z7820,Z517⟩,⟨Z1375,(R Z5291 u127 127),Z1375,Z1375⟩,⟨Z2228,Z6148,Z2228,Z2228⟩,⟨Z3231,Z7016,Z3231,Z3231⟩⟩,⟨⟨Z654,Z4583,Z654,Z654⟩,⟨(R u96 Z1584 96),Z5465,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2413,Z6472,Z2413,Z2413⟩,⟨Z3475,Z7152,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z7447,(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z4857,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1905,(R Z5773 u127 127),Z1905,Z1905⟩,⟨(R (R Z2687 u36 36) u56 56),Z6758,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4012,(R (R Z7641 u88 88) u116 116),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1204 u20 20) u23 23) u32 32) u56 56),(R Z5020 u127 127),(R (R (R (R Z1204 u20 20) u23 23) u32 32) u56 56),(R (R (R (R Z1204 u20 20) u23 23) u32 32) u56 56)⟩,⟨(R u120 Z2064 120),Z5984,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2954 121),Z6920,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z554,Z4308,Z554,Z554⟩,⟨Z1394,Z5321,Z1394,Z1394⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6224,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3333,Z7053,Z3333,Z3333⟩⟩,⟨⟨(R Z699 u94 94),Z4651,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5498 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2474 64),(R (R Z6526 u88 88) u116 116),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3530,Z7196,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3780,Z7503,(R (R Z163 u8 8) u36 36)⟩,⟨Z969,Z4877,Z969,Z969⟩,⟨Z1951,Z5800,Z1951,Z1951⟩,⟨Z2761,Z6812,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z430 65),Z4068,(R Z7691 u88 88),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5201,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),Z6030,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),Z6949,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 Z581 108),Z4364,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u96 Z1433 96),Z5380,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6288 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,Z7085,Z3384,Z3384⟩⟩,⟨⟨Z765,(R Z4692 u127 127),Z765,Z765⟩,⟨(R u100 Z1739 100),Z5562,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2518 57),Z6592,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z7266,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7322,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4750 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5725,Z1791,Z1791⟩,⟨Z2605,(R Z6666 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z272,Z3835,(R Z7567 u88 88),Z272⟩,⟨Z1053,Z4930,Z1053,Z1053⟩,⟨(R u7 Z1987 7),Z5838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2848 u23 23) u56 56),Z6871,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩⟩,⟨⟨Z487,Z4216,(R Z7761 u116 116),Z487⟩,⟨Z1347,Z5264,Z1347,Z1347⟩,⟨Z2189,Z6108,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6983 u88 88),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z625,Z4532,Z625,Z625⟩,⟨(R Z1498 u94 94),Z5413,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2391 126),Z6416,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7130,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R Z7386 u116 116),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z4809,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1857 100),Z5753,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2655,Z6723,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z318 71),Z3883,Z7599,(R u71 Z318 71)⟩,⟨Z1121,(R Z4965 u127 127),Z1121,Z1121⟩,⟨(R u71 Z2023 71),(R Z5868 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z6899 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,Z4272,Z7831,Z535⟩,⟨Z1379,(R Z5297 u127 127),Z1379,Z1379⟩,⟨Z2234,Z6172,Z2234,Z2234⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7024,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4590,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),Z5474,(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128)⟩,⟨Z2423,Z6492,Z2423,Z2423⟩,⟨Z3500,(R Z7161 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7468,(R u65 Z71 65)⟩,⟨Z917,Z4862,Z917,Z917⟩,⟨Z1920,(R Z5782 u127 127),Z1920,Z1920⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z6772,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R Z386 u88 88),Z4023,Z7647,(R Z386 u88 88)⟩,⟨Z1235,Z5038,Z1235,Z1235⟩,⟨(R u120 Z2070 120),Z5994,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2958 121),Z6925,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z563,Z4328,Z563,Z563⟩,⟨Z1410,Z5332,Z1410,Z1410⟩,⟨(R u108 Z2284 108),Z6240,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3352,(R Z7057 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z704 u94 94),Z4660,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5505 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2485 108),Z6542,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3545,Z7212,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3795,Z7511,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1010 84),Z4884,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1959,Z5809,Z1959,Z1959⟩,⟨Z2770,Z6820,Z2770,Z2770⟩⟩,⟨⟨Z452,Z4087,(R Z7712 u88 88),Z452⟩,⟨Z1288,(R Z5207 u127 127),Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z6048,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),(R Z6957 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u108 Z585 108),Z4388,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5388,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2332,Z6326,Z2332,Z2332⟩,⟨Z3390,Z7095,Z3390,Z3390⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R Z4707 u127 127),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨(R u100 Z1749 100),(R Z5571 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2538 121),Z6606,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3585,Z7275,Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41359 ok41359)
