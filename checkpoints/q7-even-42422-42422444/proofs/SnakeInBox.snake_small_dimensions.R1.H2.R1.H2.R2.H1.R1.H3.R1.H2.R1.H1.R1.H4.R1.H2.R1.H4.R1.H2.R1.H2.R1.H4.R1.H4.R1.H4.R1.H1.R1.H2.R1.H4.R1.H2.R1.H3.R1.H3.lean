import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s25016 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131957099724906) (lf 155653) (lf 155653)) (node (lf 134152566751396) (lf 8043735291414593568844) (lf 134152566751396) (lf 134152566751396)) (node (lf 140202833862871) (lf 82465117093900) (lf 140202833862871) (lf 140202833862871)) (lf 3162391)) (node (node (lf 46732801187861) (lf 8265096191712208519192) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033746499) (lf 16844537868) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 82468338352150) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 15944730714125) (lf 9150395803058917769260) (lf 15944730714125) (lf 15944730714125)) (node (lf 13960323268) (lf 138001863180330) (lf 13960323268) (lf 13960323268)) (node (lf 139654084813030) (lf 999889283538305060) (lf 139654084813030) (lf 139654084813030)) (lf 3506559)) (node (node (lf 15637815461) (lf 8634103146174271488052) (lf 15637815461) (lf 15637815461)) (node (lf 9076770979996205891734) (lf 8781325793804024987656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445854497302812360920) (lf 126456051843126))) (node (node (node (lf 4630683653) (lf 7527046284777389129752) (lf 4630683653) (lf 4630683653)) (node (lf 135802505322647) (lf 8634058128869695373398) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025179345) (lf 972867685371379724) (lf 123710025179345) (lf 123710025179345)) (lf 3211553)) (node (node (lf 84023517546408279848181766) (lf 8412724187497681911832) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12027664488512300269574) (lf 137998775959574) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908967) (lf 87963749056538) (lf 1908967) (lf 1908967)) (lf 3539285)) (node (node (lf 4228112411) (lf 9150566939844758159404) (lf 4228112411) (lf 4228112411)) (node (lf 12396644407632502292496) (lf 1130512370872401982) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153054011731607728) (lf 8781505954281794551846) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 136349643374616)) (node (node (lf 10994736881380318601250) (lf 8855355989767643299894) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311441764505) (lf 6494001586253917896712) (lf 119311441764505) (lf 119311441764505)) (lf 1720444884563640382) (lf 123158993305676))) (node (node (node (lf 9887797112474236461060) (lf 7822239225953552613400) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1531963) (lf 8855491117547673960538) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 118753161986060) (lf 15772459235) (lf 15772459235)) (lf 3260715)) (node (node (lf 2214797333) (lf 9371999915328597213208) (lf 2214797333) (lf 2214797333)) (node (lf 15637995657) (lf 16844931098) (lf 15637995657) (lf 15637995657)) (node (lf 58830516477995) (lf 122052099260442) (lf 58830516477995) (lf 58830516477995)) (lf 3375457)) (node (node (lf 2617548835) (lf 8412535051706494795828) (lf 2617548835) (lf 2617548835)) (node (lf 6107586579) (lf 1130534361642156102) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 1071965570347876394) (lf 1859763) (lf 1859763)) (lf 98967589650476)) (node (node (lf 3288719399) (lf 8412724203990356328502) (lf 3288719399) (lf 3288719399)) (node (lf 9150593986187843240088) (lf 855758700957646856) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 17248952545) (lf 119861129461846))) (node (node (node (lf 3288473609) (lf 8486340027006813945880) (lf 3288473609) (lf 3288473609)) (node (lf 11732412989545260630046) (lf 9372063010803357253738) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731273252903) (lf 7010483405318030360596) (lf 57731273252903) (lf 57731273252903)) (lf 3391803)) (node (node (lf 972865490711134344) (lf 8633913981795782049820) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 58829979607107) (lf 137999715483684) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574827) (lf 738678304785334304) (lf 69826572574827) (lf 69826572574827)) (lf 3473779)) (node (node (lf 125356406571173) (lf 9371900851529957670964) (lf 125356406571173) (lf 125356406571173)) (node (lf 52232775721031) (lf 747672307484426248) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 882809985535868990) (lf 7986798647) (lf 7986798647)) (lf 112162266251316)) (node (node (lf 16174686381) (lf 8486421110491804434490) (lf 16174686381) (lf 16174686381)) (node (lf 15101304989) (lf 675621309442588684) (lf 15101304989) (lf 15101304989)) (lf 3293449) (lf 126458870415456)))) (node (node (node (node (lf 286739) (lf 139654083887216) (lf 286739) (lf 286739)) (node (lf 4228309043) (lf 9150611993433217990732) (lf 4228309043) (lf 4228309043)) (node (lf 139653010940122) (lf 936831191234035724) (lf 139653010940122) (lf 139653010940122)) (lf 3293463)) (node (node (lf 117108525703317) (lf 9371900836136794882072) (lf 117108525703317) (lf 117108525703317)) (node (lf 55531042086981) (lf 16844668940) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 738672807227195414) (lf 66528037642341) (lf 66528037642341)) (lf 3162443)) (node (node (lf 1279038238836817932) (lf 8412535047308448284716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5436465223) (lf 138003205521450) (lf 5436465223) (lf 5436465223)) (node (lf 7584211025) (lf 8191147092427720228900) (lf 7584211025) (lf 7584211025)) (lf 98966247473176)) (node (node (lf 127555161342116) (lf 8855491096656953032756) (lf 127555161342116) (lf 127555161342116)) (node (lf 66526426882133) (lf 792708304429334536) (lf 66526426882133) (lf 66526426882133)) (lf 1153058410180968664) (lf 112162668904506))) (node (node (node (lf 319495) (lf 9150359763266782461976) (lf 319495) (lf 319495)) (node (lf 1107989974220161174) (lf 8855446079352376918102) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890896033) (lf 4966400012) (lf 123709890896033) (lf 123709890896033)) (lf 3195173)) (node (node (lf 14362542231) (lf 9150593950447406153752) (lf 14362542231) (lf 14362542231)) (node (lf 98531217821735768159698950) (lf 137998776221718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 999887084514967578) (lf 16712016101) (lf 16712016101)) (lf 3178841)) (node (node (lf 6375858207) (lf 9150611975841031946284) (lf 6375858207) (lf 6375858207)) (node (lf 15101206733) (lf 1130525565012131902) (lf 15101206733) (lf 15101206733)) (node (lf 2056437) (lf 972868784883318822) (lf 2056437) (lf 2056437)) (lf 100066027552796)) (node (node (lf 3288703019) (lf 8412670160794827784246) (lf 3288703019) (lf 3288703019)) (node (lf 16711885015) (lf 7674593206973476683784) (lf 16711885015) (lf 16711885015)) (lf 140204310388959) (lf 131955086458956))) (node (node (node (lf 385041) (lf 8412535036313332006936) (lf 385041) (lf 385041)) (node (lf 1414164371814629402) (lf 9372026973210245202010) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731139264581) (lf 999917870841004044) (lf 57731139264581) (lf 57731139264581)) (lf 3244337)) (node (node (lf 48930482233353) (lf 6715389547731715719196) (lf 48930482233353) (lf 48930482233353)) (node (lf 15638143173) (lf 138004279394330) (lf 15638143173) (lf 15638143173)) (node (lf 925803) (lf 999903577189629978) (lf 925803) (lf 925803)) (lf 3514795)) (node (node (lf 6644097059) (lf 8264979113515059462196) (lf 6644097059) (lf 6644097059)) (node (lf 1744981) (lf 138004682096714) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 127550328750122) (lf 2007269) (lf 2007269)) (lf 116559775957036)) (node (node (lf 4228243499) (lf 8634103147273783115830) (lf 4228243499) (lf 4228243499)) (node (lf 1558297154224275482) (lf 882780298721918984) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3187075) (lf 128657222615126))) (node (node (node (lf 5436219409) (lf 9371783742546483036184) (lf 5436219409) (lf 5436219409)) (node (lf 17114325179) (lf 1130491476527284232) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 8781370836397368541204) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162431)) (node (node (lf 50029859676187) (lf 9371900838335818137628) (lf 50029859676187) (lf 50029859676187)) (node (lf 12175328519692063694914) (lf 137999849701414) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 69826438324303) (lf 855771895097180192) (lf 69826438324303) (lf 69826438324303)) (lf 3375481)) (node (node (lf 10847144912192639614982) (lf 9371909858729212428340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 103367511432038939215151174) (lf 666607513386516488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 999903577189728318) (lf 16712130775) (lf 16712130775)) (lf 125356405981236)) (node (node (lf 3691421747) (lf 8634058113476532584506) (lf 3691421747) (lf 3691421747)) (node (lf 8265136760400524181660) (lf 747678904554258444) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244301) (lf 139653010145376)))) (node (node (node (node (lf 872488965) (lf 8043483061248158040088) (lf 872488965) (lf 872488965)) (node (lf 3691307031) (lf 8855401042256591503444) (lf 3691307031) (lf 3691307031)) (node (lf 53332690018385) (lf 104457765601292) (lf 53332690018385) (lf 53332690018385)) (lf 3244315)) (node (node (lf 116558702772373) (lf 8486466127796380549144) (lf 116558702772373) (lf 116558702772373)) (node (lf 15369674949) (lf 16844931084) (lf 15369674949) (lf 15369674949)) (node (lf 136904835916005) (lf 999881586956910614) (lf 136904835916005) (lf 136904835916005)) (lf 3178833)) (node (node (lf 120957017759892) (lf 9371765739143089799212) (lf 120957017759892) (lf 120957017759892)) (node (lf 6375989323) (lf 1130507971886301232) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 972867685371691044) (lf 62129856716849) (lf 62129856716849)) (lf 112160387203096)) (node (node (lf 127555161325704) (lf 8043618185729653817398) (lf 127555161325704) (lf 127555161325704)) (node (lf 66526963769429) (lf 972852292208508936) (lf 66526963769429) (lf 66526963769429)) (lf 2056379) (lf 126456320278586))) (node (node (node (lf 9739988966106397196292) (lf 8043591147639215128600) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691421721) (lf 8855446081551400173658) (lf 3691421721) (lf 3691421721)) (node (lf 9445746396616225063072) (lf 96761989693452) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3211559)) (node (node (lf 18143619768341) (lf 8855464059666025971736) (lf 18143619768341) (lf 18143619768341)) (node (lf 14564253893) (lf 1130534358420930582) (lf 14564253893) (lf 14564253893)) (node (lf 16712081641) (lf 91262283989018) (lf 16712081641) (lf 16712081641)) (lf 3391835)) (node (node (lf 10625473221738958618640) (lf 8855491092258906521644) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 131956429430988) (lf 1130522266879852612) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056439) (lf 8560262118987189125158) (lf 2056439) (lf 2056439)) (lf 119857237147676)) (node (node (lf 26941055082509) (lf 8855401025763917086774) (lf 26941055082509) (lf 26941055082509)) (node (lf 136904298930389) (lf 792708304429465608) (lf 136904298930389) (lf 136904298930389)) (lf 9445881521099733975230) (lf 119860995244116))) (node (node (node (lf 647199) (lf 9150404799263056248856) (lf 647199) (lf 647199)) (node (lf 16778772667) (lf 8855491123045232099428) (lf 16778772667) (lf 16778772667)) (node (lf 1099005867797004484) (lf 675621312932266004) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3424565)) (node (node (lf 84122774184073) (lf 8412526031313100505116) (lf 84122774184073) (lf 84122774184073)) (node (lf 14564335753) (lf 1130500274231050272) (lf 14564335753) (lf 14564335753)) (node (lf 925797) (lf 972886377069330458) (lf 925797) (lf 925797)) (lf 3178857)) (node (node (lf 55528894275589) (lf 8633995059783214399540) (lf 55528894275589) (lf 55528894275589)) (node (lf 1531270608053633044) (lf 1130525566756962392) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523817079) (lf 855780691190202416) (lf 8523817079) (lf 8523817079)) (lf 125355869110316)) (node (node (lf 7449600047) (lf 8634112154473037873206) (lf 7449600047) (lf 7449600047)) (node (lf 137453719216338) (lf 936823494653067272) (lf 137453719216338) (lf 137453719216338)) (lf 3260675) (lf 125358956118106))) (node (node (node (lf 3422773267) (lf 8265060162915189489688) (lf 3422773267) (lf 3422773267)) (node (lf 17248542881) (lf 1130507969201946632) (lf 17248542881) (lf 17248542881)) (node (lf 131407143526567) (lf 972858889278406676) (lf 131407143526567) (lf 131407143526567)) (lf 3309887)) (node (node (lf 50031738740763) (lf 6715425585324827770924) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535388921869) (lf 137999849963558) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090855) (lf 972865486348435488) (lf 132507192090855) (lf 132507192090855)) (lf 3506553)) (node (node (lf 15436529831) (lf 9150566944242804670516) (lf 15436529831) (lf 15436529831)) (node (lf 122610110881991) (lf 6124994647185017716744) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 8781650082664010203198) (lf 17114783927) (lf 17114783927)) (lf 136351522422836)) (node (node (lf 12550840499) (lf 9150593969139103825978) (lf 12550840499) (lf 12550840499)) (node (lf 69825498701915) (lf 882786895388639244) (lf 69825498701915) (lf 69825498701915)) (lf 3211535) (lf 136354743648356)))) (node (node (node (node (lf 1409392645) (lf 9371648634557661675544) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730988573316399126) (lf 8855446078252865290324) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1585320401457315920) (lf 855771894291628044) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440925)) (node (node (lf 1237015) (lf 8412697165899917639704) (lf 1237015) (lf 1237015)) (node (lf 47834057990211) (lf 137998641610772) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175145191) (lf 8781505945485701529622) (lf 16175145191) (lf 16175145191)) (lf 3375445)) (node (node (lf 2214846487) (lf 8633995055385167888428) (lf 2214846487) (lf 2214846487)) (node (lf 7449862223) (lf 1130517867491098672) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074417) (lf 1071947978161602598) (lf 132507192074417) (lf 132507192074417)) (lf 125354526933016)) (node (node (lf 58827831894059) (lf 8043699250522946633782) (lf 58827831894059) (lf 58827831894059)) (node (lf 12691900403601495457816) (lf 7969714090555602108424) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 140754267570396) (lf 136351925076026))) (node (node (node (lf 1253513) (lf 8855247886883911794712) (lf 1253513) (lf 1253513)) (node (lf 171527438237720) (lf 9150612001129799385178) (lf 171527438237720) (lf 171527438237720)) (node (lf 7181492323) (lf 972881979022753804) (lf 7181492323) (lf 7181492323)) (lf 3326247)) (node (node (lf 1677910025) (lf 8855473066865280729112) (lf 1677910025) (lf 1677910025)) (node (lf 15638077639) (lf 16844668954) (lf 15638077639) (lf 15638077639)) (node (lf 7449960523) (lf 1044926379994693658) (lf 7449960523) (lf 7449960523)) (lf 3244383)) (node (node (lf 123705863938201) (lf 9372026947921477763116) (lf 123705863938201) (lf 123705863938201)) (node (lf 5704933443) (lf 1130517868967493702) (lf 5704933443) (lf 5704933443)) (node (lf 2056419) (lf 104458571202602) (lf 2056419) (lf 2056419)) (lf 128653330300956)) (node (node (lf 1441965) (lf 8634058111277509328950) (lf 1441965) (lf 1441965)) (node (lf 16711950553) (lf 999873890375516168) (lf 16711950553) (lf 16711950553)) (lf 2105599) (lf 128657088397396))) (node (node (node (lf 2214731789) (lf 7896044216647034552344) (lf 2214731789) (lf 2214731789)) (node (lf 34638576148511) (lf 8855491124144743727206) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892455) (lf 81368826724372) (lf 1892455) (lf 1892455)) (lf 3227961)) (node (node (lf 88520954912905) (lf 7822239228152575868956) (lf 88520954912905) (lf 88520954912905)) (node (lf 1044953874094915720) (lf 1130522264463933472) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 827437) (lf 127550328750106) (lf 827437) (lf 827437)) (lf 3482023)) (node (node (lf 12148121765) (lf 8265096207105371308084) (lf 12148121765) (lf 12148121765)) (node (lf 9003002018649834406036) (lf 1130534363923857512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 972874282441457712) (lf 8523800679) (lf 8523800679)) (lf 136350985551916)) (node (node (lf 1369155862660497452) (lf 9371999931821271629878) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14832853197) (lf 1071931485487448072) (lf 14832853197) (lf 14832853197)) (lf 3178761) (lf 131956025983066))) (node (node (node (lf 29139004497941) (lf 8855355973274968883224) (lf 29139004497941) (lf 29139004497941)) (node (lf 17181425824) (lf 1130522262853320712) (lf 17181425824) (lf 17181425824)) (node (lf 8781695141208057757862) (lf 7969849205141493235732) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178821)) (node (node (lf 10404369013426501148690) (lf 8412526040109193527340) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 44535388872717) (lf 1130531060959739942) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374758) (lf 8560262115688654241824) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3359103)) (node (node (lf 11879637129) (lf 8855446060660679245876) (lf 11879637129) (lf 11879637129)) (node (lf 122609976631447) (lf 7305586267904576503816) (lf 122609976631447) (lf 122609976631447)) (lf 2039929) (lf 116560447045686)) (node (node (lf 3557187605) (lf 9371981919621785370682) (lf 3557187605) (lf 3557187605)) (node (lf 105785658228184424664121374) (lf 972858889278226444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326223) (lf 131956831289446))))) (node (node (node (node (node (lf 286725) (lf 136355146301546) (lf 286725) (lf 286725)) (node (lf 134152566751380) (lf 9150566957436944203852) (lf 134152566751380) (lf 134152566751380)) (node (lf 140202699612375) (lf 82466190835724) (lf 140202699612375) (lf 140202699612375)) (lf 3211543)) (node (node (lf 83417800140907063963435012) (lf 8412670144302153367576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97322144410151951708749891) (lf 137999446966284) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129454243941) (lf 972859988789903382) (lf 62129454243941) (lf 62129454243941)) (lf 3260743)) (node (node (lf 18143888187405) (lf 7527091331768779194412) (lf 18143888187405) (lf 18143888187405)) (node (lf 14765654221) (lf 138001997414442) (lf 14765654221) (lf 14765654221)) (node (lf 139654017663206) (lf 1071946878649974820) (lf 139654017663206) (lf 139654017663206)) (lf 16643981319)) (node (node (lf 15637717129) (lf 8855464075059188760628) (lf 15637717129) (lf 15637717129)) (node (lf 9076798001593970114710) (lf 720650709317664776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315284712) (lf 128655075131446))) (node (node (node (lf 4630814725) (lf 7895981166252251250712) (lf 4630814725) (lf 4630814725)) (node (lf 135801968320663) (lf 8855419057754612645974) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025179297) (lf 999889283538255884) (lf 123710025179297) (lf 123710025179297)) (lf 3244321)) (node (node (lf 84023517546408279781031942) (lf 8486511163792654336024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12027736546106338197510) (lf 1130500273559961622) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 855771894291628058) (lf 136905372803301) (lf 136905372803301)) (lf 3359063)) (node (node (lf 6375596059) (lf 8412724198492798189612) (lf 6375596059) (lf 6375596059)) (node (lf 12396716465226540220432) (lf 138001460576318) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1153054011328954544) (lf 882796791396335654) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 139648178307096)) (node (node (lf 1417261) (lf 9150503894947532996662) (lf 1417261) (lf 1417261)) (node (lf 15101272279) (lf 7010510420318724866056) (lf 15101272279) (lf 15101272279)) (lf 1720444884563509310) (lf 125358016593996))) (node (node (node (lf 9887797121270329483268) (lf 7896026202248525037592) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638576050203) (lf 9150639022727563657306) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 122052099522572) (lf 15772475619) (lf 15772475619)) (lf 3309867)) (node (node (lf 1677893641) (lf 9150666008041444212760) (lf 1677893641) (lf 1677893641)) (node (lf 14564335813) (lf 138002668584986) (lf 14564335813) (lf 14564335813)) (node (lf 137454927306978) (lf 96761989693466) (lf 137454927306978) (lf 137454927306978)) (lf 3408225)) (node (node (lf 2885984291) (lf 8633895980591412068404) (lf 2885984291) (lf 2885984291)) (node (lf 14430150867) (lf 138002668585034) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 114354578604074) (lf 1728691) (lf 1728691)) (lf 100067101294636)) (node (node (lf 4228259887) (lf 8855446061760190873654) (lf 4228259887) (lf 4228259887)) (node (lf 1794139) (lf 7969849198544423469064) (lf 1794139) (lf 1794139)) (lf 2105585) (lf 123159664394326))) (node (node (node (lf 5435957257) (lf 8633913979596758794264) (lf 5435957257) (lf 5435957257)) (node (lf 11732696719070832476190) (lf 137997836189704) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029808136231) (lf 720657309206052884) (lf 61029808136231) (lf 61029808136231)) (lf 3440955)) (node (node (lf 972865490711117960) (lf 8043735265026314502172) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12175256455500821782594) (lf 1130500274499485732) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 69826572574823) (lf 747685504040091680) (lf 69826572574823) (lf 69826572574823)) (lf 3506547)) (node (node (lf 1368103) (lf 8043744285419708792884) (lf 1368103) (lf 1368103)) (node (lf 48934106488855) (lf 74769609359368) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 891817184790626366) (lf 7986667575) (lf 7986667575)) (lf 116560312827956)) (node (node (lf 16174686381) (lf 8043744288718243676218) (lf 16174686381) (lf 16174686381)) (node (lf 14832804045) (lf 81365605449740) (lf 14832804045) (lf 14832804045)) (lf 3326217) (lf 128657893703776)))) (node (node (node (node (lf 548883) (lf 139654620758136) (lf 548883) (lf 548883)) (node (lf 3691405351) (lf 8855491109851092566092) (lf 3691405351) (lf 3691405351)) (node (lf 139653010940118) (lf 90162369609740) (lf 139653010940118) (lf 139653010940118)) (lf 3326231)) (node (node (lf 117110136316053) (lf 8043744270026546003992) (lf 117110136316053) (lf 117110136316053)) (node (lf 11953940561512599404548) (lf 138000520839180) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361843598311524) (lf 747680006481952790) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3195211)) (node (node (lf 1279039888305586188) (lf 8633895976193365557292) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 6376005711) (lf 138003608223786) (lf 6376005711) (lf 6376005711)) (node (lf 7584210993) (lf 855774094120435748) (lf 7584210993) (lf 7584210993)) (lf 100065759117336)) (node (node (lf 1044931881714614408) (lf 9371999930721760002100) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48934106603545) (lf 855758700152045576) (lf 48934106603545) (lf 48934106603545)) (lf 2089211) (lf 119859250413626))) (node (node (node (lf 581639) (lf 9371720692151699734552) (lf 581639) (lf 581639)) (node (lf 1107986125593821334) (lf 9150621006130030886998) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9445746397716005191888) (lf 118753161723916) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227941)) (node (node (lf 117659959230615) (lf 9371954879332323426328) (lf 117659959230615) (lf 117659959230615)) (node (lf 15503909063) (lf 1130517865746268182) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 90162772344858) (lf 16712016101) (lf 16712016101)) (lf 3227993)) (node (node (lf 1318945) (lf 9371972904725949218860) (lf 1318945) (lf 1318945)) (node (lf 16174948557) (lf 1130531062570352702) (lf 16174948557) (lf 16174948557)) (node (lf 2007267) (lf 999890383050194982) (lf 2007267) (lf 2007267)) (lf 102265050841116)) (node (node (lf 24741897609229) (lf 8855392018564662329398) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564384921) (lf 7969741112153366380552) (lf 14564384921) (lf 14564384921)) (lf 140203773386943) (lf 136353133035596))) (node (node (node (lf 647185) (lf 8486322012608304431128) (lf 647185) (lf 647185)) (node (lf 1414164371814563866) (lf 9372063002007264231514) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6778806341) (lf 1044953867785797644) (lf 6778806341) (lf 6778806341)) (lf 3309873)) (node (node (lf 5972959257) (lf 6715425576528734748700) (lf 5972959257) (lf 5972959257)) (node (lf 14564237449) (lf 138004682096666) (lf 14564237449) (lf 14564237449)) (node (lf 876645) (lf 1071961172301299738) (lf 876645) (lf 876645)) (lf 3408231)) (node (node (lf 1351717) (lf 8043699249423435006004) (lf 1351717) (lf 1351717)) (node (lf 48933972254741) (lf 1130522267685158992) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 130849266286634) (lf 2007253) (lf 2007253)) (lf 117659287601196)) (node (node (lf 7449468971) (lf 8855464076158700388406) (lf 7449468971) (lf 7449468971)) (node (lf 1558295504352788506) (lf 891787497976676360) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195139) (lf 136353804124246))) (node (node (node (lf 1543675923) (lf 7822338305145354944536) (lf 1543675923) (lf 1543675923)) (node (lf 17114325175) (lf 1130494775062216712) (lf 17114325175) (lf 17114325175)) (node (lf 131407277777095) (lf 738671707715567636) (lf 131407277777095) (lf 131407277777095)) (lf 3211583)) (node (node (lf 32437539397651) (lf 8634112140179386712092) (lf 32437539397651) (lf 32437539397651)) (node (lf 1679437) (lf 1130500274633703462) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 7969849211738563002400) (lf 69826438324271) (lf 69826438324271)) (lf 3408249)) (node (node (lf 10847144912193109417990) (lf 8265123228703135580212) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 103366625961301253300994070) (lf 6124985639985762959368) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130743) (lf 1044939574134521918) (lf 16712130743) (lf 16712130743)) (lf 126455917625396)) (node (node (lf 3959857203) (lf 8855419042361449857082) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 81366679191564) (lf 1826911) (lf 1826911)) (lf 3260685) (lf 126459138850916)))) (node (node (node (node (lf 1409359877) (lf 8412417942723020161048) (lf 1409359877) (lf 1409359877)) (node (lf 7986405415) (lf 8486484175180238897236) (lf 7986405415) (lf 7986405415)) (node (lf 53332690018337) (lf 4966268940) (lf 53332690018337) (lf 53332690018337)) (lf 3277083)) (node (node (lf 116560313385109) (lf 8634040080386325397528) (lf 116560313385109) (lf 116560313385109)) (node (lf 125908377247941) (lf 138002668584972) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257893) (lf 792716002755739670) (lf 15638257893) (lf 15638257893)) (lf 3211601)) (node (node (lf 14765260957) (lf 8633913990591875072044) (lf 14765260957) (lf 14765260957)) (node (lf 7449731147) (lf 1130511270421233712) (lf 7449731147) (lf 7449731147)) (node (lf 7584161873) (lf 855775192826593318) (lf 7584161873) (lf 7584161873)) (lf 116558433779736)) (node (node (lf 32438747504683) (lf 8264979114614571089974) (lf 32438747504683) (lf 32438747504683)) (node (lf 53332287332377) (lf 999873890375385096) (lf 53332287332377) (lf 53332287332377)) (lf 2105595) (lf 1053944574500093959))) (node (node (node (lf 1188959098322862084) (lf 8264952076524132401176) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8120623157) (lf 9371954915616207143002) (lf 8120623157) (lf 8120623157)) (node (lf 1859683) (lf 972874282441244684) (lf 1859683) (lf 1859683)) (lf 3227943)) (node (node (lf 18143619768329) (lf 9150611964845915668504) (lf 18143619768329) (lf 18143619768329)) (node (lf 15637995717) (lf 137999446966298) (lf 15637995717) (lf 15637995717)) (node (lf 1974505) (lf 91264431472666) (lf 1974505) (lf 1974505)) (lf 3440987)) (node (node (lf 87046200935750735069642768) (lf 9150638997438796218412) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1728595) (lf 1130531062973005892) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 96761989693482) (lf 2023651) (lf 2023651)) (lf 123155772080156)) (node (node (lf 3288702989) (lf 8265123229802647207990) (lf 3288702989) (lf 3288702989)) (node (lf 123709622493337) (lf 855758700152176648) (lf 123709622493337) (lf 123709622493337)) (lf 17249067257) (lf 123159530176596))) (node (node (node (lf 647215) (lf 9371765728147973521432) (lf 647215) (lf 647215)) (node (lf 16778748082) (lf 9150639028225121796196) (lf 16778748082) (lf 16778748082)) (node (lf 1099005867797004452) (lf 720657306387431444) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3522869)) (node (node (lf 119307280507029) (lf 8486313007608072929308) (lf 119307280507029) (lf 119307280507029)) (node (lf 15638077577) (lf 1130507970812559392) (lf 15638077577) (lf 15638077577)) (node (lf 925773) (lf 114354578604058) (lf 925773) (lf 925773)) (lf 3260777)) (node (node (lf 10773132750418740527108) (lf 8855355988668131672116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1531272257522401300) (lf 1130534362850115672) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147495) (lf 882802288954474544) (lf 8121147495) (lf 8121147495)) (lf 126455380754476)) (node (node (lf 1450033) (lf 8855473083357955145782) (lf 1450033) (lf 1450033)) (node (lf 137453853434066) (lf 972852292208902152) (lf 137453853434066) (lf 137453853434066)) (lf 3293443) (lf 126458467762266))) (node (node (node (lf 5570256915) (lf 8412634115505134338072) (lf 5570256915) (lf 5570256915)) (node (lf 17248428193) (lf 1130512367248523272) (lf 17248428193) (lf 17248428193)) (node (lf 131407143297191) (lf 999880487445282836) (lf 131407143297191) (lf 131407143297191)) (lf 3350935)) (node (node (lf 50031738707987) (lf 7527082324569524437036) (lf 50031738707987) (lf 50031738707987)) (node (lf 42336231399437) (lf 1130517866820010022) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735787) (lf 999887084515311648) (lf 140203907735787) (lf 140203907735787)) (lf 3187075)) (node (node (lf 11879637157) (lf 9371927873127721943092) (lf 11879637157) (lf 11879637157)) (node (lf 122610110881943) (lf 675614713715015688) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 1071965570347909190) (lf 16577781975) (lf 16577781975)) (lf 139650057355316)) (node (node (lf 12550856883) (lf 9371954898024021098554) (lf 12550856883) (lf 12550856883)) (node (lf 53332690034719) (lf 891794094777597964) (lf 53332690034719) (lf 53332690034719)) (lf 3244303) (lf 139653278580836)))) (node (node (node (node (lf 2483134469) (lf 6641602569237720039448) (lf 2483134469) (lf 2483134469)) (node (lf 105015642841255) (lf 9150593983432754987092) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401457315872) (lf 87965896540172) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490077)) (node (node (lf 47832447000599) (lf 8634058094784834912280) (lf 47832447000599) (lf 47832447000599)) (node (lf 56630151012419) (lf 137998775828502) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175145191) (lf 7674728322658879438870) (lf 16175145191) (lf 16175145191)) (lf 3391829)) (node (node (lf 4228128799) (lf 8855355984270085161004) (lf 4228128799) (lf 4228128799)) (node (lf 1712209) (lf 1130525564072607792) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 792724798848761894) (lf 132507191877809) (lf 132507191877809)) (lf 126454038577176)) (node (node (lf 10994520702001000833058) (lf 8265060179407863906358) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 12691900407449987498008) (lf 738665110645800968) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 2089087) (lf 139650460008506))) (node (node (node (lf 24740957921293) (lf 9371756720948718764056) (lf 24740957921293) (lf 24740957921293)) (node (lf 171531867439156) (lf 8634112174264247173210) (lf 171531867439156) (lf 171531867439156)) (node (lf 6913024067) (lf 107757106135052) (lf 6913024067) (lf 6913024067)) (lf 3162411)) (node (node (lf 48929945346057) (lf 9150620972045170425880) (lf 48929945346057) (lf 48929945346057)) (node (lf 14027382921) (lf 138000520839194) (lf 14027382921) (lf 14027382921)) (node (lf 7449960491) (lf 104457765732378) (lf 7449960491) (lf 7449960491)) (lf 3277151)) (node (node (lf 15100813469) (lf 7527091336166825705524) (lf 15100813469) (lf 15100813469)) (node (lf 6107619411) (lf 1130522267014070342) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 891820483057057834) (lf 2056403) (lf 2056403)) (lf 131951865233436)) (node (node (lf 1417380) (lf 8855419040162426601526) (lf 1417380) (lf 1417380)) (node (lf 15101272217) (lf 1071931485487185928) (lf 15101272217) (lf 15101272217)) (lf 17249018097) (lf 131955623329876))) (node (node (node (lf 3288473613) (lf 8043618169236979400728) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705591) (lf 9150666050922397696102) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616135) (lf 972858889278275604) (lf 61029942616135) (lf 61029942616135)) (lf 3277113)) (node (node (lf 119307817394325) (lf 8412535038512355262492) (lf 119307817394325) (lf 119307817394325)) (node (lf 1044953874766020744) (lf 1130525562998865952) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 630829) (lf 1044953867785797658) (lf 630829) (lf 630829)) (lf 3359091)) (node (node (lf 15369347237) (lf 8412670159695316156468) (lf 15369347237) (lf 15369347237)) (node (lf 9002984002601856041108) (lf 666607512983797768) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 999895880608333872) (lf 8523800663) (lf 8523800663)) (lf 139649520484396)) (node (node (lf 11216124826914795126800) (lf 9150666024534118629430) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832853149) (lf 8191327221019652587528) (lf 14832853149) (lf 14832853149)) (lf 3211529) (lf 136354072559706))) (node (node (node (lf 46731190542357) (lf 9150503878454858579992) (lf 46731190542357) (lf 46731190542357)) (node (lf 17181311136) (lf 1130525561388253192) (lf 17181311136) (lf 17181311136)) (node (lf 9076843046387410583718) (lf 936830091722833940) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195205)) (node (node (lf 1286173) (lf 8486313016404165951532) (lf 1286173) (lf 1286173)) (node (lf 121510062301381) (lf 1130534359494672422) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144046262788374758) (lf 747687703063347236) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3383707)) (node (node (lf 15637815463) (lf 9150593965840568942644) (lf 15637815463) (lf 15637815463)) (node (lf 122609976533143) (lf 675614715862499336) (lf 122609976533143) (lf 122609976533143)) (lf 8121032793) (lf 119858981978166)) (node (node (lf 3557072917) (lf 8855491099955487916090) (lf 3557072917) (lf 3557072917)) (node (lf 105785658223678075989245982) (lf 999880487445102604) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490067) (lf 136354877866086))))) (node (node (node (node (node (lf 548869) (lf 139653681234026) (lf 548869) (lf 548869)) (node (lf 134152566636692) (lf 8634103159368411021388) (lf 134152566636692) (lf 134152566636692)) (node (lf 123160269373654) (lf 882787994900283404) (lf 123160269373654) (lf 123160269373654)) (lf 3227927)) (node (node (lf 83418980732527781374738436) (lf 8486457120597125791768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1613893) (lf 137999715434508) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 999881586956779542) (lf 66527500755045) (lf 66527500755045)) (lf 3293511)) (node (node (lf 1279039888305635348) (lf 8043600165833586163756) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14765629636) (lf 16844931114) (lf 14765629636) (lf 14765629636)) (node (lf 1974385) (lf 792723699337134116) (lf 1974385) (lf 1974385)) (lf 85772107743256)) (node (node (lf 15637815433) (lf 9150611980239078457396) (lf 15637815433) (lf 15637815433)) (node (lf 1777753) (lf 747672307484540936) (lf 1777753) (lf 1777753)) (lf 1153058410315284696) (lf 131953610063926))) (node (node (node (lf 73735) (lf 8412490000317058220056) (lf 73735) (lf 73735)) (node (lf 855784546461073558) (lf 9371927891819419615318) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025113761) (lf 91264431472652) (lf 123710025113761) (lf 123710025113761)) (lf 3277089)) (node (node (lf 118209782161559) (lf 8634085116382599184408) (lf 118209782161559) (lf 118209782161559)) (node (lf 12027736550504384708614) (lf 1130507970141470742) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 87965896540186) (lf 16175145189) (lf 16175145189)) (lf 3424599)) (node (node (lf 4228112407) (lf 8634103141776224976940) (lf 4228112407) (lf 4228112407)) (node (lf 101553901350691461298487312) (lf 1130517868430622782) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974931) (lf 891803990651093030) (lf 974931) (lf 974931)) (lf 94568469331996)) (node (node (lf 26941055131685) (lf 8043735279319965663286) (lf 26941055131685) (lf 26941055131685)) (node (lf 136904298930391) (lf 7305658325498614562824) (lf 136904298930391) (lf 136904298930391)) (lf 14093884494345342271550) (lf 126457528238156))) (node (node (node (lf 139271) (lf 8043600154838469885976) (lf 139271) (lf 139271)) (node (lf 32439015923739) (lf 9371999951612480929882) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 127550328750092) (lf 1876069) (lf 1876069)) (lf 3178801)) (node (node (lf 5972893717) (lf 9372026936926361485336) (lf 5972893717) (lf 5972893717)) (node (lf 15638077637) (lf 138003205521434) (lf 15638077637) (lf 15638077637)) (node (lf 16779165931) (lf 104458571202586) (lf 16779165931) (lf 16779165931)) (lf 3440993)) (node (node (lf 2886000675) (lf 8855256909476329340980) (lf 2886000675) (lf 2886000675)) (node (lf 14698586323) (lf 138003205521482) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 118753161986090) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102266124582956)) (node (node (lf 7449485359) (lf 9150593966940080570422) (lf 7449485359) (lf 7449485359)) (node (lf 52232909840411) (lf 8781505937789120135176) (lf 52232909840411) (lf 52232909840411)) (lf 2105569) (lf 125358687682646))) (node (node (node (lf 3288604689) (lf 8855274908481676066840) (lf 3288604689) (lf 3288604689)) (node (lf 11732696719070564040734) (lf 1130485978969063432) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 108203214782563847118798918) (lf 7969714097152671875092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506491)) (node (node (lf 17044376608787) (lf 8412670146501176623132) (lf 17044376608787) (lf 17044376608787)) (node (lf 12175328513094859710530) (lf 1130525563267301412) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 62129856897103) (lf 87965896622112) (lf 62129856897103) (lf 62129856897103)) (lf 3539315)) (node (node (lf 10846928735012479320070) (lf 8265105214304626065460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 52232641372183) (lf 74771756843016) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 936853181467017278) (lf 17114800375) (lf 17114800375)) (lf 119858847760436)) (node (node (lf 1974449) (lf 8265123232001670463546) (lf 1974449) (lf 1974449)) (node (lf 14832803997) (lf 720657306387382284) (lf 14832803997) (lf 14832803997)) (lf 3178765) (lf 131956428636256)))) (node (node (node (node (lf 548899) (lf 6715317487938654404632) (lf 548899) (lf 548899)) (node (lf 4228309031) (lf 9150639015030982262860) (lf 4228309031) (lf 4228309031)) (node (lf 139652943790294) (lf 91262015455244) (lf 139652943790294) (lf 139652943790294)) (lf 3162395)) (node (node (lf 117110136348821) (lf 8265105198911463276568) (lf 117110136348821) (lf 117110136348821)) (node (lf 14295867589) (lf 138001460477964) (lf 14295867589) (lf 14295867589)) (node (lf 1621361844068098150) (lf 855766396733571094) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3244363)) (node (node (lf 121506840682645) (lf 8855256905078282829868) (lf 121506840682645) (lf 121506840682645)) (node (lf 7449747535) (lf 138004279394346) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 8191210142822503530532) (lf 62129856913489) (lf 62129856913489)) (lf 837753097467133959)) (node (node (lf 127554490237064) (lf 9150666023434607001652) (lf 127554490237064) (lf 127554490237064)) (node (lf 66526963769431) (lf 891787497707880456) (lf 66526963769431) (lf 66526963769431)) (lf 2056427) (lf 123157785346106))) (node (node (node (lf 1122313) (lf 6715425574329711493144) (lf 1122313) (lf 1122313)) (node (lf 1107989974220062870) (lf 8855491115348650704982) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9445746397716005191840) (lf 122052099260428) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309861)) (node (node (lf 14362787991) (lf 8486529178191163850776) (lf 14362787991) (lf 14362787991)) (node (lf 15436792007) (lf 1130522263792844822) (lf 15436792007) (lf 15436792007)) (node (lf 1908965) (lf 792723697592205338) (lf 1908965) (lf 1908965)) (lf 3277145)) (node (node (lf 53328528777241) (lf 8634112148975479734316) (lf 53328528777241) (lf 53328528777241)) (node (lf 132506252353741) (lf 1130534361105285182) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 1044926379994988582) (lf 2007251) (lf 2007251)) (lf 116558702215196)) (node (node (lf 3020251173) (lf 8043744286519220420662) (lf 3020251173) (lf 3020251173)) (node (lf 136903762043033) (lf 8191102041038283653128) (lf 136903762043033) (lf 136903762043033)) (lf 9445881521099734106334) (lf 139651667968076))) (node (node (node (lf 253959) (lf 8633895965198249279512) (lf 253959) (lf 253959)) (node (lf 1414162721943142426) (lf 8634103170363527299168) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139018789) (lf 675621309711040532) (lf 57731139018789) (lf 57731139018789)) (lf 3326257)) (node (node (lf 5972893705) (lf 7527082315773431414812) (lf 5972893705) (lf 5972893705)) (node (lf 15637979273) (lf 1130494776672829472) (lf 15637979273) (lf 15637979273)) (node (lf 876621) (lf 107757106135066) (lf 876621) (lf 876621)) (lf 3424615)) (node (node (lf 55528894275619) (lf 8265060178308352278580) (lf 55528894275619) (lf 55528894275619)) (node (lf 1531272257522516036) (lf 1130525566220091472) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007221) (lf 1044953867785797674) (lf 2007221) (lf 2007221)) (lf 119858310889516)) (node (node (lf 4228243495) (lf 9150611981338590085174) (lf 4228243495) (lf 4228243495)) (node (lf 1126021967399051474) (lf 8191246156226359771144) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3219847) (lf 139652339056726))) (node (node (node (lf 1812111379) (lf 7896125281440327368728) (lf 1812111379) (lf 1812111379)) (node (lf 139650796044470) (lf 137997836435464) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407277777063) (lf 747678906970325012) (lf 131407277777063) (lf 131407277777063)) (lf 3244351)) (node (node (lf 50031738724379) (lf 8855491083462813499420) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535388921925) (lf 1130507971215212582) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 891800692116209696) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424633)) (node (node (lf 88859811120685952352403462) (lf 8412697181293080428596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103367511432038939215151126) (lf 666607516607741960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 8191327250706466537534) (lf 17114783975) (lf 17114783975)) (lf 128654940913716)) (node (node (lf 3959873587) (lf 9150566947541339553850) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034775) (lf 792714901499052044) (lf 53332690034775) (lf 53332690034775)) (lf 3293453) (lf 128658162139236)))) (node (node (node (node (lf 2483101701) (lf 8486204919017992585240) (lf 2483101701) (lf 2483101701)) (node (lf 30239992635415) (lf 8634058127770183745620) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332689952801) (lf 118753161592844) (lf 53332689952801) (lf 53332689952801)) (lf 3293467)) (node (node (lf 116560313417877) (lf 8855401009271242670104) (lf 116560313417877) (lf 116560313417877)) (node (lf 125358554316997) (lf 138003608223756) (lf 125358554316997) (lf 125358554316997)) (node (lf 15638257893) (lf 855766397539041302) (lf 15638257893) (lf 15638257893)) (lf 3244369)) (node (node (lf 14765236372) (lf 8265060173910305767468) (lf 14765236372) (lf 14765236372)) (node (lf 6375989319) (lf 1130512369932877872) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 882796790993469478) (lf 62129454063665) (lf 62129454063665)) (lf 119856968712216)) (node (node (lf 58827026571307) (lf 8486340043499488362550) (lf 58827026571307) (lf 58827026571307)) (node (lf 66526426865689) (lf 6125039683181291503624) (lf 66526426865689) (lf 66526426865689)) (lf 2056413) (lf 128655343566906))) (node (node (node (lf 1188963496369373188) (lf 8412526029114077249560) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8120623129) (lf 8634103167064992415834) (lf 8120623129) (lf 8120623129)) (node (lf 6913040483) (lf 882809985133166604) (lf 6913040483) (lf 6913040483)) (lf 3260711)) (node (node (lf 2214797335) (lf 9371972893730832941080) (lf 2214797335) (lf 2214797335)) (node (lf 13356277897) (lf 137999715434522) (lf 13356277897) (lf 13356277897)) (node (lf 2040041) (lf 972868784883023898) (lf 2040041) (lf 2040041)) (lf 3490139)) (node (node (lf 10625756950164884619280) (lf 9371999926323713490988) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5839167571) (lf 1130534361507938372) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 972874282441244714) (lf 2023635) (lf 2023635)) (lf 125354795368476)) (node (node (lf 11812577444) (lf 8412697182392592056374) (lf 11812577444) (lf 11812577444)) (node (lf 16711885013) (lf 891787497708011528) (lf 16711885013) (lf 16711885013)) (lf 17249067249) (lf 125358553464916))) (node (node (node (lf 9961593105864873607174) (lf 7527109335172172431384) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1564735) (lf 9371999957110039068772) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 81366679240724) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424567)) (node (node (lf 88520954929289) (lf 9371756723147742019612) (lf 88520954929289) (lf 88520954929289)) (node (lf 15638143113) (lf 1130512368859136032) (lf 15638143113) (lf 15638143113)) (node (lf 925741) (lf 118753161986074) (lf 925741) (lf 925741)) (lf 3244399)) (node (node (lf 10773348923200854310916) (lf 9150503893848021368884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119311307415701) (lf 1130531064717836382) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 891809488209231920) (lf 8121147479) (lf 8121147479)) (lf 128654404042796)) (node (node (lf 62125695672337) (lf 8855491097756464660534) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101305051) (lf 999873890375778312) (lf 15101305051) (lf 15101305051)) (lf 3318163) (lf 1053962166686400519))) (node (node (node (lf 82814444134824463330082835) (lf 8486421091800106762264) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12752126112) (lf 137997836697608) (lf 12752126112) (lf 12752126112)) (node (lf 9076870068535266394310) (lf 792714903244111892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)) (node (node (lf 10404224882845128286226) (lf 8043591158634331406380) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 5167996941) (lf 1130522264866586662) (lf 5167996941) (lf 5167996941)) (node (lf 140203907735783) (lf 1044923081460105248) (lf 140203907735783) (lf 140203907735783)) (lf 3219847)) (node (node (lf 11208532105) (lf 8412724202890844700724) (lf 11208532105) (lf 11208532105)) (node (lf 119311441649815) (lf 6493929528659879837704) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 1071978764487606346) (lf 16577781943) (lf 16577781943)) (lf 102266795671606)) (node (node (lf 102266796671155) (lf 8634112156672061128762) (lf 102266796671155) (lf 102266796671155)) (node (lf 69825498701911) (lf 81368826675212) (lf 69825498701911) (lf 69825498701911)) (lf 3260687) (lf 1053968763756265479)))) (node (node (node (node (lf 4630618117) (lf 6715389545532692463640) (lf 4630618117) (lf 4630618117)) (node (lf 105015642841239) (lf 8634103163766457532500) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457250336) (lf 999887084514967564) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522845)) (node (node (lf 84022336846697872777953286) (lf 8855419023669752184856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 56630687883331) (lf 1130491477466808342) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712016103) (lf 8560262110191096102934) (lf 16712016103) (lf 16712016103)) (lf 3424597)) (node (node (lf 6375612447) (lf 9150503889449974857772) (lf 6375612447) (lf 6375612447)) (node (lf 62127843434573) (lf 1130531061630828592) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153054011731804368) (lf 855775193632063526) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 128653061865496)) (node (node (lf 10994736874783114616866) (lf 8412634131997808754742) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 123709622509781) (lf 8191093033839028895752) (lf 123709622509781) (lf 123709622509781)) (lf 69826438225983) (lf 116561923440716))) (node (node (node (lf 42334217805837) (lf 6863008534118911098904) (lf 42334217805837) (lf 42334217805837)) (node (lf 171531867439128) (lf 8855473103149164445786) (lf 171531867439128) (lf 171531867439128)) (node (lf 6913024035) (lf 108856617779212) (lf 6913024035) (lf 6913024035)) (lf 3195179)) (node (node (lf 5972893719) (lf 9371981900930087698456) (lf 5972893719) (lf 5972893719)) (node (lf 15638143175) (lf 138001460477978) (lf 15638143175) (lf 15638143175)) (node (lf 7181262891) (lf 4966400026) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 15100813465) (lf 7822239241346715402292) (lf 15100813465) (lf 15100813465)) (node (lf 5839151123) (lf 1130525565549002822) (lf 5839151123) (lf 5839151123)) (node (lf 2056371) (lf 107757106135082) (lf 2056371) (lf 2056371)) (lf 136349911810076)) (node (node (lf 11812577444) (lf 9150566945342316298294) (lf 11812577444) (lf 11812577444)) (node (lf 136904298930329) (lf 792708306174345224) (lf 136904298930329) (lf 136904298930329)) (lf 17249018081) (lf 136353669906516))) (node (node (node (lf 5435957261) (lf 8264979098121896673304) (lf 5435957261) (lf 5435957261)) (node (lf 69823216705583) (lf 9150666053121420951658) (lf 69823216705583) (lf 69823216705583)) (node (lf 61029942616103) (lf 1071938082556821524) (lf 61029942616103) (lf 61029942616103)) (lf 3309881)) (node (node (lf 972865490711134356) (lf 8633895967397272535068) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 58829979623499) (lf 1130534359092019232) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1071975465952673818) (lf 1957999) (lf 1957999)) (lf 3391859)) (node (node (lf 15369412773) (lf 8486457135990288580660) (lf 15369412773) (lf 15369412773)) (node (lf 9003002018649834291348) (lf 675614712372756488) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800631) (lf 1044931877553127472) (lf 8523800631) (lf 8523800631)) (lf 100067638165556)) (node (node (lf 1369155862660497424) (lf 9372026953419035902006) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 15101305045) (lf 8560262102494514708488) (lf 15101305045) (lf 15101305045)) (lf 3227913) (lf 139652607492186))) (node (node (node (lf 46732801155093) (lf 9371864807339775852568) (lf 46732801155093) (lf 46732801155093)) (node (lf 4765294659) (lf 1130534357481406472) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 999880487445544980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439)) (node (node (lf 18143888236565) (lf 8633886968994110799916) (lf 18143888236565) (lf 18143888236565)) (node (lf 120960239378628) (lf 138000520839210) (lf 120960239378628) (lf 120960239378628)) (node (lf 131957436268774) (lf 90164919877668) (lf 131957436268774) (lf 131957436268774)) (lf 3408255)) (node (node (lf 15637733513) (lf 9371954894725486215220) (lf 15637733513) (lf 15637733513)) (node (lf 9076798002144061571270) (lf 7674521149379438624776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1693419988264484952) (lf 123157516910646)) (node (node (lf 1387137825643986964) (lf 9371999934020294885434) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195735) (lf 1044916484389896204) (lf 123710025195735) (lf 123710025195735)) (lf 3195157) (lf 139653412798566))))) (node (node (node (node (node (lf 286727) (lf 136355548954736) (lf 286727) (lf 286727)) (node (lf 1499191) (lf 8855464088253328293964) (lf 1499191) (lf 1499191)) (node (lf 1144037465621479638) (lf 82468338319372) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277079)) (node (node (lf 99516339658901) (lf 8855392002071987912728) (lf 99516339658901) (lf 99516339658901)) (node (lf 46734412128323) (lf 137999849668620) (lf 46734412128323) (lf 46734412128323)) (node (lf 66528037642343) (lf 720658408717680662) (lf 66528037642343) (lf 66528037642343)) (lf 3342663)) (node (node (lf 1279039888305635340) (lf 8264961094718503436332) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5436465227) (lf 138002668585002) (lf 5436465227) (lf 5436465227)) (node (lf 7584211049) (lf 7969786163542802956324) (lf 7584211049) (lf 7584211049)) (lf 94568200896536)) (node (node (lf 96768164659336) (lf 9371972909123995729972) (lf 96768164659336) (lf 96768164659336)) (node (lf 53332287348821) (lf 74769609474056) (lf 53332287348821) (lf 53332287348821)) (lf 1121531563521933528) (lf 136351656640566))) (node (node (node (lf 188423) (lf 8855211858086892765208) (lf 188423) (lf 188423)) (node (lf 1107989974220161190) (lf 8412724221582542372950) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709890961569) (lf 104457765732364) (lf 123709890961569) (lf 123709890961569)) (lf 3293473)) (node (node (lf 12215058583) (lf 8855446045267516456984) (lf 12215058583) (lf 12215058583)) (node (lf 12027736550504854511622) (lf 1130512368188047382) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175145189) (lf 972865486348091418) (lf 16175145189) (lf 16175145189)) (lf 3490135)) (node (node (lf 6375596055) (lf 8855464070661142249516) (lf 6375596055) (lf 6375596055)) (node (lf 12396716473473078771728) (lf 1130522266477199422) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1666396739890462770) (lf 936839987327483942) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98966515908636)) (node (node (lf 26941055131661) (lf 8265096208204882935862) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709622509721) (lf 747672309900558344) (lf 123709622509721) (lf 123709622509721)) (lf 141304358887647) (lf 128656551526476))) (node (node (node (lf 253969) (lf 8264961083723387158552) (lf 253969) (lf 253969)) (node (lf 1414164371814629418) (lf 9150666044325327929434) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7047258211) (lf 130849266286604) (lf 7047258211) (lf 7047258211)) (lf 3211569)) (node (node (lf 2214797321) (lf 6641602571436743295004) (lf 2214797321) (lf 2214797321)) (node (lf 14027366537) (lf 138003608223770) (lf 14027366537) (lf 14027366537)) (node (lf 16779141346) (lf 972881979022753818) (lf 16779141346) (lf 16779141346)) (lf 3490145)) (node (node (lf 3422871587) (lf 9150404814656219037748) (lf 3422871587) (lf 3422871587)) (node (lf 14698602707) (lf 138003608223818) (lf 14698602707) (lf 14698602707)) (node (lf 2040053) (lf 122052099522602) (lf 2040053) (lf 2040053)) (lf 112161729380396)) (node (node (lf 3154468903) (lf 8486529194683838267446) (lf 3154468903) (lf 3154468903)) (node (lf 50033349713947) (lf 7305793433487435923464) (lf 50033349713947) (lf 50033349713947)) (lf 3162371) (lf 126458199326806))) (node (node (node (lf 5436088337) (lf 9150422813661565763608) (lf 5436088337) (lf 5436088337)) (node (lf 12819325111) (lf 137997836304392) (lf 12819325111) (lf 12819325111)) (node (lf 108203214782563847118798886) (lf 8191075026037589147668) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875)) (node (node (lf 32437673631771) (lf 8486457122796149047324) (lf 32437673631771) (lf 32437673631771)) (node (lf 12175328519692063703115) (lf 1130534359360454692) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 69826438324327) (lf 792721500313878560) (lf 69826438324327) (lf 69826438324327)) (lf 3252619)) (node (node (lf 10847144907794593103878) (lf 8412679166894570913844) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 65426780905495) (lf 999873890375270408) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130791) (lf 972881979022852158) (lf 16712130791) (lf 16712130791)) (lf 123157382692916)) (node (node (lf 1466419) (lf 8486484160886587736122) (lf 1466419) (lf 1466419)) (node (lf 14832738461) (lf 738671705165299724) (lf 14832738461) (lf 14832738461)) (lf 3195149) (lf 136354475212896)))) (node (node (node (node (lf 9518817198302440767492) (lf 7895909108658213191704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4228309015) (lf 9150666036628746534988) (lf 4228309015) (lf 4228309015)) (node (lf 1843297) (lf 2818785292) (lf 1843297) (lf 1843297)) (lf 3195163)) (node (node (lf 98966516727957) (lf 8412679151501408124952) (lf 98966516727957) (lf 98966516727957)) (node (lf 15369609413) (lf 138001997414412) (lf 15369609413) (lf 15369609413)) (node (lf 132506789404901) (lf 82468338483222) (lf 132506789404901) (lf 132506789404901)) (lf 3342667)) (node (node (lf 10738704532) (lf 9150404810258172526636) (lf 10738704532) (lf 10738704532)) (node (lf 5302214727) (lf 138004682096682) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 936838887815856164) (lf 62129856913457) (lf 62129856913457)) (lf 102264782405656)) (node (node (lf 127555161342088) (lf 9372026952319524274228) (lf 127555161342088) (lf 127555161342088)) (node (lf 53332287348761) (lf 74771756957704) (lf 53332287348761) (lf 53332287348761)) (lf 2056411) (lf 125356808634426))) (node (node (node (lf 9739988966106397196292) (lf 7527082313574408159256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9076653868811560468630) (lf 8634085152666482901082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9445746397716005126304) (lf 130849266024460) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162407)) (node (node (lf 1253401) (lf 8634103130781108699160) (lf 1253401) (lf 1253401)) (node (lf 14027382981) (lf 1130525562327777302) (lf 14027382981) (lf 14027382981)) (node (lf 16712081641) (lf 90164919828506) (lf 16712081641) (lf 16712081641)) (lf 3359067)) (node (node (lf 53328528777233) (lf 8855473077860397006892) (lf 53328528777233) (lf 53328528777233)) (node (lf 16175079633) (lf 1130517868833275972) (lf 16175079633) (lf 16175079633)) (node (lf 2007219) (lf 1071947978161864742) (lf 2007219) (lf 2007219)) (lf 117658213859356)) (node (node (lf 3020251149) (lf 8412679167994082541622) (lf 3020251149) (lf 3020251149)) (node (lf 15101272277) (lf 8781397851398063046664) (lf 15101272277) (lf 15101272277)) (lf 9445881521099734106302) (lf 117661971955796))) (node (node (node (lf 385055) (lf 8855256894083166552088) (lf 385055) (lf 385055)) (node (lf 137451705688242) (lf 8855491120846208843872) (lf 137451705688242) (lf 137451705688242)) (node (lf 128108474179749) (lf 5903633724897170210836) (lf 128108474179749) (lf 128108474179749)) (lf 3375413)) (node (node (lf 88520954929301) (lf 8043591149838238384156) (lf 88520954929301) (lf 88520954929301)) (node (lf 15638143185) (lf 137999447048224) (lf 15638143185) (lf 15638143185)) (node (lf 876589) (lf 108856617779226) (lf 876589) (lf 876589)) (lf 3457383)) (node (node (lf 55528894341157) (lf 8412634130898297126964) (lf 55528894341157) (lf 55528894341157)) (node (lf 1531272257522515988) (lf 1130534362313244752) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023543) (lf 1071978764487606314) (lf 2023543) (lf 2023543)) (lf 123156845821996)) (node (node (lf 7449468967) (lf 9371972910223507357750) (lf 7449468967) (lf 7449468967)) (node (lf 137453853442267) (lf 8781541966586139164680) (lf 137453853442267) (lf 137453853442267)) (lf 3252619) (lf 123159932829786))) (node (node (node (lf 1812127763) (lf 8043699234030272217112) (lf 1812127763) (lf 1812127763)) (node (lf 12819243169) (lf 1130500272620437512) (lf 12819243169) (lf 12819243169)) (node (lf 128108608413863) (lf 81368826855444) (lf 128108608413863) (lf 128108608413863)) (lf 3277119)) (node (node (lf 32437673615379) (lf 9371999917527620468764) (lf 32437673615379) (lf 32437673615379)) (node (lf 5436448843) (lf 1130512369261789222) (lf 5436448843) (lf 5436448843)) (node (lf 110621361574202983892762670) (lf 936836688792600608) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3449251)) (node (node (lf 15503646887) (lf 8855419039062914973748) (lf 15503646887) (lf 15503646887)) (node (lf 119311441748167) (lf 675614712641273864) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 8560262132181328658494) (lf 17114783959) (lf 17114783959)) (lf 131953475846196)) (node (node (lf 12282405043) (lf 9371927876426256826426) (lf 12282405043) (lf 12282405043)) (node (lf 53332690034767) (lf 855765297221763084) (lf 53332690034767) (lf 53332690034767)) (lf 3162383) (lf 131956697071716)))) (node (node (node (node (lf 4630585349) (lf 8855139800492854706200) (lf 4630585349) (lf 4630585349)) (node (lf 34638307581975) (lf 8855419056655101018196) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287299617) (lf 87963749056524) (lf 53332287299617) (lf 53332287299617)) (lf 3326235)) (node (node (lf 954862087519273109) (lf 8265123213309972791320) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1630279) (lf 138004682096652) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 8191210135125922136086) (lf 136905372803303) (lf 136905372803303)) (lf 3342673)) (node (node (lf 2214846491) (lf 8412634126500250615852) (lf 2214846491) (lf 2214846491)) (node (lf 7449731143) (lf 138000521052208) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074449) (lf 91264431505446) (lf 132507192074449) (lf 132507192074449)) (lf 123155503644696)) (node (node (lf 58827831877675) (lf 8855274924974350483510) (lf 58827831877675) (lf 58827831877675)) (node (lf 12691900407449987498068) (lf 720650712136286216) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 2105565) (lf 131953878499386))) (node (node (node (lf 1188963496839159814) (lf 8486313005409049673752) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 8120606745) (lf 8855464095949909688410) (lf 8120606745) (lf 8120606745)) (node (lf 7181475939) (lf 104458571202572) (lf 7181475939) (lf 7181475939)) (lf 3309863)) (node (node (lf 48930482233367) (lf 8634112137980363456536) (lf 48930482233367) (lf 48930482233367)) (node (lf 14564335815) (lf 137999849668634) (lf 14564335815) (lf 14564335815)) (node (lf 1925227) (lf 999890383049900058) (lf 1925227) (lf 1925227)) (lf 3539291)) (node (node (lf 10805813401) (lf 9150666019036560490540) (lf 10805813401) (lf 10805813401)) (node (lf 6107603027) (lf 138001997447238) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1071953475719790634) (lf 2023603) (lf 2023603)) (lf 126454307012636)) (node (node (lf 11812577444) (lf 8486484158687564480566) (lf 11812577444) (lf 11812577444)) (node (lf 14564368537) (lf 74771757088776) (lf 14564368537) (lf 14564368537)) (lf 17249067233) (lf 126458065109076))) (node (node (node (lf 1140957193) (lf 7822257240352062128152) (lf 1140957193) (lf 1140957193)) (node (lf 34638576148527) (lf 9150666049822886068324) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099005867796758692) (lf 855765297221812244) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3178809)) (node (node (lf 119307817394327) (lf 7527091322972686172188) (lf 119307817394327) (lf 119307817394327)) (node (lf 1044949476048404616) (lf 137999447310368) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 827469) (lf 122052099522586) (lf 827469) (lf 827469)) (lf 3285391)) (node (node (lf 10773348927598900822020) (lf 8043735278220454035508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9003002018649834406084) (lf 1130534363252768862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 936845484885622832) (lf 8121147447) (lf 8121147447)) (lf 131952938975276)) (node (node (lf 1369121227842879504) (lf 9150639002936354357302) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832853205) (lf 1044909887320571912) (lf 14832853205) (lf 14832853205)) (lf 3350935) (lf 128657491050586))) (node (node (node (lf 1220629) (lf 8633995044390051610648) (lf 1220629) (lf 1220629)) (node (lf 17181425840) (lf 1130517864806744072) (lf 17181425840) (lf 17181425840)) (node (lf 9076870068535266394278) (lf 855765298027413524) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457347)) (node (node (lf 10404368998033204142098) (lf 8264952087519248678956) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 5436448837) (lf 1130525563401519142) (lf 5436448837) (lf 5436448837)) (node (lf 140203773485287) (lf 1071944679626981408) (lf 140203773485287) (lf 140203773485287)) (lf 3416479)) (node (node (lf 15637733541) (lf 8486511179185817124916) (lf 15637733541) (lf 15637733541)) (node (lf 135804250415255) (lf 7231799291609604079624) (lf 135804250415255) (lf 135804250415255)) (lf 16577650871) (lf 112162400469046)) (node (node (lf 1482805) (lf 8855473085556978401338) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 936830091722391564) (lf 69825364451415) (lf 69825364451415)) (lf 3293455) (lf 128658296356966)))) (node (node (node (node (lf 2483200005) (lf 6862963498122637312024) (lf 2483200005) (lf 2483200005)) (node (lf 105015642742935) (lf 8855473099850629562452) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401054597152) (lf 90164919828492) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178785)) (node (node (lf 84023517438318590189256710) (lf 9371927857734559154200) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 56630687948871) (lf 1130494776001740822) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 8781695096670051434518) (lf 16712016103) (lf 16712016103)) (lf 3490133)) (node (node (lf 2080595991) (lf 8486466138791496826924) (lf 2080595991) (lf 2080595991)) (node (lf 62128917192781) (lf 1130534360165761072) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731804336) (lf 8191210143922015158310) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 131951596797976)) (node (node (lf 10994736881380318609451) (lf 8633995060882726027318) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14564384981) (lf 747672307753074696) (lf 14564384981) (lf 14564384981)) (lf 1720444884563640414) (lf 119860458373196))) (node (node (node (lf 9887652997286160605188) (lf 7527091320773662916632) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 171531867422744) (lf 9371981937213971415130) (lf 171531867422744) (lf 171531867422744)) (node (lf 15504023779) (lf 114354578604044) (lf 15504023779) (lf 15504023779)) (lf 3244331)) (node (node (lf 18143619751945) (lf 9150638986443679940632) (lf 18143619751945) (lf 18143619751945)) (node (lf 14564253833) (lf 138001997414426) (lf 14564253833) (lf 14564253833)) (node (lf 61030076604459) (lf 118753161723930) (lf 61030076604459) (lf 61030076604459)) (lf 3342687)) (node (node (lf 123156108116120) (lf 8264961099116549947444) (lf 123156108116120) (lf 123156108116120)) (node (lf 6107586627) (lf 1130531063107223622) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 108856617779242) (lf 1859795) (lf 1859795)) (lf 139648446742556)) (node (node (lf 3288719403) (lf 9371927874227233570870) (lf 3288719403) (lf 3288719403)) (node (lf 16711884953) (lf 7305766411889671651336) (lf 16711884953) (lf 16711884953)) (lf 2105593) (lf 139652204838996))) (node (node (node (lf 2214731785) (lf 8412553050711841521688) (lf 2214731785) (lf 2214731785)) (node (lf 69823216705567) (lf 9372026982006338224234) (lf 69823216705567) (lf 69823216705567)) (node (lf 65427989127207) (lf 720657307058569236) (lf 65427989127207) (lf 65427989127207)) (lf 3359035)) (node (node (lf 972861642219094152) (lf 8855256896282189807644) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 58829979639883) (lf 1130494776941264932) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 1071978764487606298) (lf 62129856929895) (lf 62129856929895)) (lf 3424627)) (node (node (lf 125906229502117) (lf 8855392017465150701620) (lf 125906229502117) (lf 125906229502117)) (node (lf 1761367) (lf 74768535617544) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 8560262124484747264048) (lf 7986798679) (lf 7986798679)) (lf 102266661453876)) (node (node (lf 1450157) (lf 8265060181606887161914) (lf 1450157) (lf 1450157)) (node (lf 15101305037) (lf 8781650052977196253192) (lf 15101305037) (lf 15101305037)) (lf 3260681) (lf 125359358771296))) (node (node (node (lf 46731190509573) (lf 8043735262827291246616) (lf 46731190509573) (lf 46731190509573)) (node (lf 6644342851) (lf 137998775795724) (lf 6644342851) (lf 6644342851)) (node (lf 9076870067985174806694) (lf 8560262109091584475156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591)) (node (node (lf 18143888236557) (lf 8855247897879028072492) (lf 18143888236557) (lf 18143888236557)) (node (lf 120960239378628) (lf 138001460477994) (lf 120960239378628) (lf 120960239378628)) (node (lf 139654084813034) (lf 972867685371428900) (lf 139654084813034) (lf 139654084813034)) (lf 3441023)) (node (node (lf 11879620745) (lf 8486529193584326639668) (lf 11879620745) (lf 11879620745)) (node (lf 9076798002144061571222) (lf 8191029983444245594120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775456473) (lf 125356540198966)) (node (node (lf 99517816152213) (lf 9372026955618059157562) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202833862875) (lf 1071938082556772364) (lf 140202833862875) (lf 140202833862875)) (lf 3227925) (lf 1080992560946429959))))))
set_option maxRecDepth 524288 in
private def p25016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d2a48fc281054517362c7858b0a1905462c8858b02a209b2286c37b08190546003804d0a1a2c645758afd028a073c014820702ca18cc2e785f31516247c29e85310b9a015402c8ad102a208aa48fc313162d0546545858f0b1614ec2988d7716360c6402a805714de03541688151015117362c7858b1576048c08b8b1b1aee2b42286caeb15fa05140e78029040e059431985cf0be62a2c02e830d00aa373c55d8123163618dc2ea8685061a00a42c7858b081a0d7c1bd8b1508c60a9a003c04d0b22162c0dc80070a1a09b410f816f1c1a247c53f811f150114360268007039606e42c8858f0b1637dc1368207043e05bc286891f14fe17340d28a8502ea298c712830d06322a4c6bb8a94923f069c2e6c58d0b161d6c3aa84e70ea514360e585930b1e162c5458aa3004e247c6bb8521163201741868055125617c453785cd02ea05f431e8ae3163a06ac0a1850d033a24bc2738938923f2a8c0e58b1b063224ac48f8a6e9257009c00880570172381a48fcb1b1546164c29d85390a6214a40ba817d15c6147c2298b1d035624ac2268b13056a2c541c1836508b6247a003c04d15fa2a247058df700b607142c8858b1c5209b4103821f1542001c71281b114da05d45704e0b8b22162c136821f1c1538ae302809c9c53163c2c5830d06322c1c6bb8b0a9c4f01bc55c4e1580de3852712c02700c202e402a85ef0be617242e785d90c0a388e01780010139388601f81d70bce191e37a86469c3f16442c68997121a065c4ea4e1d9c32015270ace1500a9386e37386049c33181470bc6e70be538562fa8d910139384e2ea864a9c23383c56381271535383e08f8123155d377e00282a2800f07140eb8ddf0c8a001c01385c9154218ec0ce84bf1551383655d811f1545382e55c811f154138263798600925716342c58925125613844934e07805e376e02a8ddb0bb138161b280a29c071b5c3094e018b9e18cc1088de29bff07040148dde8bfb17f43174dfd823e02726fdc64503ad37e6379862e9bef164c13d4a978dea183a026c04d029b077c0dc404d961e01340a6826f163e069c54b4df38de619f26f8c60f1bcb1bd42f848fb837e01946f9414d95ba05346f88df6829b2c3c6e6814d043e2bec0e381450052081c56e8de5015e032c5a980a906e62d5c6ec88fb1bd701546f585f69bef2c3c6e6814d043e2bec0e38145040e2b746f288fb1bed1cae2ca85910b1a044c39c81970e5537de01481651beb04c431786f30c3d37ce09880551bb6187a0a6cdcd040e2b746f285930a7a14c45588027016a08ac13d814d013a18042e4861f1be204c402f817914f937c656580ff152d37be2e785dd006d37b630386d70c69378604e802f15cf18042fec6f30bb1114637a85fc809b163c026874c82a30aec1be404d961e013422887510b1616342658934809b01342c8858b04da081c10f8afb005205140e381650c5e17243228ae7163e05440eb4ae784de2b742ca8a9702262b2c07f872491f72b7402c8a9682a32c7c02d8a96829b01bc565404d9bda2d5c558804d08a21d442c8858b0a7a14c412a826d040e08ac0b78acb00de05440a68b490b1a0b843aa414d80de05320a8c0270b1e162c051809d06be02d405e84071bc22b720a6c0270c02180c2e485cd0cae172c6f7816111f60544573814d001d37be29e81f71b2e08e40ba80b914f905460b088fb02a22b9a47dc239047623ec05e84851ba137b65a483c5159537ae0b28de98baa18da6f3c63700aa17542fb404d9bca2b74137804d163d379608b8aca809b16442c5826d009e011c0eb86450b9218bc33e804c9bc705140b2404d840e0144027804d0b1e162c565811f02462ac45ab821f081a2bec1af837b02ca2d0400682a09bc3108c5a94ddf83ae01546eec6451bb71bcc2f74dd986222d226eac5930a6214a42c1445188a2164c29885290b0612a4228c4ad08a137462a885a1143328642be44519ba2164c29c852908a21d646ea8757058614726eacb590a5214e42288531090e1d4c15884749ba337442c68dd5095212944998dd7899224da6eac5930a6214a42c087589ba705746cb4dd196a615ec2568b589b9f14f4298822a9b9b16442c5826c9b97164c2c6858b03ca140c28f4dc98a960a341f183569b8f15942a384b51b353716096841a9b8702941154dc181da04126dfc5510b4536f62a681ef040536ee2ae85a29b7310646dbc69b0dee1b0a6dac54b06860e841f2808906b136ce19b834e9b630cd46d14daf8ad20ea46d6c5bf0b0b151c2c246df8dbe149a6d5c6190d3b1bbc34e44978a8e125c2b385828d5f1bec3574da98a8e12bc2c04da786d2369634c86a38df61a8a328c6ef0ca1368e2b1838f01360db2295c5390a5628a26d0c4191b3f1bb437786c49b3b15242284d9b8b66160a6ccc3df027d07fe0ff808e9b2f153410045898b7a16226cac62f0de61912129c59104a519a637986689b27162c2dc85989b1b10146c683809b231b5c3034d8f83e208026c6c4050ade10226c5c5330a7e0dfa6c4c5bf0b11361e2b38586864b0c1c1924d8587e210726c1c3c30b1635dc53d4d81877216226bfc5470b1135f62a385650b0935ee33e86f30d2129ee53a83c514f535e62a6815d08ad35de212840894530f9c2cc4a198dd21be637d86f89423284450c8389145128461c683911421) (q (ReplayFast.packedGroup 6 0x81c100858b0b2209b455e424b8496080655c825503262984100825f1316068c294853d0a62164c2c6894313b205fc0b9818114ce089c55b8583159200946f189d704f218dc11b857b0d7a2134562860901ae036c54c8a9a93b3164c13b49438b2609dc294853d0a62164c2c681730302089c2c18ac91286275c0f2815d1c3e12244e4498b956a06ac540420184aa162c2c689d91c522ad40d28abb0a5214f429c85310b161634113820102f6262c229814f14a938a612a853d0a62164c713c22702e609da530c25b14c209542c9827702e6083455b4a618a5214f429c858b0b1a2ad46cb898b029e295422984ab04662982125c249049607b40f581931c4e299c54081ab034e2ad40bf8aba9c4f2af470bc0251c1a09bc559805f018e08e432e865b0d7a1b5c2f08635005e378c00a8ab702e62ad2706cabb034e2a02705c58b0b1a145c27f4e07957212fc5604a7b94f6299a702c58f0b16164c2c68d770a4613fa6ffc06f14b12d465a881d3008a162c2c9858d1b9e140c27f846b031e37de15d85229bbf06fc0e08ae89b9f14e42988dcf094211ea6e7c58b0b1a140a6c1c50509fd2d460e980450b1616342c8826d02de140a5a5c02716162c0c71381271c092cfe1888af08933140c27f84990a45142e2858a9b022e2a7254cc09d00de01ac54c4b3380aa379431e4b0d8de618ea56fc0550baa378a543c6e70c6529fe3118a5f8dce177224dc0290935296e1898af094b3009c02a8e190145293e37d865e945b11742318b3e943f08444e84689833a172631d85c91bf5173e0a081668a17046408f8ab2808b011400381d88937004c01741d98b22162c29e8531045609b20eac50b15e1011600381d9008a2bc20a8c6f50bcd01160268007008a07640ea81510b9e287c24d45cf809a142e2318b368857081c6f141d983aa01140a88007009a16542c9858f0b1a162c25f81d9156e11742318ac9157e1734563850b057214845208a5f07ee0fc45168a4f06ea10aa285c51105722b0a0ecc04d03aa12fc189804502a2071400381d90b9e2bdc2e68a7f15de116c1408af90352142c52d81db0c8a17243448a5905d1296e2c7858b00ca01a45668d7715e529662f7863b033a067c0a180f115be01540c1806114d5076602681d502a206a40ec4a2b967217345a641d9828a12fc0e2819d0c761724322850b03b1173e2c9858f0b1a162c1e28a4509c62904259851e83ab01140268151038a001c2c7858d0b162ba455c802908c62c0c2e685cf160a2c2c1898123078a01542f785c90c8a077427184df148901160268151038a001c02285cd03aa2ba45858ab9063213b62e68b0b024600a427680550b9f01a40308b07057629b2276c0290b22162c2f985cf0c6605ac103826c83ab01142e6804d02a2071400381d5093612fc3ff8ab709da2bda3ffc029028a24bc0ce86310fab1bd431e44ed809a001c0a8804503aa126c25f83c50b1e16343eb449b8b9a2b045788b4702460c646ff806900c22d0c15d8a7483ab17340e281a7093607542768ac115e22d1c0918029125e0c646f345d59c2e18ca276c58f0b1a12fc54a84ed005228ac3ea44ed8626175224dc5cd038a287c18984bf09da1b542e7863309362bdc3fac029125d126e2c9858f0b1a1ffc28f849b0fea296451d47ff8b1e16343ff8a4114b324bc515c3c5156d287e0d38a90927335dc13d48b989c228fa2eaca8715022a54599892e872b16442c6858b13f213844fa4045800e29fc298853908fe01340a881c50b2616442c7804515122ba4581805b062e17545368039072a14845838511147a28ac4fb43958b2a164c29d85310a520b4c16382d10a3e2c342c08b0906ae143c50f88b9072a296a2eac011162600cc0b385d9001a172433e82a2808b001c298853908fe01340a88939008a175401c8a58808b163c2c5806500c2016c5418a631aee011249cc93900d2016c54945d5838a163c2c685d70baa01940308a6914ce29d46c184bf1475175e1898317166d175653f85910b1e16342ea8aef157e2cdc49784bf0c6627d451d85cf01e22cc22eac5d7125e18dc58985d514ea1a1448f45d78b22163c2c68ab715e212fc14089f514760a8c078868700aa175c2fc4b138c5e18dc2e485d50bb21a145894b338c66048c2e78b318be60152597c0550bde17cc2e485cf0bb21a04589cddf00652b8e02a82a30be62b463738680945716442c5826d040e077432285c90bde18bc02a816b1455296653f85310a7211fc0e285950b2614ec294893905a60b1c168851f06ae1604568850f1172296450f8a5b0c8a0e542e48af50c5e24ba568ca7f167e2ccc57c831704fa24bc1518a858c6e1af4342493994fe14c429c847f0b26148449c4a598b22163452c89f7032e076a53fc02900562bba49cc1c50b22163c2c68939061a144452c8a3d13ee065c0ed86450b9217bc3178055125e28ae0788ab692732bcc59c892f062e18dc2ea8685054624ae1408b42808b01a402281c512562bdc5a6892f05a20b4c3178b5116aa17242bd850f0da21232495c069008a07142c9853b0a6214a4495892f15e62bbc16982d115f2160c57a837d0af60d84515492f828a059a495c0690096011431786370b921754368868512562ce416882d316762cfc2bd850f091924ae15182a704fa0d8449582c705a22cc2495cb2f0596) (ReplayFast.packedGroup 6 0x145c58d8b0b125e04847078b2904da087c0c7492f837e01842c5858d0a0611640128b2f167a391c57b8145125e379c31982df0dce18fc0d04b2f80c20c3c597468383b22d3403180250b1616342c884ff0a0a2c2c341804f0242383c08b8b2915b609b41378207043e2c6c57b8d9583ba36546f146838b161634281845903b22d1c1838063004a16447528b2904da1a0c48f8b3d1c8e2bdc0e38e6e923f0c1c012891e9d4b162c2c6850308b20c1c0318025039201542f885f30dea1b9c307863d0d0218cc1708ea1167a391c4978af69d4300941514683840e2d1c1838063004a1a0434186e70dae17cc3038055037e071c58d8af704de087c56d8e791d192a2e03080571515399e18a8e6684c71b9c33682628c9701542f786f30d220c8a0ecc3c5024600942c5858d03b213fc28185050a3611645828b1700c206fc0ee86490c961b9c35e86330bee24bc02a8af1062a3a6e7238b3683b3162c2c6850309fe03cc7508e9b078a048c2ca85930b222c8c7528b4303b209bc2178ad7082a1e320ecc5930a4611b40ec4eab84de2c5a751c58d0b1613fc28d8b170b223a8a750c3c501e6162c2c685911d4213fc28d8b05162e3a8e54881b9034e1d12750ce9b03920f1409180250b1616345a18063061601542f785f30de61b9c34886810c6613fc281850508b239ec59b8e47125e2bc273dc30b00c6009419383ed054d03ce07880ed01e63a8c7508aaf0b1616342c88ead165209b41038e7b15b609bc58d8b0b00c202e40df8dd90d7a192c754c4ff0a0a0772750cea90b161634281845909fe146c75083c51d4603c45918b1700c207647238b05166e06fc18a8b2e9d533a841e28ea301e603b4078858b0b223a345918b4304da0c2c1038e7b15ae09bc58b8b05037e3892751c0f1004a162c2c685911d523ab4594826d040e087c57b8ea309fe140c282851b08b23aac58d4ea38b1616441368207004a2d340318b47169a0c1c7518b0a9d5b090c5854ea9804a162c2c68591078a3a84741826d040e087c75484ff0a06141428d845915e22c5c755c0610382397a754cea1078a03c474d8ea596860c2c7524ea78a7214c42c5858d0b22382c1368503043e11ea752c0250b1616445918b4300c609b4103821f15e23a8e0e38ade9d43090c7404e9f8a063a7622c8de69d370f145824e998b16163427f8e47162a146c59c4e9795fa146c5834e95848603e2749caa515520b8473e4e458b3a3912748c5f900a93a3e12182e5897e0b841724e8d955e0f145544e8b96ae0f145a44e8995620c4c5544e879606391c7424e439c8607240e58b211c8e2cb2721caff1606391c7214e85960a0c4c5874def9bde18fa73fce431cfd3a0e59483c516453a0658283c5161539fe57f81cb1659381e01280b3013d2b2e0c98e07159539f625f82e89c87072472142e5833e136c1724e478b16163472342e18392090c005800d01f20b840d04b2f804a2cba715c0b300de1b9c7154e7b816638a273cc0b31c5d175e2eb8b41061e2d2273bc5ef00a917762ee86e70c92077273ac025006d39ce72481c315fd39c655c8e6f828a379a736c3111581377602a8ddd03b939ae58e846b162939a673481cf03a22bb2734cafb039a2cb2733c0550bde1bcc2ec80329ccb167412182629cc712fc4f44de79bce059a730c0b91bc1397e72d816a9cbb12fc57f4e5b9b2a077272cc6f70dbb1b742934e57817238ba72ac58b0b1a394e0f284fe9c9b00947264e51848609826edcddb006d393e1af840f080d393600a802e9c9700940184e49839206fc5884e4788e6140a722c4bf168d390e0e88b0e9c83164c282851f08e62c0c58a8b21039201840ee4e23882a0c9a6f0c0251bb21af431b81650012000c6f04dd9804a17843048e2286330c646ec45d58baa05aa6f2c6d70cdd172e00780551bca172a71fc6bd0c8538e671c8aca9c7b1a041504e3b86e602a271cc243161d1a1e33986869c6f0c244964e358be201526f8c24300aa37c407a4e3395fa090c5884e3194fe04c2556c0b71559298629c85310b1616345304e2f80de0272716c24303350cee19d83ed0791198637e86f70cc138a6012805f023204c404e8e1b0c45387e36b86409c2f0d7c2038ac69c1b06746e5c03f15b3190c35e85ec959309bc55d4ab58d7a174a05bc0b7153a032453240b7817602dc5344aad955a2b640598a7895330a0415049358a3613fa358c6f70d611bb637786ec925b17dc02a49138d4e1b24380469b8dee1a6a294c59304f1064e0c989d903262d4455d41938326244c2c5859104da064c49a89130a5214c42c9858d03be07944988ab9153205ec0b78583159224b424389329533162c2c68ab7038e1ffc22c84e309f6013249ac58b0b1a077c49a491383be2af448985290a7a14e4298858b0b1a24d412d890b03ca24c4113817302f605bc5648453125a120c49249138b1a16440ef891294c313fc23b49d78dce18cc6f141938326250e2c685910f29197e22c824b83ba141427c4193957206b40c942018ab60fd42d1419384022ae40c989430496197c37d864f0b16164455a89d704da087c55b80291bc618dc35e85e114c209bc0bf8ab314ce031c02f8e17005e07ac00981fc94c3383455c49d78a7a14c42c5858d0b2209b4115816f02ee05cc6e584fb008908061008abc93172c8c1898b2c9287))) (q (ReplayFast.packedGroup 6 0x140c28288e188b235ea074c29703a203cc0128519125e0c5c5968ebb1d561a0437385f300aa045c0748ad70bcb163c2c58d7704de2c92074c1d1052e14644978317165a3aec01280f31d561a0437385f300aa03a407881170cfa1bcc2f285950b1e162c2c68591168a29fc008804105ba250c4708d7702253aae18b82970b1e162c206835f004a3aac1408eae9d77072c0e78ae89d570c5c75d4b2d83a20a5c28c892f1d563afc01280f30b1e162c206835f0812103c0e882970a3224bc7558eb5062e14c429c847f054e0e5433e80f101da1bcc02a861f16593afe14b81d4872b0c5c1ca8d7b854e35ec1934eb5862e0a5c2f986e70d023abe0ea82a69d57074414b8519125e0c5c298853908fe163c079858b0812103c206835f004a0a04150867d0d021bcc373861f0d2217cc193832105ba3a1407880ed00aa2cb60e78b2c9d0b14142c5858d0b2227f427189f6880f17cc37386810bde1bcc34880250b1e162c140891f0542118c1af8aeb080e14447424e4f88c619bc57549f78b220e544fb4693838a073c57545e780220a0417880410bd2179c37386f50d021a4c72741d181e60744737c05f00ae018c2c7858b152635dc5414b45852e163c29c85310b1616342c8851908fe2d146bb8ad715ba2b3425f8e14968b2d0c5a784bf128529fe2c7858b152635dc56745198a7214c42c5858d0a310b96307863d0d160b924a1c2970a7214c42c685911cde2bca170ceaf09fd07460e8812101e600942c7858b05c21034204835f081e29fc4a18b370b9a0dc45548b4500de02ec04f86010de6187c7558e4716920c345a18d77026a2b5a755caa903923ad4578494383a20b8412182df128539063008d770de62b74556861f026929fe2c7858b0812103c0908025061e0c245a18d7708422b5c5a280c9064b00dc53f813485c307440e4812101e600942c7858b00aa17c42f986f50dce183c31e868b0c0a0b8419282e5166e1734554840d00de0d7c1b8809f01762d12192c2e103a20724090802500aa17cc37386050bde1bcc348864504aa03cc2c7858b081a0d7c5588aab15ea0c9474f8b370b9a2aa2555c58f0b161024207858d09fe140c555846d1c812ac62c7858b081a0d7c0128b4115620dc4037809f01762d4a555c1d30b16163474c84ff0a0a0c9a192c58f01e6162c204840f081a0d7c0e881c90242009402a85f30dce18142f886f50c7a17bc379869104860fac2c68af5028a068416e8e9f15623a7427c8505064a0cbc515ca2b15553a760128e9c95632d042e68ab09d3f048475544bb804a162c2c68e9e85c307440e48121004a01542f986e70d0217c437a824301e6163c2c582e1081a0d7c150863d001a12ec0d04ebd804a3ae6002803285cb090c0e4812105c93abe281846d0a453a8e1068de285c307440e48121004a01542f786f30d22090c079858f0b1616341708b4909fe3a8c204850516863a1620783268a3313fc281851908f50b860e881c90242009402a85f30dce1a042f886f50c7a183c07982e11d75393e012858f0b160a84727832083a303cc7578e851d72074409080f3004a163c2c580550be61b9c3408605160a3af458185cd15421034037835f06e2027c05d8b089d7b0a0475dc0250b1e162c75d4af5804a163c2c58aef0b9a2a7c206806f06be0dc404f80bb15e93aee206835f05413ace0e88121004a01542f986e70d02163c2c58b0515d23aec58185cd1d662a8275dc0250b1e162c140846305520d7c2064eb981e63abc5874eb3881a01bc10b835f14b13abe09080250b1e162c2c68409081e3abc72384ff16063acc2828a990cfa1a0437986e70d2217cc193805503863a5a757c58f0b1610340908ead1d623abc75985cd06e22ba45848aa11d6f02ec75ac2171bc13ace581830f16093ac60e181cd15d53abe090802500aa17cc373868115322c0c2c7858b081a0d7c09085cd15d23aac5504a998b1e162c206835f004a2a645824ead8b1e162c206835f024214e4298858d03a613fc281851908f617345828ae91d2e2a840e683071d5701bc10b8a5893ff2d5c0e58317004a162c2c880550be61b9c30289ff15ee001c136826f040e087c73ccadb1cf22aba4ffc1cb062e00940a284631bcd19be2c585930b1a164418d85110a4227fc27389fa81e719bc079805715293a3e57b8b570a7214c42c68591167a39be23f8e1588c627d2079c0f30cde2d5c5a38313004a162c2c88e6f16522c2c0e58e8f15ee001c136826f040e087c56d80c71c2238547464e8f81e619bc5ab8b0b0396011456fc0250b161644137826d15b6081c08b8ade9cdf03cc3378b570626009409081d100aa17c437a860f0c7a1a2c7478b0a9ccb068400480f484c7098c3404e0f818e04d2596caed04de2b34063813091d7163427084e3072a03b4475492f809a2cb2337c0f3078a2d2418c8123004a162c2c88b050396383c591826d040e39bc02a85f30bea1b9c36b86050c6619bc732892e9cdf017c0308eab15ad383e7078b049ccb399400349f9969214e4298858b0b2211fc0ea89f89ccb087c1378e8d1cf22b5a707c58b0b22090c2ce879a93e72d0c2ca858b0b2616442178ad7082a27ca497c1cb0b161644578892f164609b410380251bc524be0e581231cc91a0e01981d994be18fa079c68303b22d1c079802d0b1616342c884ff0a36) (q (ReplayFast.packedGroup 6 0x27a2074c36113160c3418380e91691262e5808aed06c200c4012858f0b16103420480e906be103c734892f164e163c29c85310b16163414b898b08c611fc33e8a3f14761bcc2708e18965b1bd43454b0186c200c4580830d060e101c5a44b0182420d8401880250b1e162c206835f080e39a402a85f10be61bd4373860f0c7a1a2c340860513162c045588af50b9a3a7c7498eb29603163c2c5840d06be00c42038121004a01542f986e70d02262c2f786f30d2210242078321166e0bc4547498b804a0742203c58f0b223ab41fcc2430f150d860188025072a0d845948aed02462c8c1fc8e69125e01542f785f10de61bd42ec868b1d7a101a1fcc58b0b1a140c22c8aff038e24e21cac30b060e2d1a1b0c3610062262c7348b2d0242009402a85f10dea183c2f786f30bb204840188025072a0fe412186bb81f2000401943f98bea1b5c35d85f10dea1a2c0908031161e2c2c2ce83f908222c1458482e305620bb45804b2d8b1e162c2c88b3d168216744f782431605262e0908031004a163c2c5858d0b22146427f85030a0a11644c58af715d20724121805513de17bc15586f313c61a441fa8326931704840e68939804a01542f786f30bb200cc0018de6880f39f457f43958bde1bcc2ec8ebc86c300c4012858f0a7214c42c5858d052e0c2428c8e6908fe0d845948aed125e048c2318055147e28ec2f785f309c21bcc37386910d020c9c1fa81d086c30a5c28c8e690612009409080550be61b9c34081d10be61b9c34085f10dea1a2c29882970a7211fc1848031072a3a841b081d508c639f457443618be61b9c3408309006214c414b853908fe0e5475085f10dea1a2c5ab8b4915f60d84171846116a60bb45ac82c916690e562c7858b05020a745a38b490b3a28fa0e8c29705420a9c14081d5169103ce29e8531044e02aa05bc1210062002c14080f904862c12018c0f31cde03cc2c585930b1a02dc2038031000e140c2368e0504f500c620380b7006207445908b111c8e39cc4c58394880f02dc5a280310b1e03cc2c58409081a074401685950b221794203826d043e24e42108aad01c21c3c08980ed0e0924e62ca859316720dc4218440783a600c405b8b451d3207444c58e4e816f02dc203893909ba011249cc407168a00c42c780f30b16102420681d10b2a14f429885910bca35ec210826d04560dec0528ad516762a3c08980c901fe1c12203c0b709ba07444c58dda816f2d14018858f01e6162c204840d03a224bc6ff80b705be2bcc58c81c10d250b7e2c5858f0b2624e205bc0f303a2163c2c5840d08122d146ff8031081e0d7c0168aed16422c945888b2d080e17346bb8ddf016e045c5918aa515fe0e5416f806f028a381c30086070de61b5c30f8641026603b40d04dff8b2a162c2c9858d0a3217941b884ff0a3610c25a2c0310b1e03cc2c58409081a07445a28e49125e0c346ff8007162207141ca4dff83a203cc2c7858b081a10240188b451c9224bc186831b06be16542c985911cbe09b41378207043e3afc553c43106e22c0c55381cb1bfd397e0e880f30b1e162c206840900622d14724892f061a393e72183949c9314c42c585910a76391c590826d043e38f61d18380968b0c6c07981d1168a24bc1868ddb1af6011270cc691064d376e73483949af7163c2c58409081a165429e85310b261644137826d08620dcc1154b27964217341b88aa5164e01bc08f80bb00aa386404f4b45863600c4079858b0b2616340748b4509fe140c291848108d639ac0e08aee968b03cc0e880e9063600c43498395060e2c8a349c0250b16164c2c6859104da13fc28182070a0a148c22c848108d639ac72f8aee872b00c4079858f0b1610340e88025164217341b88aa5164e047c05d8dda81d3163c2c5840d0b1a14641558502806303cc2c7858b081a0d7c20481d1004a03a41ca8693168a24bc003831716222cb420381c5022e032402a85ef0be61bcc37385d90d0200c400282a0968b0a5c2c780f30b16102420681d10a62164c2c6853b09fe140c757845908da148c70284211d7e0e047538b111c922cbc5914693872a03a40e880f3004a19bc49783171d561a4c34086e70be6015408b8045080f163c2c58406965b2c942108b268cdf0a5c6e745f980aa17bc2f986f30dce17643408eb90541101e5928d7715a50e56074858f01e6162c204840f081a0d7c0e8802506120e544a1892f000e2bfc58881cb0a220c9c34a86970dce19cc34085f9054e0154078866e872b0c24074858f01e6162c204840f081a0d7c0e88025165a24bc349839501e201542038eb4872b14c414b853908fe393c1ca4b2d804a250a074c2970b1e03cc2c58409081a074401285310b2214ec0748b2d0bca2d1449785d71d5e072c75f80551c7a2c8c6bd8b429d7f162c2c881170a162b4c75dc21f04d938f6140835f004a17cc3738e3c9d5f163c2c58409081a14c42c8853b160e2bfc6bdc42104da087c1c04b458b2a162c2c9858d09fe146c1d18430965b03a42c780f30b161024207840d06be074401285910612250c4978b2d16462c14137826d03962b5c103821f022e37fc5544b2d83a20094079858f0b1610341af8409081e250c49783090b1a164414082a10cfa1a0437986e70d2217cc19082f105ba2cb402a80f10f292cb60e58a8892870c242c5858d09fe) (ReplayFast.packedGroup 6 0x1764018800b0636164c29082e70cbe1a2e12184e88cbf163c2c58b0f0a222924193859d081e102458545e78a2202da2f2c31b0933002c2c585930b1a1262170c58b0b26163417045d7804a01542f786f30c8a162c2c68ae90cbe24e2275cb23097e2902274c031004a1aea173c58f0b1616342c88e33163e27a44f784e113d5032614b8b0b160a2a841408b4b06ca182c34382a0816f163c2c5858d149229042738a3c8167071c575400b8062163c2c5858d03a6032400580b3016e3a1c74c82e7125e1f7427487d685cf00c427540b781660a5c1878b43080e175a059c309061a0c1c74d8b488017032405b800b02423afc13785e503a1002e05b80c903a600c42ca858f0b1616342c8800b05ce09bc1368207043e3a6402680b30fae044c25f873115ae03fc54840b3959e2a84059806f1c5203fc54442e7801602dc06481d30062009474c8e4300aa17cc37386050fa62b7c17384eb8b1e16441fc42e78b1e162c5878a3f15fd03a62c7858b0b22090c2ce89ee801702dc06480310b1e162c2c88297001609541368207043e395402682e700de03a452d840d1d5e0d7c0e58a5881d30a5c298853b07d60e0c07442e7801603242c5859104da087c01880251542072c5548055151e2cb42f840e98b1e162c2c6806f06ca288451284eb14b1002e05b8031004a03a473f80550be21bd43458a9d001602dc54c80e983a600942c5858d09fe140c2038e9708b22c9449581c915c502de06480310b1e162c2c880b70242047c75f826f03a22a94206837b0f162c845468b2301ce179a05bc31b019216542c7858b0b26164405b825504de09b4103821f05ce03a44ff804d126a1034204835f154d24d60128b0b126a072c70e49ff8b1e162c7238b3d081a392420440e985ce02dc064858b0b2209b410f820704de095418d80310b2a163c2c983eb01d210bc4978e4715622b52173c0b70192162c2c8826d043e163c298853b052e28cc1738e5513fe0e562068e3d08110b9e05b8a33052e03242c5859104da087c103826f04aa0c6c01885950b1e14c42c9858d0a760fac074842f070624bc25d84ff03c61f5c0cb874c816f03240188025016e390c02a85ef0be61bcc37386450d22181417383950fa62b7e018858f0b161644555840d07f22b361af802516060dec1b88aa1161201bc05d809e9557163c2c6859116162d5c1218e63168d0e567238aab16790b9e01280c9016e390c02a85f10dea1a2c018839515320b9a1cac0c90062163c2c88e4716420fe458140b78062009405b8acd1cfe01542f886f50d162a74005c5f30dce1a042f886f50d16183c01880250b1e162c56f840d06be0a841ca800b1d292b7e0188b5716162a3c5a34acd92862b345944943804a163c2c5840d08120d7c2078942959b2c2c7528b46816f00c401280b71cfe01542f886f50d162a6454ecaff125e2a3c5914a998062163c2c585910f161f742ce8e38816f0c6c01885950b1e02dc546830316460976178879e816f162c2c6850308b200c4012858f0b221e2c3ee80b704ba015249ac0251cf103a60128935039601542f785f30de61b9c30f86051cae03a249ac025126a2b3c5508e2b0c452a3e1408e7c946703242c5859104da087c103825504de3afc0128acf14662a8252dc9ff161503a60748a9c946702cc71786010de600de2ec80368977163c2c5859113de27941fa89e285cf2bfc4978b23097e0bbc17343958be61b9c3408a9883a304840918b28816f17cc37386810be21bd4307891f1d4202dc59140c98a7a14c42c58591019209b411584bb072a0c6428c85cd03a10c6602683190626175c2e68b46872b0c6c6bd839489770324018858f0b1a28cc25d8af3080e2bc402687d7097e2ba225dc0c90b22162c298853d04da08ac13780310b1e14e472a804d151e045c52d840d06f612ec56a4a8f81923954547804c9467032413780310b2a163c2c9831b1af610bc5198acd15ee2ac620a87ce946709bc52d858b04aa16345198e53125d2ab60128aac951f16442c5826d040e00940e780550bde17cc37986e70bb218cc5478aad818e00bc00181649467073c01280550be61b9c3198a8f063609bc2ca8593085e28cc56f8b0a951f162c2c8826d040e09bc0128de3159d28ce01281cf00aa17bc37986910062163c2c5858d082a28cc51784e11c4517562ea805494b7048c08b8ada9317071c6f14935959e03a620a8e0e819303a40648b250062101c3e9c92f1646163c2c68e5d0fad12ee231847f0fa5101e2c5858d1269032607480310b1e14f4298858b0b1a048406484bb081a1024203840f1316175c2e68371045e3a245478a5b042e26fc27489b8951f00b42c7858b169e3904558498b852e175a25dc1d106322d5c1898b4683a3162c2c684ff0a362d341888b428193048401880250976101c73480550be61b9c340860503a23aac57a84bb01d204840128031080e39a402a85f30dce1a0430281d11d5617bc379861f0b1e162c204840f081a0d7c1f5802d1d3e28ac6bb84210192173454e8aad0269032656a8b3b019204cc07f8a8e83a3163c2c5840d06be00940e88ab08977048407484bb0062163c2c5858d0b22262c580824313d239144f74b01961600c42c7858b147f16743ee498b8062163c2c883f9161d12ee2c5858d09fe146c5798b07039a051425d4361897a)))) (q (q (ReplayFast.packedGroup 6 0x90c298853908fe16542c7858b0b2616342c880c9081210341b9843105a6065425f89f5145a2bbc22d8af8832b14c429c847f0b1e16342c88afb16822d6423089e713ea0b7419489e08193090c2c5858d0b22032425f89fd0b3a3a3a064c5310a7211fc2ca859316822d5c1e280c905a603a621780e9169d046e74289fa81d3163c2c8824301d2279420a8adc81e712fc74740c98b1e164412180e913ce2bec2308b588167001c2c785390a6216342c88a6b14e229d453e8243097e27a453d85cd08fe38545394053809e001c2c5858d0a52146428185cd00a602cc53340538556014a059c0070b1e164453d83f914e102864eb866c80a70354079404f808e001c2c7858b14da2c145748029009e2c3c18980530b9a1034581835f050204a415486850d7a05fc31b85cf15c1014e5878ab9160a2bfc2c7858b161616741e287dc809f001c536858b0b1a14a406a85190a060aac0544047808e07240e38aec808f032457f400b94c213ea003c00b000e162c2c8826d043e014c2c7850b1c22092c13780b2800f02840038ab71576001c0298047009e002c2c5858d0b22092c55c826d040e360c17340a180a6002c003853d0a62162c2c8826f04da08ac559811d158e173428c824a80a7097c02985910b16001c0c9858d04962ae40df8199032a2aec27f81e30e89014e005811b0b161644136821f040e001c560824b153602e40508abb1c4a0c3c02940a18b16002c2c8826d040e001c012858f04de101c5598ac3060e01542f785f30de61b9c30f8605026a028420784151c2d046e08d825f80c2017c005800715922aca08dc11b000e2adc0e38ab88237046c0038ac1156e097c1888307158e0b7c561425f800e002c012858b0b2201542f98ab90dce18cc215826c8237002c00380250a7a14c42c5859104de09b4103822b156e2acc08d80551caa0c6208dc5ef0be61bcc37385d90c662ab2005c00700162af2059cd7705c1002e12580070236014c08d800b1d62001c2c7858b15762afc55b8061016610341bd837115362b140928eb68167001c55c8145157601840188ac71cda02ca08dc00b000e163c2c5858d15762b040e1866f05c2140c22c8b2f023600c46bb8ab28017002c125c007159504a6587846315d1002e20380071586002c20380070b2a163c540830304ba2b02064c1cd15d1002e0038abd080e001c56180070192002c029ce47157d002e2c6858b080e002c281845900a607240038193004a16542c88ab715820c0c18382dd0f121eb412f8e70819316342c58407001613fc282850308b2014c0e48007004a0c244a1803100aa17bc2f986f30dce1a443408e7b158d01ce6f985d880a7001c55c403182522b1a003c007151600c4003805700be09bc5414031800e015c0188a8c806f2bb4497858f0a7214c42c6847f1642118c51d40318b22163c01883f9000e015c546800700ae017c0318a7f006e2c045874037806e101c4ec4037800e002e03180571525001e0058073008a01cc01b80070016162c2c6859104da140c27f82070a0a032424c816f00a60b7c12582e7167e2bda173c0251b29092e58b8311163503265838b0506220b7c5854037801601cc02280730b1616342c8826d0a0605bc2c6858b0016001c01b80c9037e092c17384ff0a0a009416f8af702463772173c2e115e5092e01b80c9037e162c039859104da081c012858d1bc618bc37986451d5103262c580730b2209b41038255000e00941258e47043e3abc0648b02849700dc005800700e62c1c705858b0b1a140c22c859104da081c01285390a622ba416f847b1bbe17542768e108167009402a85ef0de619142c5858d1d3a092a039c00b13b100de0058073008a01cc003800b163200942c5858d0b2209b42818afd040e116401b8e9915d60b7c0e38b1b0246175201bcb170b1616342818459004a0a5c1408ea705462a8c33e86f3017200da039c00b0062163c2c68591162e2bf47198360800f002c2c9831b000e01cc29184b300e70c341838b490b16163427f40718486085c4c84007801601c4022831b0016164c0388521000e00c4012858f0b1616440398e7f09d2048402a85f30dce18141738511016627ac5558243159a1032173c0711cfe0094018831b0016164c290807309d2048402a85f10dea183c2f786f30bb20b9a274c58f0b1a24bc57f851109d50b9e71c84e88167163c2c585110b3a2922039c31b0016164c038852100620b9a038c0070636002c03882e1001601cc6ef869280e72c54723869301662bf2038c31b00160b84003858f0b1601c4090811f03a22c842868aa480e3001c18d80710b1616340398aed03822bfc0a28e9d0a0501ce18d800700e200940e180550bde17c437986f50bb2183c345831b000e01c40e185d680e313740058031004a163c2c585930b1a16445888b1502422c5c7238afd1c662bac758814513d227bc74e8055098213e44f385f10a46156437a848108ca183c36580f90dee01cc03886dc800f0c6c00580310b1e14e4298858b0b26163414b85e50a42197c003804d08fe179c05b8aeb08c622e451d465f8636002c2c985e50a4200c4012858f0b160b9c32f812103a224bc20684090a22179c1af840f11c1197e2f2803100160c6c2c9852105ce163c32f892f0a221f6232fc5e51cfe009402a85f10dea183c2f786f30d22) (q (ReplayFast.packedGroup 6 0x34cc1cac1cd06c30514027c243034218f437a866b0242013a18ec04700e209d2172c30b062a0b92186c3a906190c6669f82b51a790c362b4858085fb0bf407f80fd17e90bf660d810118c50b9e12181a10c861af42f681d5000200fa16fc1c305bd0b8631f86e70c6600a40e18ea285bf01940eb40a1841a02820eac1210486075407a42998c4a188436b86f50c82183c732425f8c8e18f2038c0d5014d01566e5819e808f01c40238d1d1aa234e464a8145038200a461b81a7033a380431f404780aa330c68d8d331926048412181cd028a085c023405583860b8412f8cbd191e30a4090806f042e016c0218cfd042e048401481c305be02f46a2818305a20afc6a48d431a7e0c2423085d48087016c01481410362006c0b286370c5e1af437985f70ba617b4304864500aa003c02180a303b60a6418e82e59a7e0aec6a1425f83860514172825f19010b960a280290386085c1738217028a00a40e1824305ca0682173cc13034e0674172c9d70c7d0b860e18d1719663094121805b034e17240cf42df842e097430086070de61b5c32286570c6a00a40e1823d02ca05ac0a08cfd05be01a46a182d105a635142bd8d4885bf077424381831a91097e12181a10c7e1b9c3198029038602dc6f1425d824200a410b8e2e849710942024047834218f437a8046845f108c09f41d5825206820e8c40908160d1c1e841299c3e184a038c0710252048405b81d11a36345c5d38c8b0386018405c8e511bb21af433841d1824207340e88bbd192630c405c80571bc107460e681210142323c5db80611cc102860e680290242028472841958b2e09da094cd1d1aa22f0464a81c100c202e408dc11f0422378205bc20d041e322a038ccb3198a2e3c6618c81039a085c03080b9024a3782026c0310b1616441368195006214c429e822b04de165429c811300e2064c09485cd0a3211fc02681e50b1e162c2c680b70236162c2c680ed11de23ac476411b8b1a164408d41298326163c29c85310b1616340f2817f030a002c23b804d02520f1405bca45016e138c51d412995ee2c2c54a8ae516aa071c0d5845d0ffd01c601885310a7a08ac13785950a72044c03885cd0a3211fc0268acb097e2ba45678a89160603fc231873680e31654018826f0b22164c0388ab3158e2ae45658a81080e0c0c561842f082a0bc44ef819703be2452038c03104de162c2c68071159e12fc729804c80e31654089858f0b2201c41e287310f1603fc544819703be1d32038c58b0b1a2c2c038812915290666339868e832b00c41378195006209bc0038a6914ce16542c6811314c603fc39c4195800e29b45338a690b2a162c2c684bf14fa044c531812989fe03fc0f1872b0e4903ce19582fc81d31bcc30640c9801e2ad431b409d80d602c404e407180e22c2a005c58b0b1a002a018c9d9019200c4003817914cd0326064803113b2001c0bc8a708193276401880e9019205e412180070b1a164453a8a7d097e1e52074c031000e03a40bc8a7481d300c406481790486001c2038a770b2a1644531830305e21e22064c031000e05e453640b396660682038c4bf16ad014e2fa8054806300c44ec404f841a3942023c66b1ca100de1dd8430806314e4298858d0b22011c0188acb0242047c0e88b2315da2bfc4978aa50b9a12fc23f8b21006e118c07889f48063014c55e81250062013c54d40538242047c0e88aa5009f173428c4047808e14f4298804f045e014c56580e900e202cc5918aed125e2a9425f821100de0514014800714e2163c2c5858d13723a0c206835f0146181c36b863502da11741608b2a816714f4298822f0192083405940c9848616443ba407181d2014c29e8531009e08bc29c858d08fe01c45918aed164224bc5528463097e287a038c53100a614e423f80e9159614f4027822f0b22090c0388af115522d240ea8217132901c607480531596013c038858f0a62162c29d83948167083c54f4071848614f4298822f0a760e0c03880c901660f140798b5681d3014c565853d0a62013c1178047000e163c2c58a6d15fe2c145748aa1161e085c18980e9025210341af8e9f05762c1c02e8a888253163c2c58b0b1d0216744df40e9961e14e4298858d160611fc09484b913a1014e0298ac1157212f40c94053809e163c2c5858d00a6146428180e905561032074c4070a7a14c411785950b1e0c0c0748b231d062c9412e8a8c81d3163c2c6859104861dd43c587950f123a3416e821715e102ce2c785911322278c059813d10b6026c1068a9e8167163c2c8899109762bdc10b8aae80e314f4298822f000e163c2c88a6b14ca29c453d807080a7101c29e8531045e16542c7858d15fe2c145748aa1042e1e0c3bd830305ba1dda027c04f00a62b2c0598199009e014c56581950b9a02cc02380e916463a0c49784bf05762ca456985950b1e164c2c6842f164a105451740e98b9a2b2c12180e904962d1c2ce82bb13e5092e12185cd052e02642c7858d0b220c4c25f879313d20f141728adb0dea17c402a8067057628aa074c5cd1d160aec5ab85950b2603a20cac0b3032a066606a853d0a62089c05341958a6214e423f80b30b1a06545918aed164224bc23184bf0fed0656298853908fe16542c7858b0b26090c0ca8af1166e2d244fc84630b3a27dc5a38409081a0dcc1978430832b) (ReplayFast.packedGroup 6 0x33c46f482bf125a0c24676409f8c5a06fc04f804b00d2016c61f8c1b16ca0b4c3528c4506ba0b1c31c8c3b05761a1c61e846104fa0a8a04fc62d028a06fc04f8c1b172e069c0ce863f1c7e2a1c2f68165040e04643458677014e321a08ccc1b05fa1a3c631409f828a00a40df811916ca069c30f819d08b218fc71f8e1b150e17b40b282070d3e126c5bd811f00de027c496835f053e0ab45e5469f96ca12e43478b6c823306fc08c80d90cd6060c34f81a70d4a311424d835d040e18d46fc85b10c8a1a9c0ee439b8af60e6a353c515047a30fc2bd82d118811a7e0dc87068d2f18d42d88238823306fc335869f0d2e060c33a81a70d4a311408c8e5b06b91a4e197852286bb051434941198a0a0d7428a8c3f022a0464198469f81aa1a940d3869e8d4b19dc603469f828a06fc0ce8e3f0bda19dc6288c070032040401f4697828a06fc09f818300aa069c6228677180e0d740ee8649150e1a4e0b28429840e01c21aecbf50a2a30fc16882c7085231041ae8c3b06961c4a335c1450cd601540d38c1e8d1f006401f468b81a21a0a344c32b0a451a0e33b8c868d03048c33ec315125919ee23082a68a570a3c2958d9c8cef084429c8ded0a5119d60a280548ce7045c07e80130a7907660ce81d91c9518b63168ce300ca309407f8671834e06fc710800300a919be00d81431c1919ae0d2866a8c5b011c612805b034e06fc3168c6d02020064710466d846e1c1a316cc250cda2e9c008805b034e06fc0eb862d0c9119b63368cfb030634b406c805b034e06fc13880550006388407d813f0c3a024404783af02b234a42bd87588cdb016c0d3866b82860152333ce4b15ce14a232fc5b31af919562dd8d7e8c8709c42cc4265828607ec0ce8153033f180431f4047808e081c0cf82650c85194e08081d484cb099413a44078382016c00d81b11c410996023819f0caa32f4614822500b6081c1328bb70022194c6148225176e07041038165028233f420381ff81f6040463780cf03fd101e008805b0382101a132c05b197a34e409081c1005200c406a865919fa060c6a4865d1a7e11840b585d50c6a0b941848de51a8e350c13284250b3606540e8465d8576350c28a81dd0c8a02a42fd837b0cb70b946a3465980b607040a081b102ca37e46fd4655833e07040238207028a195460981a7045b08b40ce4655828a070411686548caf2a1c29c46558342067412181a7186d194e6f485e1006507fe0ff8647815215dc11341d580da0752321cd51198634cc0e48243028a0684116c63f150e0592112c2250a6e08b231ecd3f04fa11840b5863b950a0a8a31bc51503ba192432286050bf618cc1848d45057e34fa319c0c50c5f15ec11e419f808e081c6598d1d1a2e346c12181c9184a069c0cf86411bca0982316ca5f00650c96012832485cf0724173462b8052379a2eac0290ba918a60158b1283ab07240ea46258386077224bc5c3092d04661f38d98813b046404e461f838e1ffa30ec5471b0100ce0128032806b009401a416580520592152c02b05490a8e01582a2854300ac15042a980560aa2153c02b054d05a6014816882db00a40b641678052059a0b5c02902d5028e01380a2813f009c04f430d8a8e0c3230dc6ef0dbd184e37786cc8c1f1bbc352460d8dde1952303c6e70d55181637386588c031b9c31545ff8dce17fa2fdc6f31ced160637985808bef19d433345f58cea194a2f9c6750c3901d636480748be31b2436345ef8d921ad22f3c6c90d4d1796364869e8baf1b2430d42838db20a0a2e9c6d90d9d161e37d85868ba319cc35f45cf8ce61a5a2e6c6bd0cb9172635e862c8b8f1b5c35645b18dae196a2d7c6d70c4916b637a867a8b3b1bd431445278dca149a2cac6e30a4d162637085268b0f1b6c29342838cee0a0a03ac5fb00e9003e2e9800e8b07174400745818b8e003a29ec05f005f00940174261848604840e482608a7300a44c5452980de009c6fe45218a8e366a28cc5bb1b5114362a385888a17151c6c344fb8a8e3622229c54908a513b62c585ae89d7162c2d644e98b1616c2263c5470b010d662a58358898b163426343cf8b1e0f3a1e8c58f07a10f362c783cc88af152422b44558a9211521aec54b06b90d6e2a5835a86af152c1ab44c38b1a131225dc58d0985080e2a68202840b153410243f98a8e160a1e9c5470b0d09462c88250849f1644127431d8b1e0f4a170c54d1b1d001e0038a7885bf001c53a425f800e29ca094c00714dd01560df8688808f011c02a81291a3902fe08b80be825309d469c8145198a35440e0849b18ee30dc02d81a7003204047064055808e0c741fc81c3025201546598c13197a32940d38145033a097c16f40558242015401482e1176e30a46728061002203fc063802f9c6200ba170c1c304860b8202ac1c31a2e2e9c6718c250486018407f8011034e0152094c1c3093604a46378cbd176e30a400980610202101e0d98e208253126c0e1812918b232cc5c78c130026051403081a7080e0672094c49b03860484121812905c3051417081a089732db40808b648253309463681a700da04040cf812901e9126e06780a6864b105c19240bf80c202fc07e8e3109351266030847f804a37ba14cc299026110be030849a8857051401480330bb21bcc317863b1bc609640d0440780521a0a1fcccc31a36))) (q (q (ReplayFast.packedGroup 6 0x4c2c0843b186204043378085008234141a4833905d60a1c2c48d5305060a54230844f1ab905ae021816b19ce346c69983190096019c0d143199a36330c6738117186203fc0e3866f1a0a060c6ae83191aaa11846fa87f486330aec15f82b51aae35646a9841705f20074099804102a218820b5c0431a66346c0b5804b054b30c402e81a39aae0b1c0d18d52836706ac13241a3838e0b4c15d8d5d0bda35520b5c0431a66346c661867719260354618816b00a2048c6ad80e50306357403882070a7218e434380a906be0dec33d8d5481cb346c0a281c7005234140c4801b035619bc16082cd033a03946aa8d531c7e09f4007416b81aa05140e3802900e2081c29c86310c7237a43ea8687125a06740d58d0503063574054808386be01546ab82c70576354c6aa827d08c20a9202ac309061635541bd8d5a808f007c0fd80828087011c31680290382015465e8043015e05ac5db8061019a02e46a28c8f185202a471d801106ea351c69f81231ccd05ae0578cbd038205ac6728065022e032c05a8d45191e02a40538e3b06ea081c6a38d3f062a175423082d51a9105ae0d18cbd038230a40d98051023e323c214865919fa060c6a4831902d6350a18cc2c7057618f469e416b838214540ee86490c9a2a1c2e7816b0646118417c8318836730a405781c1005206cc64784290cb233f40c18d49084a197469f4425960a11842ea830905ca0c5c6a18d471a9610942d5813f08be35da0d9c1c1005202f46a282cb05aa34f46a482d1057e350c69f82f90d59010e3168055008606ca1a5c01101fe14f20d9cc29197a339403281c1022e03fc09886271c2606cc0eb404380aa010c0d1c05b1851010e023862d00aa32f40e08043176e046c6478c290022392c2ed815108a214a402881231a8e191406b80cf1a8a31bc03681010106021401f81f703f60d2c0d18cfd1a7a12640b04645976e004472585d91bf237cc0e0811b191e13940b2800d01520d7c1bd82a11a7d14a65db80111c96176c0a881c10236323c29480cf18de18de08086338082136c01f4529805207045db80111c9617642fd8df90236323c272816b015214a46a3830b062a350c3558d3e8a5311641bd8d3f06120c5c2308d431a96352428b868a89cb081c053445f87b607420fcc2830b1102fe22084c48087011c3168055197a0704614804300a2048c08f8d47191e035405f849b040e0884054865906be0dec67e8d3f03060d740b58a85054d02fe06a81c118de02fc0c18d4900e2081c110835d02d618d46fc85b10c8a077428a86331a8605261688d4480870154614862d197a011c12a814901aa0364647804318dd052602a80470c5a32f40e0814905a20aec1698d451a7e35242bd846103f2323c038822107a622fc45d8407888611ea0fcc2110a5237b40b5414980aa30a4023862d197a07046a1814903f2126c10382210152196467e818306ba1754184871b055634fa1aecd4908c234fc15f8d4507a615ec39041f9838200a464782110a5218246c88de900a605ac18484590e3a1c2c69f82ad0aee08ac0ecc541098905266a18c29197a0704014825518de010c64780bf030635242148636817f32f46148c6f0202101c67e40438032040403681c1042214a402186030c1233f42288a971bd2060c041808501ee03d40b2816b1a9207e419b82470292117c0ec40558c5a05141ae8c130c5a0704014804700aa019408b80bf015e032c05a8c41180e029c0548e3b040e0dd462185390d1e30f205fc065022e070401486a50d7a2d9405f8bf50cea03ec34b80d3188239d42ec85df0bc237e42fd85af1c261fd409a81dd08b2104c28284e518861a2c62346bd8d4a045c09586750d7703ec17e80d10d2d19d6032812b038200a447d81310c46189c5438e130fea077422c850509ca311c33a85008d6b029c0548e3b040e0dd45ea85390d1e2f2a34bc0a7011e081c0fb86970a711ab628a83090c951a2e2d585008d030844294466f835619ba316ccb30c5a345a2c1cd910b0519ae230861e853f0d9405141d98bee149a0d4ce1303b9027e262844102c101563168145037e027c03080551836069c008819d0c7e297c3538e4a80ab027c030862d028a06fc02a81a9015e033c35281a7002207620d4c061028a00a40df868b0352033405c8c41180e126c10380a91c7614e41ba8c431bd21a0461e41a9828a1a2c03086a50cd6126a02ac09f0c5a01540d4829e8d570ae40c7442f86f60ab214fc0af053d015604f862d028a1a2c5fa8055040e14e46f485e10d5610ba02ac62d028a027c34586ab00a91a2e030868a8d57030c5fa40558c5a01840a28055034e029c35246a7815e00a406680b919e2321c05380a91c76081c1ba8cf30a7233b434fc1230d1f37a433e46758b7209ea335c2070a7237a42f08e748933113c0c7429f828a06fc24c819c813f18b40a2809f053e306c1aec1a700b6015214fc1bf053e012c034805b16ca30fc1638c3b05a6311415d835d187a18e4230827d0d0e0a8a14fc145053e1a2c5b2429f815e06fc33581830d3e1a3c16382d1057619d40d38c451876310461e835d04fa02f42308639180e1a1c14f80a88d3f06fc33a81a7188a145472d835d828a05941ae8211180d1a3e0a28c3f0d17069c02a45ed84fa118431d87f4853f0d7c15241198052047c10880bd0a72) (ReplayFast.packedGroup 6 0x31dc61b80e51a1503665e081d516d9010606c8145009e010206cc0d9014230da041c145008f013c5e0404198ee03f467440138082010c0238013197a30a41378ce5022e0d2a009c047008232f40178d39039a08340418cfd0236323c0098c6f1852004472585db02a218cc07f8ce503fe126a009c0131c96176c0a886371851020e0a08e4d0bfa0592023c041005e010c0418047176d03ae29983f8808f32f461480eb191e05fc67e8141030a09bc672811701fe04c431185ff150e011c63780d1014e081c110835d02d103ae0bf8cfd028206146a482110d0218246f485cd02d2118469f82bf0c5e3512074c1ef1b2d020e0208bb7008601040178cbd1a72020c1068121039a00a40a081651bd224b410681cd0282059431a8d9104ba323c2d88239047a06140fd8d4918de15ec0688d451c76196a023c06d008d020e0bf8cfc808300bc0218083008203a46098011038e051472585d9161a06bc0ce40e981d2048c08b81c7028a09bc1738c1b19e6004472585d91bf22c3429c87f50342081c22c824104da16ac67b8463085e33b2074c26f028a071c23f81a1048200a473a85d90bbe37e42fd85af0a72081c074826d014e03ac00b8011002630ec60d8bf5026a034c6208325082630fc62182af0b5630f418b8c4681d705140e3847f033a39d42ec8df90a72081c0d080e9015a029c2ef85af035e071c6fc87f5005217ec0a28c1b0ce604c409a8bf501d6034c2c08c410536104c61e837b188503a60e386a50696046c6434041810601040178cc51826004472585d91bf2105a073c56f0b6e100427440858bc6173c1934041810600bc0e381450052068c0748121063230dc0088e4b0bb2176c6fc8b0d02a2114429c87f5034206741038561048a039c07781ab093601042c08d0b18ee0bac21d808506920ce414385891ac20a0c14a8461089e35aa07bc2730b3103a60178083034603a40508c37069633a2074c1c7028a00a40508c370022392c2ec85db01d237e42fd815108a214e43fa82070ac2082c24d8c7700da04042c080f70082021421d829b067e0a1c0fc41a3838e05140d18c950486068431f8a5f1c96004460341a3838e046a041c02f0086020c0d18b8f045a32040e3817f03be32bc60981ab01ca1c1c0688c58854b09bc652422d9826084411641a3854a09bc5cb81c70cee2dec5b280ff0cde2e6c0c08bd7022e071c0d181310482188c54386070a721fd4103845d08c209b40568bd9179616ac1af837517aa2f4c209839a8933146c5e842a5838e126413784b90d7619bc0bf8ce1022e0a9467044b984de071c25c866f0a5114f62208d9c8a5305fc33b8c88897303fc34144998d4a09bc60d81170d760a9601c80a7040e0a9222fc4f309850b9e08b811f190d020e0178043010633140a98b8e854b04c432b8622845b0a940e38145035608b2152c17f195d054e0e38145182605fc65781ab08bd020e01781450086020c25c8153054a2f040d782e6854b071c3378499038e19bc0bf82a519c1054e0e3814501f603fc17e8b9719d2090c0d0863f1c36180412e8c8701a205fc0478ce103ee006c0d581528973071c0a280d909722f0412186530a7a068225cc1c70cde12640e381450486068431f8a87016e14a403840d9838e051407d810101b22f0425c826184860684130864081b30e5463b80d90cee1a5c64a40b7816e14e229ec64116da09866f282608a53081c29c449982fe342a041c02f038e0514041445f833a18fc5438417841a14e218cc121022e33a2041c04f186d00be0218cb301062e9c612831908be338c08b841700ae0044017445f808609bc18c442980ae10960088e4a882f03fc1378ce28633020c5d38c2500ae004468b8cb31a3a105c18c85d91c95105e6598d1701062e9c61280570022392c07f8ce3020231b468e85d90cd209861308207093602da191c3e30b310c6612181c901d22c3418c800903410c66121812101e90a960e48243034505561378d1c8107010c68b808319c6309402c8cb301fe045c0bf8cfb030a050c00d81ab1a5a00fc2f485eb0c0216bc0aa8133089a348c16582c71a4e105c694419f828606740cf81548533140427f8213888613120d9c4170641068e08b829882d709f41504083808609bc04140e5803206ca041cd171966010c68e8c2500aa05fc67d40558242090c0e48143003606ac0d0863f0faa18040c281551a5a113469182b5058e3494693802b00ba0c2471a40438086346c6618d330052071c0b580af00aa2ef406380cd0172030c6738d59192631d424d8c31040e38ec05480570a72356c1ba8de9024619f46aa40559a36015402582a51a6501560578d1b1a6605140e38c3100aa339c08b80cb016a35646498e3b0152356c16a83751aba355423083150c55015668d81c7015e00a40d18c9300aa020c6aa80710152081c1af85390c7237a4343892d054e039423081831ab9020e05781c700520afc6ac80c518ea126c10380a90a720dec6f48d5b024624b202ac1c700aa355c16982bb1aba355423087f50c7202a4343808280ab015405441a3838e00a408f80bd0422356429c82d1057e37a46ab8e371aa905ae0218cc31a3605ac5de81a319ce045c1a58c30834734cc0d180571861068e33b8c93028a071c0148e750bb2176c6fc815108a214e43fa82070426082c24d8c7500da)) (q (ReplayFast.packedGroup 6 0x14fc6ce42618b7e166212ec5470b761662122c5690b0908f60f88252845f1104116c4a51b390886220821d82b6114a105c4410a0507fe26e81fb8b86079428f41f982ba08120eac03901c506be1a18358835b17040cfc1e50d1105a62bb80a50451055e2a6859882ab110425d415387b20f320a4c3ab06fd04c62bb80a507420dfa08dc4a502331104077c2911b3903962e180d983ca09ea064c15901d103162a585988187078c13d40c18882114a05ec1f1049d02de1da85188167077c13b40a18b8a1662041c337079501ce18985fa80bf0f9c089404f87b20f42023c2a300e600ca021c061006500be22184ba8047331463b8101186d007e28d84fc8037110c27f4013868e0f541fe83cc801f010c009802f1a2e003c5db80af019a02e46a28c8f015238ec1af83751a8e34fc18a8c290022015c01985d91be60a9c150846104fa35241648d3c801f02bc0bf8cfd0282003c67280cb016a35146478e3b030a351c6a482cb057e0b9469e8d3f00461134230827d054619fc342859d1bd2055c1188168801f006c6a1800f00ba30a200dc17f19fa05041638d3d00360b4416982bb1a8a352469f80bd0af611342308c8f0916126c36882071bf205a200dcc6f018a0522007c17f19fa05040148cbd1a86003c6378c29030a006c6a4801f008e323c24d8207009e09bc69c404f805207340908dea808f00a40378211017a351416582bf1a7a34fc230827d019205a200fc0af05ca0c246a38d3f057e351405e80d9191d003e0bf8cfd00da031400f81fb1a8a0b2c69e817f19fa06146a482bf089a003c69f402f808600bc027804700be015c60d8c13072a046a023c047009e020c0508b9700b22d92050c04f005e004c021817f030a0aec16880c100b2032c6204083808e02dc0274047809e020c5c78047182601746694083805e010c13780a10105013e009804f0166030c0638ca4818702cc027802f0026071c06386a68167013c0178013008602cc0e38029015e09bc6628c13019a02e4106801119aa320429c8de91c7602a466b842b06ea24b418a8cce8167010c027802f002602cc0e38145005202bc1378261019a02e46b38c95093602a471d820706ea35a429c869f1ac502ce13781c706c2030c63b404f805e071c0148013015e02cc0278b8f172e045c06580b517a61ad45bd40d986f602a2027c02f0026010c02780d9194a0b440658cd481b305fc0e3818505760b4406080cb01ca03fc62040c19836338467a8ced035619aa027c043005e071c0a28013015e06140278ca519a6336406580b519aa320415f8ccf1c7611841848cd7023a18aa027c043002602bc01780c102fe013c06c81ad014d0396620866f1a2103660e380d901ca02d4603866f1911039606c80b501fe301a06cc1c719de0464643404f830a05fc0e38145009e0362060c0e5194a030462c40e582fe071c17e80e50cde31ac0608ce081cb2fd40608c1a816700bc0e381450026010c05980e501de011e0178043058e0b4c0bf81c70142304c6578ccd19b2006c0d5804681cb03945c7826f010503960988c5905a2031466a40b3808600bc0e3814501660394077c0ef171d020e0e3808281df09bc1308bc081cb00bc0e3804302fe06140728caf19b2304c00d81ab033e187c2268461199a0ad466740e5808600bc050c18502fe028413780d9838e30dc6858d6b003606ac0cf861f089a11846b082b51ac502ce021802f028a00a400980af016603945c78b6d018a2f4c07780fb04de0362077c22f17aa09bc091830b00922f02072c043005e071c0bf80ef18b232bc0728c1281df010c0bf80ef005d04c60bf80ef84de071c07740b3838e2f4463d817f1a1e039461f402f802600bc5d380b3018e338a059c02f174e02cc02b8c248167004c057802f174e033469480b91916010c71d8d2b01520dd469283151966048c1af802502aa07240248e91001a015634382a0808307246f8402f802600bc0208ce300ce349c16880cb1a5100be0218013015e05fc67d8143196600bc0208ce3022e032c05a8d2919160afc1688d251a4e00ac18480491a3a029c054821d073e365c04940498392090c0594041808605fc67d8cb3184a01540aa402f8086004c0bf8cfb18da32cc036814302fe33ec00f818503f603146968d2905960afc6918d25089a00ac007c27d02ae17240074013802601040178bb700ae30a2017c0410026012c024802f008630a402e8d4302fe0b1c15d82d319fa34f469f8d490282118413e863b02cd0106009804100ae304c009804100ae017c024802f0086306c1b0811b84de30da020c013005e010c0208b8f02a6331460980590549011e226819e8083004c01780430082046c098826f008e0344053817f035b08746cb808f0347024c0a8c3e50225046e08d813196ca01641378b9682370124137811b02fe04c402c8c1f003e06b413241319836039467040b7816e01640338c3e816f306c02e8cee808f1a9402c86828083010401781450026012402180470096012405b8ce900ce35940c282c71ad60aec6b085ed1ac502de0a28049009d01060208043005e05140098049008e01240bf8185016e30dc6858d6b00ba006c0d5819f1aca11341638d60816f051412181a10c7e2a1c05b8539040e126a08dcc6300b22fd2020c02f028a010c0098049008203640bf80ef86c2) (ReplayFast.packedGroup 6 0x9662df85b900e5039e06c80ad000e0954122878704b6202c2b784ed01ce095e403814d041313543ac40e789e6200c0f284cf03721d62041c4d5100d01ce3c3825b1015001e09c80d9015a001c0418209029a146403980ed01ce095c21584d50fb1095e12a8271078d039e3a1874d04b610ac3ad40738b2e02b4294856f04aa13a41b980e7014e02bc138827900e201cc3c284d50e8501ce12b825900e60fbc22884d5100202fc26c87ee87df1d5c3a7839107de1d22294c299098611ca28cc007010609540f28194878f02b407683c6879b303c650810318a90f1e1f983c7079a0d1c1b9831c87e71f7412d877a878f004c1eb83c704b61fa41c887be84131ca428c825b0e7e0fcc22f84cf0e71020e09c808304120fcc28cc14d0e490fce26a873a84130424392812f899e1ce405f84d90e6904260f181b88107001c2cb813901b2029c056820904da0fcc24d80d101a609ec0f280770b2e09ec215808302121f640ef84d50e9904262cb827b015e042409783ef87c611fa097c0ed012a07dc28c877d078e329c5c88c15025e00441f7451981da07b412486630d3a1354294851903be1d22294c1df0e9d042607687850fca07b411982490ede198c045869d0a321eea041c42b07ba0f7c23f87850fb207b407682490cca175c2f7810908fe020c3ec447f8992134c26882f58f4e02fc3d140838f761ea417a808288570d1c201831c87e7001c104826d08560fcc22f847f037214a411985b78e821676267876c8af71fdc26787528a5306e422f85290eaa07e426c87ec8a53132c26781f90ea111fe0f283f3800e10ac23f81df08e613142a0820304660fca23fc597037209ec2398071098a110c2a081710406027c0c3447388a2200426a875488a3132426787568857113c0a687428413165c104827703be07941f98233083f113c3a143f38ede13543a042718b2e11fa104c27904ee126c1018541098a07e40f281d583aa1344265880083ab1fb426487ee80ff05640dd402983aa00a2003c0a7000e0eac0564007815a122c09c80d90412001c3bd873100fe09b42c585b90466055c3b2407f815a122c3bd81af014e01fc12d87dd01ce1f3c21583cd04e212e21e6c24318560404638407f80fe075409e842b18f2040461c41d5879631840808c1880ff331c62b8c110856040c09e8ca2800f08240538007027a0752014c3cd1945001e0568209035e04e406c80a7015e1674038800701da00a43bc83c718b630545c8808100fe015c1f7c2391c9617342f0402980e202b40d78007005214a410281f902b21f7c26c874e8053155c0f680ed00e204ac05681af013209c412486630cca1bb430685d70bde17c410c8107046600a422883370722020c1e48cbf172215f420f82f507e60fbc0e380570a26192a228c763040a07e40ac87b509b21d22138c071015a06bc05380af04b6095c12c807307221efc2dc8255046608342bd8763040a09dc0c08173197101ce62d8cd5182a2e441068019004a015c7258cb50bb205c403985fb19ba0c3c2398cd0800f1ca4399872d0722001c13880070466055c39342718e6609c42dc845103a216da2cec2090b3916de12d83f11ad916760ea80a6897312e462d452984661d9a28cc33707220d3c25ccca702063052104c139041209b46e685b906961662227c4cf09b2113c3c14209841211fe24d8278869715342a58094841302b42458209069617143e7434b8272036423f834b0b8a1cca1a5c0ed0b8616e42e287e505321fa4261825b06961f8a23fc5c50ef90d2e2708cca8413029c068849b00ee02b4245813901b20824045834b0e521de43bd80ed066e0e441a786990d5e11fc226c3f107910d2e207848b069610ac2268731198e33ac07f8c3889170d1c1e8434b815e0d2c12d845101da11fe2e185b90f7e0a641c884c319ba335465f84bf100911462dc873e8697114407880ed0e5a0e446758c3906962f0a228c40f0062331c65184130b7207446644209881e00c409c80d9015a02541a183d104121d743b2872701da16e43b981d104b60fc46644209815a04e404a834304120d5a226c25b0b721f72104c233051a0a443bb84d70efd04e610480a7015a36d406c813700be04e4087811300ee021c1ed844d0eee13343c184d7089f02fc3bf444d83da155c11987630ec21d9c3b2833707220d3c34c8587099a10cc262876c885f1e841c8879c88571ec41c887ce878f1de41c8877c82730f8409c81128413029c09b80a7041202b4089859707ce09143d5827b03be136c3ac420981a6035c08740d9815a029c1fe87990eea155c06c87750b26165c2e185b90b8a1e5c136879b03a20a643c683cf09861e2c3ca83f109c2353c6b88cdf1aea167c2608209078e100630d86fe81b3100406c8745082f077c13d40d981b213543cb4401815a029c1fe87990eea126c119875f03f208143c7815909b21d121fec569075a36b21e6cc57020630421e5c0fd01fe2fba1cdc6c308350d8601481410b010d762ac85a0833b0bc41768bf081772fe405d8be08337069c01f8ad90335050e0df8143034a067219cc31708b60a8a192c267063307cc1274313866a0e1c1a742bf866a0afa173c41b05cb17c438042bf870e08041a7869d0dfd0aee0ac8d96854b021c101429b8116080a143c56b09460a0e2dd83f884e70a3c6ce426586ae))))) (q (q (q (ReplayFast.packedGroup 6 0x9b42058279026e0f2a1b0c17106c20f362b383f887970ddc1e5825b04861c8c04d8c9086b30d7c20f800706b210141a585670aca05c413683c706ee0f2c12d83f301da1cfa1e5cc970422347a1e3c3c70f9e0fd43ee43c787da0fdc3f443ad8b7e09e21ccc71507da1c5a1c5c0ed06ef32141088cb686c3127c0b842ff859e0b2417f435986be0d161a2834b8b7e0cfa1a2c5350aca102c18e43418b7e122c21583fd07b609b409f8278867f12d41fc42458752091212cc3b90b0903761d282448113022406e844e840b160c04e41d987be09620b1c13d04f5037604484cf01ba07d40b181d90fc608cc3b3854d098613142cc84430b72170c28041d98112058c177813882c7022406e816307be04e20c3cc01042230320b1c163099e1f8a0b1c0bf05ea1f7c26887e4825f17942ca40dd8112076422780dd02c604bc1f28137022504be04481d9025d058e0b182350e09058e1f28115011a08d4083c2330e110376227812f020e058c0c38391025603742f285f108360fac11a82330e120cfc08a83cf00ee081219fc3e707b60434388871503f20cdc38c833b85120d320b1c10700be136c0b14205869e0cdc38a4107826e043c02f80870466041a09cc4db02710766044844f040a022426c8233046a076414d833b099e1ee219dc2350466133c3b6871d011607e214dc4cf0fd9076605f87b50e321da40ec829a840b02240fa820509b2133c3f682f509aa1fba17ac5c303ca09dc22f826c840b0e4406e85e5069203ec05f82f503ee020404a834f066608cc3c18205032e013c5f5803d0eed0bd625682f4865b15046cb42f5817e152426d84730b6e04e42e181e51af2166417d852281bb1bc422784db099e13642ab81ed027215f4119848101ba14fc219804f0b2a0cdc3eb80bf0fa1037626287ed067e1db2044c0070e86155c0f680890e920374392823504661c1c3a082f50e9e0e4413f8747065a0cec03b834f0d3217942c386f1086615f424084470ea20cfe0ae845286770e4413f8747065a080c0fc85430a6e1d44027874d01da0cec3788595088e15f219dc5ef06760f243a583eb02910bd63a182350e0e171409e827b03ca1d5c17a83df08fd0cb61998337009e1d3206ec23504661c1c3a08137010e043a044c743000e022411a870681130cb406e87250112045206ec0130e9a03b4196833f0d6e0d041c280dd0e9e0e343a5827f068637243a340dd870a04f41a280dc86830d043a783b3027a12e41a2c23301161d021a0c0130e9a0cec3a5823306860e843a0808b06b10cfe009874d01da0cb40f685f30bee092419f834107660e843a7874b080a0fb41078c848683083c641433f870a0cfc3a7813d0072038219fc385071a1d2c01c81af01c201dc0958104865b0f8c188c27f0e8d0bd613f874705df0ca4181427f89ae13343a880bf0ea906d60ad81b484e3133c26c8795017e1e3a12cc32d060508fe0cb80fc84330ffc1e740fd879a03f407f810118bd03f61e68beb01fa305a102c7290ef21dec3c1875d01da02040cb8c5483eb162c136803083470f8409d8112830f1c4c11a877882c71c4411a87768273133c26c82f4820f136c3b040e7872636ca009c3d70025036606c80e70e12020438940e780f601e43b140d98e0a1c9c03e872c81a331345f080ff189d01d619a838b069d01ce2b1809b071601ec1b68da5069d01662fa86a08077068c0874019981632ac0d38cac80270d141e8400781b204e40038073002609b42dc80ad085615bc05383fd0e7a1e1c3ed81ed01da092433285ef003214942b083c90ff60fac275801d89ee13d440184c9100d006606c80730272001c05680a707fa1cf43c381ed002609b421587db01da092433285d70b7200640838c0f025609ec073819709b2200c05f87f08033036400380ad014e0ff43c381ed00e604e439e801304da10ac3ed80ed049219942eb85b9003a041403b801901021ef41a183a106b20f8c3d5803d029a1d6200cc01900ee02b405383fd015e1dc4102823f02b216c43ac85df0076392c02c826f02fe2e0a02cc27b00e22e240d38b86803b036400380ad014e0ff43c381ed00e604e439e801304da10ac3ed80ed0492198c32885b9015e04ac0818059003a0f3403a8771040a09ec11f817f0b622da42ef842480eb07f40a581ab0eb2008e0ef81b4803b016409c8007015a029c1fe873d020603643c381ed013201cc009826d08561f6c07682490cc6183410c81630cca17bc34e86510bee1c0c0688023170e2e3c0e38145030e1dc404587bd066e0d442938075079209fc00e811d0622172a0c3c1fd029606ac0c380e783be1d62011c13906960164003873d020603643c381ed013201cc056801304da10ac3ed80ed0492198c30682190ca215bc2c580a7015e004472585d90bbe16c411f81f703fa07d404a83430a8a10cc30d833f06820d82009c0a7015e02b41fe873d0f0e07b40098cbb182209243318651004601dc24d80d104ea328c5c580590022392c0ef85df0eb216c40d581fd047d00a62dc84e88047029c05780ad06be00a462b80d700e2331c5c58c1100ae006472585df0b62171c11f80810731004e3c380ad01da1f6c1a380130916013c215831d0fce09c43d5880b07d6008c1e58dbb05de1c042f8841c80e7095400380d9014e02b412c80e706e60eb41bb84e900e5) (q (ReplayFast.packedGroup 6 0x13344854693933e133c48145cf8bc6173a1e4c3370791113619b844c8c3b1874347c4ad04e5066e1fa819a8d0713fc23a46818d0225cc1f689688d030fd41f889628cfb08d43ae467b87e2139c16e8d748cef09a412842798b7209a413c46618466198232dc65b099e375a2f6c5ed1266136c506466b876a0f1a32bc657099e19aa33ac4cf09922432023c3f5071a0ef402344778aea05bc21f849508ed19ce11989ba8ce30a44247466f8a9218da335c4c9099a246a334c233137d13a61fa838d09d1198611b88468cbb12740c3465b94ba1354499465987ea371232bc65709a6135448c46579416136c49846538ca6135426889248ca7294426c89308ca312b46ce464d846e2122325c2311345123e21f848f1b39191625782828433368410c464189020ffa31ec235106917fe2cf85ff083118de2c88a288c6b09bc127463389ce15642cf4631899e248a317c4d911f918b626789288c5701ec41d4629877e0f1a313c3f50b3d161e2b582268ac307a42b0858681d703ac6ce46218b86079413b461f894e148a30ec54104a5172e2ba85ca8c2b15ac1fc460d8b220974499460b8466242217fc56b05fd182626584cf11f11806195851c8bff0c6c26e851c8bfb12bc1ff45f78902057a216c13d085917ce119890a8bdb1334267891c8bd716ec251851c8bd30e241c88a268bc7133c26688f28bb717442ed84d909ae24622edc92509b628122e8c4cb099e133448b45cf91fa136c4a845cd894a114a2e5c16f08f5172662e8c6901fe2ffa2e3c43f091e114a2e0c5bb095e35fa2dbc3ab06f916ce20d8d9f0af9168611989ca8b0b08c44de4527851e06ea248c491087e149a2c1c15b08ad114624884508a8b077c0da45298ab2138c2cf45278ace11d2292c08100fa2062130c54704c114860408312825f10d4097435d89c60d7228cc6610b4113d626884cb131100060e1800080830484020404982420122279c05b0ce1030e2e08692813b170c0614027804e0272276c5bd0c3900262dc800885bf16cc16f427f89b609fa0fac59103e913ae231800c82cf01f403a400984d60022006c00d02cd05b60a2816c839b05040e6816489d3154450c859e8973094c1364223883e11d411185730159127e09b85b904f103d623180f488fb0cdc1a6447987b20c0a228c43f1b39113e2e8860a888f05040b24433838e1fd2213c2f305c50b7e2b284c6809b013416f44258b8609c220fc47d0a6611e220ec3e3035d011e2a8859e801b0034001804687ff159429043f38ad2057a1f7c33506990f5e23d801b08f90f1e25a84fa877b1c042f88418876315ac0af411187b604421ccc3e7027d0dde1ed859886c336e41a64359887e11ea0cdc335033636946d1419b80fa0c4a0b3c62902cd03d60e78166807f024c04783e506ad00262b884ec8003090c0d3803f01ea0004004819a807f18547018e3f0bd638b4001803e833706fc0cd40a3823e01bc05140cf819e02a20b6c1c702d90d5614a835505b50d461a88359102601f4472435980f202044414351906a234403d895a821700f408542718b22166212cc5530af900a62b8826b005108662a8857c837710fc1ac410b821636ac1a841878ace057e2df83f881bb057c0dd400f801e09c43a240d180720642044c6990d460db2039c13d04f1003e003841f001e17140d1808901ba0d840c3874b00e616141e582190ea901ce39283b1077a02443a48707066a01ec04d8073189a314406883eb078a109c1e7874c843312dc00385670aca1d4c281826d0eb6139c12d8c99042234820c3c5c506c2068c003821904b21ce40cb83b90b0a1594136873f04b6061a10cc5c506c203740038219078603b41dc85850aca0f2c136840d06ee0e640cb87c907ee20121ccccb1041a32ea10cc5c5034608641cc8197078e096612c83cb8a6613121e3c0dd0fae1f2400983d5079e0f443dc83eb066614d40398585077a1c721ccc361000e061c1cc826d07ba15942c283bd084e024407e42198b8a096c1e583c707aa037410c83cf07a21f343df83eb066614d40398585077a1c8a1e5c013076235f41f943c784aa17141f98565075a161421184e887330d8406e81ed000e091c331869d030e09b42b282190b0a1f041d883bd0f621c541c5c07b00e9061e68982111919022600781a3083e02243ac873d030e0bbe1ef82ee830f001c3d5803d0716065c40180bf07321f6c0768187180205c41078443182212ec27b826c87331fc43d5801307aa08643de829504da202c144825b18690e2e0038c0f180603b410787db184e0f5410c826c868b08c43b84083899e1d62007c089001e1d641a2808286b3124c6ce43458112003c3ac84cf05ea200a1a0c1390eb10cfe0f285c30a450b262678802801f16fc12285bf001e0b242a381f50e9628a409c42c9801e16fc16482450e5d0b26164800f0b7e0d8420f8007067e09143e0840507150b26164833f86820d1217fc4af07f10b262df800f067e15a42b287c10f860fc43e6400f8b7e0d8420f800706b20f2c1f583ff083a0f1c1cc856509d6026c1fc8585095e127416782c909fa12dc00783d705fe0fba20ec3db079d0ffe2df813704f209b42b283bf0b090f5e1eb8c0905da30121f7c7a107da1e7a1ebc2f105e6326a1e5c3590b7e107c1e58565067d0bfe1f382fe87970d7c2df8361000e) (ReplayFast.packedGroup 6 0xa0c401416d8446084c0b64223844612e405380ad07fa150c18e87da844715d410f841f09e20b2c29f831d05061f6a0b6c281061e11641af857305521a146f4816d0972029c2a1854106fa088c06b80e509fd0b8e09a8281061e0fe4197845905c60a8c3428de902da12e405380ad0a8614dc2db416d840e087c0b68b85078a2eb2171c281061e0b7a05bc459026a12045b78b7f16f60f1418a82810d9e072c0df8b8116ea02dc16fc33105c502de5bf8b7b16de0f145ae82f116fa146c05b82df0fb51b3e5bd828116de048c18a83c516ba11642b68b7d0da20ba417182eb05e602dc3678b768da30c54198c50d0d1902de2b38b7b16ba0bac1798b77052a07c405b83308adb00ac02e8ae28a1b2b44151445d88120e94206441584a21a9a1fcc481063215d4113431984a20c62197c4810ada0cbc11385b901660944007422782de11ec2a08226865f12041ff832f04d61e1a197c20704d20c660a6800e85bf075c1e7425f8f7a1fc43d5829505120b745e441d787aa004c1ec8331052a0b5a09ac13504be1fc45da8bcb0902084c40184bf179e0b7c0eb87db002610ac3de83190b560f3c1ec87ab0d9e143218ccb8d176a2efc121879906321e1c056820f16f1075e5c68bb503ae16ac5df824304a21e6216fcbb5179612fc5e7845d065e0a6212fcb8d176a2f2c12f84810ace0ffc1fc85970b7a16ec109829903a22f3c0eb83cf082904d609a82df09021fc42418807065e117422f880309961fc2367c7ab052a171e16e80130fb50cbe19781d905b6171c16b445d90161fc412f87e708ba074420483d900261eac14a87bd0a1b0a245e3445d971a2f340eb83f50fb61f2c1a3831c85bf2e345da8bcb04be12041ff82df07f2165c2de85bb053207441e78bcf0986075c20ac4bf0fad0b7e1e5856b0a0605c45e7845d174904d624087fb026a0b7c3fe83d30a1a15a43f0840b0f8e0fd45e6413589020efc1d4871b01521f1c5bc809b07621e0208ec415023a04d2366c4d111651b1e41688410102203235ac52f04a606e400746a78212003a344c4d1111d19e626888c28cdf13444c641e189660784344464d827a0392323c253000d09360f58197049918f62dc826b0165171e1d782948b170d0c2bb80a5070104c61a1813089d70fbc19a8da6848f096c0f682468977039c6db8d848863110c25d4317862e13aa0c4c16f0311101e2038d2508b634ba203c46108ba35ca165c4ff080e14020a7c7f10eb2053c3b840a18b1e0282062c12b0596171421885c507ba0312218c5910b1600c475d804d04f5075e5e683c51795069e0d381bf03ad0b2e1ee85c502560b1c165843081c3029407043a58b7a0e92200c4010b4508960b78224831b12840c6451f8b860794253851e88a70574074420b83ca170c2e384a70a3e082c229463b842214e214fc30f05020a82093c127053d030625680c0844312b4110433d888212b4077418b82c2062a035c06b067a0db207ac317028203d2124c1eb049118c619a83688c4b12d41d8442d8d360fba0ddc29103750e962b483a4833f12cc0cf40f387c603ca0e6c20d0399070e0e1892d1c26189207ac4630c7603d2172c41905ca168a1d2c3a5098d0ece1d9842c81bf00e405283ab01bd18be3178a5d09a62832317c4c9099a283a000c05b000118b62a08533045113c62ba847a82532d4409444bb89e212ea0d5c62d1a6a30cc0d58d068c5b18b40d281b1185518b661081a719fd078e0e883ce837b078c0de4609815208aa2f9c53f07a1178e3238224865b0cb4229459f8d4e225c1fb888c87c30f8405042d9852a0b6224ec337066a288a212c09302290a962ad86cd0b3d07c62b385bd077212742634037865200da05ec1f10bc618c42f186c7064a178c35a81f1054a294c33b8a55143a272433c8a35017a08cc4c042a58bc60a942978424854b178c36382a48ba3174432689408ba308cc31e42a5864a0a92212c5d107ce1092152c5e303e217cc15284cf0c161822306c9b5046625b2152c6770cde178c0f885f3054a18b4317860d046a02f4441462f846a22d2316c9a9136a02f44e7460d936a08d444c45f38bc607c435a862c83e3094c0f9860d099607c426c85f283e3094c26581f10c5d03ce14680f28d9b244c1b646cb846a20e20cfc5c3033d1b1e2a583e5084919be2f183db0cde14b4212c4250ca5183635a85e30c1a1b1a30dc1e90aba186a364c5771b851b1e49484cf14a51afe26c87588c1b178c32985db09b2132c1f3860c8b2b158c0f485948c6318c452646bd89020c3235dc887046226aa35bc231113d1ad62f185910ca609742ed42e785ce168a359c481030d09761f3825c85ff16ec17f46538ca6132426784cb124d1a9e1f883f5111519be1ed83d088fb11f41e4437f88120dfa044c335011118762b1836c816302c420d45e38bc61a9c11e876c8bff1b0c37e85fe8bc7178c33785bf0c3a07c46e945e38d4e08f42f140bd87e20cdc0f883910d5a1bfc6df825501791ab634e834f00ee080a23ec6b30d3a11f22ffc55b07ea17fa353c1f70c3a16fc33786a70cad1aae1fa85288d4f16ec25182530a6e0fe233cc3db04a6150c1e8461d8c3a173c30e86790bd91a5e0d581fc8cf3187434b45818b0219e41454455887e115234bc3250d2d1a9609b80e48d3f15d4155847a8d2f08cc349c69309b6))) (q (q (ReplayFast.packedGroup 6 0xc64062826f031e05c40658109086203e616487588197120401f802d0632012c062826f0322063c0b881b9001e05841348253017e10fc29b8682818b039440380c5031e05c410981b908e503160ef820880bb0c640d1813701ca044c2cb827b03be02dc00780bd0532130a025c48100830ec40af83190a6e159425c403f808212041d8803f01f206d43ac80c50ff602fc401870300820c943cc8197019601745c38b63176e2ed45d8805b08b60c3c5dd850309fa012c28281210385032e01f80f9036a1d6405f880300820c943cc8197018a1fec24080cb02ea03fc27e880709be34dc61781b11a0503fe2e18457058e148a065c03f01f206d43ac80bf100601041928799032e031406585c30a3e140c1358276819703143fd803f017e200c27e880709be032c6a040f9818a010401f80bf09020ec419281e503be200c3fd879909fa201c3ac819709be2eec6a081790197118468c40c5808200fc240843f0b9501765da8461173d010601f80410a8a0172037c23d001d017605f81e508e5010601f80bf00ba01bc02081b504d20266281851f08e501be02e803f017e1524240843f036a003c03784b9013214dc3ac8683091e170c138852305f6136c3d5405d80ba00fa04cc0bf092213fc2dd83cc80bb0944020c1b5001d00fe020803f0072017418c87210f0e0264136823d068902de13480a783be003a04cc7210f0e09a4007807f068901be134800e80bb12041ff85f70a6e12e418c405389f201ba01fc04100a600fc17f856b090218542c985970b7a0f4c14c81d109860f3c028805d00df01bc04c87a309061ea204cc09910121f94400867b0fb1026624184c90fd901be3fc84c90fed01761688302807f014c24087f1007e201c24187fb0aea01460b783d6807f010424080510b1a131429f805d00721c840f281090b86030c3ac81610a461f9c16882c7007e06ac1ad806d87261ef202ec03903ca170c0728dbd0186055c086813e80a3200c029880b09020c940f281090f321d640cb8051029e05840c487fb0a06139c6814051864a1e640848759032e0104282820703ee03a40ba819f0f56014424686d30b6208ea029c26b09020ffc0298621100d014e135848107fe1fc42b88483044e1fea028c0530b8e0142029cd3f08c2345a028c2eb0fe21ef414a82891a76118468a404b8b36081c5db8bb317760c3c10f85ab16e62ee4037811f06ca0f141fd844f024d0106020804b090201441d887fa80a30104240805109060ec440381090d7d01461d887f08083012c09a848100a20104029846102be1fea029c0530a02140c262854109721052029c171174e029c5d7845b09861fda020c1710b3601040298b9f174e029c5d7830f0502116c0e584ef0a1a1b52029c4610c821fea020c481008211841ff87fa808305c45c2804116e2001c029806d16d6126c13c405382e201045b880ad06be001c1208b85174e014c2d58bad078a048c04c405382e201045b88251000d01060b88ba705020c3c5b08b85173e166c015806f023e02dc5d685ab1746072412180c506be0d8c5d58041080a0f0c07c86171c06066402982e900b6017425b8ba1003e2ea2020c42108462ea45ca805d01fe0102062cb9f170a2e8c12181c9023e2e9c2cd8263053d02665d38281061e2e1407c80990c2102de5c2811f174e0a041878365078a0fec35c809995a20a82028c17100a215942b787fb015a1f2c230845b16e22ebc1b285a917590146299853702e212e41278051098a1e0c3fb88050f2a118412d8ba280a3001c0b884b70a06014404c80a708c21e043fe825b0f21029e5cf84bf175d02665d984bf178901460b88bc116f62e9c20382170f01012e19783f9009614dc2ba84b880970fe4197848100960f5c02884750a82029a028c32f0532012e05b8051009602641fc8255065e04d424080c50a7e0e0c141844308b2202c3ed88030f960d8c1b3836517aa2d9c5c98bb9061e0a0425f82dd023e2f7c3d5847103b22eb43f381c70ada0b92062c0b700a2012c04c83f9065e04d4240847b018a150c10d838304da042411e865d029e05843e5836517390316240847b07f20cbc05340b787f20cbc24080c5016e0c72062c32f07f20314240858f03a20f6410981d70212176a062c48107aa0f4405bc5350a7e150c23d80a782de12e2025c32f08b204d4053804b16ba2dec02883c3002602dc20580c516ee0bbc14a40c585020c3c17982de816f004c1e18b7b05020c3c5ae835f068e0aa4027867f052a2cb42138b7680a3012c1978409081a15cc02883a305b2097a028c343073a0e02025c3f9065e116409a8481016e0d7c1bc837302da102422e840f0fb6088c16c825f06920d5c0d783551aee012c0628b9880970e5c35486071be6188c153829f00a2012c5c78b65172e032c07f813285b3120419482da84bf120416c422387be0f74109825f100505b6009804f05b102de056840b081a087c1ea85f309e1029e1fc832f0902029c5c38bb716e62ee41e28222814f0fe41978481016e088c0538b6516be0f145b340a789020cbc1fc8223026a05b45c78bd5062a048c17184b9014e02b41fe85430a6e202c1be83f1074e1f9a171c4590902081c2ba821f083e0b2c5d381c70baa016c02e8499177905b6240832f07f2088c09a82e305ba05b40568575043e107c27882cb0886) (ReplayFast.packedGroup 6 0x1b42408045014203140f7857502de08ac2f180a904d60aac02840a180da00b4003876f09121da204fc0070f7612243da405380a6011600380450fde121c3f54045808a001a04ec01900ff36f4062406d80160392018c7650e4e1d843b682dd013900b601681f7001600c4009806d01f6023c04e80a101e6001c38a871105ba1c7405f807e813b0bf40268ca50206304a036c0310016001c11b81510e0900c60fb809300da00b40058007046e00c403fc7190862121438d406d83ee002c049802d000e02fc018c10f03ee00c411b809d064a1c1438e8707047e1c3a026c2fd18b100b60fb800b000e120403f8487005a01340498237021e01b4382404d80fe0134016406d817e07dc07e8031046e0c9438e871b0e1e10fc0cb821d0e0d014e10981d4809b11fc1f182930609002e003800b009a014c048806d001601340298091000e122404f8719014308dc003409f83320a3c194839906090246003876f0912121c3b485270ed5020e00387d909121f42016c00700da001c244802c80a711fc005804d0022014c03fc00700db08dc38f4053800e1dbc24485450ed10136065813f0212002c00883e7084a012e1468304806300c4384803b84661c2a018c2370cf900b611b8718802304e4188400b818a07bc0628dbd007604fc04680e900ae00b403b854d002204ac0038481009a002c0ab86430b8616e42f18299009610240b784c300a60c0c18d8031008b121424487f880631c643e887df09761ed2005c593006204a402281751b9e37dc005404d81ee05cc0bf804c80af114c062403b818a36f401680e9090200ea025c007101212243f9403f800e1cdc2428734807717140ab803104de04a40ba80450186002a016c10d027e0f740484011802204fc1ea83d10a5a028200ec26d0631004609d83db07a2150c29a848b0152004c0c5803f0849001e016804b02661f9c00380110fb6004c00e803b027e0f6c0c5848b07a2109405485350a8600fe11e807f001e09ac114403b8e42004c3de83930032043c01d812d0e7900660098019012100ee0878c6500f61cf200ec01307820dbc1b8831c80330f6c0894011829a04cc008873d007e001c390804b0fce015c3b8801d02661d6402587e7000e1c84008873d007e015c3b8803b0f3207ac03687bd0a960f9408a8077010607f43278a4f049a200c0c9809f01ee0062041c13300961f9c003872100221cf401f80570eb2053c05f82c880db0d2403e80e701262f8c3508c550bea1a5a02bc23d001e36f403b808d0f7a039c34c86af089a0f2440583eb005100fe099800700ae01b403f803f001d01b6099800700221cf401d813300da049c0ef8082824f06e40934131821218ba093c06d0266020a036c1330022001c025805707861f9c40180bf0312202c20483f1024e06e4036814f02c2308a093c79904de077c0a781611a02090c686406d900602fc0dc814f02c234042798d0880af1c8411e8771003b0c94118878680230f0c09980070e42012c3f380fb025a04fc00e88030312202c20483f1183a32a408080ed0022319a00ec133000e1c8402587e7025a03ec09f801d005a0b743d58057194201b411e8799032e01fc3ac406d81f61c843b8808f00f2314a02bc7210fce04b407d813f003a0f0c1e280ed0f3208f43b8808f00f2319c2028371083a01b4632401d81f6329407682fd00231e6411e808e800f04cc00887ab003a001c1db8013009600b40c48213098a102415685410262191c6c5401d899a200a008c00700220f8c09a802c80230a341804007815e04cc0038189003a049c00887db07b20f3a008c1330f7a05b40088133005a066415587f10ff6120c0cf8806802305b41808285066e012c09987e7005a0a5c3e582b1056a0e1c1f683ef09d62f6c23e8c490d32158c00880570d46199c1b5416d82660cac12b4127824e200a00ec133000e062440181270266001c00e802d055a06ac3fd8481035e201c24187f1051e115c6ce8d7902da02540ad854101be094c00741af8b6a18020d5c1330312200c27e85a7099a1eac0f0808283330a3c180401d8266001c01684810332007412b85b5091e0abc28e419982661fc400381330312132c4014189826602fc22f87f1100e120c3fd814989ee00ba003c04b026600b40c4858d017e1fc400381d108120f6426b87aa800f066426285410a66110c1568149014a001c25c824e833314fc26241898266200c016804b0312062c1ec81268317163c0f1418990061f9c40587db0812049c3de833707e205b439e818903161e6407684bd19ad062e39e87bd047a0c9412882530ee202543c3825503ce02042ae8401098231f20c4c73d198230b407681010f3231cc11e809482db0f9c0b6417986060c1418d828506c105b61818135855e0c12099c02d09021acc1f982ac809700b4240804b074a07c41564127899a1eaa065c4810081012e240825700830794061403f8eb2114c01f402d89020104016804b018b08f403f800e809707bc15d8dd30eb200fe26c87f0805b00fc0168481018a049c025857502de032c113841f03ca09ac165404b807e049c062802d0902012c0f2819102c202fc28f850304d61882025c04b04ad049e062803f009600b424081df021206d40c788070fe205bc24187fa81ff05bc0c740cb8aea05bc1ac818a818b00fc025802d0902)) (q (ReplayFast.packedGroup 6 0x2fd4091811705022fec5f285ab0196140c00184b70c7e1a340d080f105d1010e08f8be2806700545f481450612019c5ad802b0382018401285fb166217e42ec8a8706be39d40b280af013600ca002c01517d20514184806716b600ac0e08061004a00142fd8b310bf21764543835f1cea05940578217006702a45f040058612019c5ad802b002a2fa40e08061024a2f8401981650c7237e42ec80431cea001405780a906be0152019c015041a2fa200acbf5002a2fdc015806716b62fac0038bfd003e2ffc25f803301ed0056061804917e600ac0e9817717ce019c5ad8015013a1784709808d17fe018404f850517d606fc05b4049805601840338b5b08de05dc0318be717f60054185804917fe144402882bd17f10126015806716b605dc5f384b301b900ae0328bf717da0124015406597da03f4015c00717fa2fcc015801f17fe01c45f482c517e209f407a818117cd00ae5f58bf30056019c5ad8bf717ea247c3428de900e210cc5f4402b80ca00ac5f94065809203f45fb404980ce2d6c0038bfd03022f9c00a807117d205045f581c7013a17646fc81650c76081c5f080ad06f601245fd402b800e01c45f4806517ee07940338b5b17fa06045f38015005602745fd85d90bbe37e42d781cd01ce024a028c411010a0272024c2b317e20af45fc806716b60144024406597fa007c5ff846300c902de0d281da80c7018c038c17b0185018e0388bed055a0dec5f080bb01421764704806317c501c61b882ac800707040308a5f150e39d400180af09ca02ea034c06900e100ce00a806101b200ca00fc01f17da01845fe851705a60ae416782c516b62fcc5fc8bf1019a39d413e85d9161a37cc6fc80b717d22fac29c863b040e2f84056835f01460a8205bc46d02ee13f45f58be7096e050a01ac53917d5007e5fe801f08d62fcc1698b5b08b20b3c1628bf917e2005c13e80cd006a17646f980a30545007e5fe85170a02007c25b8beb17c605ec5f4839517de16ac01480b681fb0ae406140a3800e2fd45fe830f00c9024e0498be48143018473a407185662ff2001c04300060592031c171055a081c1af80a280a3048c5f14049804a104418580630bf61a44031831b17ea01441838320805700ac0bd8be88057116418480630056118c5ff84fd0d1612dc5f78beb028a01245f1406780e202845f2406380c6019c07e406585722fca030c06500c203f65f2807116b503ce0e280f281ef05dc5f340f38a1e0772073c06301cd027e0be817b02ee11b45ad8be7002a02742ec8b0d013d039e063811c813f2fb427e84b7013d037600a846d09fa12dc04e80d98bb22c3404fc14317d501c606182c117e603640c2818317d22f9c0388bed0382111c31c8687011e027c0b582cd17e103660be80c280e3081c5f4821100e22f82050c00717ea2ff41698bf7058202845f940d5860e2fd2065c0d71c75030e0038bfc814306145f680a1022e2f8a050c0a100560c1c03385fb0d220b54033830717f2030c0d940a183820282061c2cd033902860be8be8813f0d7c04f80a117c1027e1b1809e81430354054409f85aa2fe204ec0630065024e1378bee80d301a428a8326812301a40e78316811f0c3c5fa408d97da07142888069011a2ff40d486850bc23af419c408d838a01a418b8be90a2205dc5f380150bba00ca043c8250107136c439406d89ae2082029c031111101460288c7b05e62fda028c2f905da2fd201fc81511ce01f446940318a4a18ac46a400b855e3672003c051000e02fc2a480310786002c24081090b86147c0f28523007e07d420a800f00ba09a432685990a06123c17d829107d100fe240800700a207942e18523001600c41e1803f005209ac13a813d049602940b485430a82367415782c31b1900fe02880070a3e12040f2803f0015013609e8274807f02fc0268502800f014400580070902014c242806d007e1d4c0f28039031e06440b780c502c100fe03680510016120401c803f02c207940c8403f801600e40038053090a0144018848100fe031407281e5033e01dc04580870256063c0b7803f0f4a1edc1448337021501b6084805080a7014c028800b090204240f2816101a1014e11e878f00a200c4005800700fe031407280770116021c0f7864d02561ed439a87df1b820cdc1c886ad0c310146028805280af077c0b04051817e1514239404d807203fa022c28f08ad00c6018804d008a013402980bf00a21ea4266880080a3013423f404f809e0e241c887c2809f1ebc1c687b2809b004c003804f07b20ccc1a383cf07d6013423c830506520a3c04f805102f21f9424487de80a3284424485e8809b0cac23c40318062067c018804582120042018c0830fb202fc26487d6805b10140144019866a0e241a7400b800e1204005802d00da011405f8031009a015c3b2876f0eda0064243810f0ed61c9c21f80fd043a065c3a0404d8062002c026823d013a1e2a026c031008a02fc036802d00161d943af876d0026006408880d90e4e013407e84bf0b92094413484fe80630f0c02880570016043c02280bf00da00b4048803080af01440fc804480a30114036802d090201443b7808d065901460288045017e01b401680070902121c02b809301ba11ca046c15d0089015e02b81bb0ed5015e046873702ba0a4422a4051808a03ec02b808e808b) (ReplayFast.packedGroup 6 0x5c04384d701aa08cc06340d5810e08cc04384d70996267c21880b7023d021e09d84d7010e10c406a4087927608d4043882e8277132c3b64087816e021a09cc431016d04a6119883c823f08cc09c411389a62672068c16f023d008e01180f9029e077c07c81b7029d008e011806d83ca12cc068402380da03e411b802300b501b600b80f90226008c0364113802e008c08940d5810e035208fc0390319044e26c84d711e5043600b811481ab260c269894e802b005406a40638102018a015c0fb005502de259811e810f135c05b406d91f2136c4a740498b86012202dc08700b601b207cc545018203e408680c10c42195a086c26b0416195a01ac16f0069019e0338013081904061a183a10aee02941bf40e1826e038207cc54501821a4c06080170466173a074c0e902510396072811281d31354269890281cb134c26a88f281b708cc4a440d98cea242c26a89d481a7135c26c8902819f0e3c32c40c989ae031e26889a08107020c48e84d3126d0316062882709a62082062c4db09aa21e2041c4db09aa283a03fc4d9121901ce0a180cf09a22092037c58f06ed00ce01980d880b71364041403389a613445044017802e16e401980c48087132c45f401b89b222ca00bc01b002e01cc326803701fa054c063404187b2062a00dc041002e03146de80e9003603243128453040e01fc0fb80070ca612cc0f280e501b6013c02d4041802e01fc06284530c4a03a4064801b00720eac021800702ee04f4329819f008203e4217839109ae1f7a020c7b509961ee200dc01700fe00e406280c91b7a189400d84b3033e039406d8007027a0d0413f842e8037005c062862500fe00e400d8041000e013c09e84a102ad013e02787bd0fce0e1c3e54041802e03146de81ef01a601040b7815680830f2c115401b818a006c0ab4017802e010408040178282056400b8dbd00dd02e626788be80b7016c6a680b90c91005e08084b301ca04fc086801682030314080813b02ae05040ae81590ca502e654386050a7208e46988175017104060a080c5003605640ae81570ca5006e155810102de128400d841e82af140426140d981b2283a0a9c15d029d054645e8891057e22120a7c14f09aa134c2688916829f053c49384db140d053e26b84d91235051645084831145050e0678826828303a406240cf89aa136445840019abe336c6a68d6f18fe000462540c781d20b8413640b997ba031c05c80cf19f104f605781f7040e08e42d885df0279016e6258d4d00b6357a09ecbdd0852312a080c4a1020103d613480f4824712940914035892600d200ac4a9002904ce2df80b2814302842688132827707bc2ba816f0c1104e611b883e826b138404e41338992272201bc5c5027a00da096c9c3072226aa00cc0810031044e08988fe8253243426d89a0824f25e41c8895e824b15542ab89b080e30a4403841238522115a090c32b0331047e01c811d83ca045e0b8818e811f023c48484cb1215023e26784d9139100d62b98034802f039431085c303ca07ec0478016822b045411986ca822b251411b884e811f023c291411389b6254a088c4cf11fd043e15682d6821704f40714105885a1bf2081c3a3007204f4070410182de1a7a023c5130a0e011a02cc335010201641a740fd83be17140b140f787c6364a07ac26b001d02e65ee80b9193903ce12a8248806715c401940f184d6127a039c5c500e503be2ae825b05cd02361478092811710ec046407f811601fa06ac4a905220ed4263859704c900f634080d512d5000e01e800280cb0194040805881cf180c2d6828a81bb12ac30a40d989ae295a06ac97d07ee2592066c54b0645032e4878901046220a2031c6630cca1a742eb85ef1b66018c20983c8818700ac46740bb82b606f2029c4c90ed900c6018805311d201e44b0400b8572002a000c101000100ae015887f010220c205bc4d112a502b622080a389560872050c9cb0996275202cc05903f9027e2d08982813b156c313405b80b6069a000c1210001019e2e280668127110432840918742162a047ce0b000e09bc5a88b1c806f0f7c01b408d886a10f42c04085896a13b2038c4ad0b0501a60ad8045895a0112020c4b30081019e1ee83b280cb02041a9406381020412030c28f045900ce135803280ab100c1a38152807f00fc02a807b010220da02ac88500f22572028ca0309b62482024c58d0b31010e0f786c8806b0aac1ac403383de389c074402b8056238c03c8956805701ec03e88ce804b14d42a18228803f16fc1d8858702f609da00bc5c302ad005629980ee801b065c1234005866a0cea001c017000a000c00a8be9015a02a410380af001a17646fc8034801b019c5ad80a10055000e00b8003000b010c5f04003803e2fdc006800517e600545f4802b00c2019c5ad837506f62fe45fd841100062fd434a832100d2067200bc00d005600545f481c100ce2d6c03080251662019c5ad802b002a2fa400f8bf714be005c5f8800517e60ac40014017802e027200fc033000e007a019cbff000a2fcc015801517d2019c5ad806105720adc0018bfd0c9203ca006c0d501462fda002c08f002a2fa40028bf7006600ac0e0806716b60184006403388c6118400f8bfe800b2fac00a8be900ce2d6c01581c106120184006845901222ffc0a2800517de00cc0218be117c6)))) (q (q (ReplayFast.packedGroup 6 0x21c413984c5028a13e464f40558002061c2df84fb006a008c1ff8017001620cc0c3897702be15a427d803d870a0ed44be897909c6259404d85bf0a8e00b419a82a5007a01bc399838b0d321be426a835d00fe23da005c0230002002c02a808900ee2712044c001046e005c49f407782be14cc011800100aa01dc08489c309a2028c4e0407f84aa04ca03bc02300020154483807709b2270203bc0550046000426d84d51336015c4e14055802e002c0488055014a01dc0af85690a6216fc00084d100fe042404489b080ff000403f819f01a502262688001021203244a280cd011226aa03bc4fb02be15a400089af00ee250404483b5135101de000815f0ad226bc0c389c709f60e1429b85bf04060ed403b89a90626002434d84e30bfe272a052c091014a02a600b80a0814b024400089cd00021364268890f0212276a02ac0910002005c02a87870143000404385d080ab024400083ff139e015404cc001030e13ec2df803583ca00d2048c017014202440af84fb0a660b0c6ce40918016000405289470122026407c815b09b623c2052c001001608dc2a280cb0122136c04c40a181220cfc000854501d10266000893b046e268a048c19f00160004147853d1b3a14cc0af80690cb608dc029811481130e4c1fa855b02ce009434d80b50735009604481668017002c00080251092024408c884c8123000426784c90121009600080988017000401188471082009442883ff07e6214c421800b1092026626c84d101232074084884e80170fd419a83870016106436186c10d361be41a6828508a214f442586331099002e2228387012203b414282f708a2002c42540918636137428485eb109d009600b802480cb0b1c08b40258002021c4248025022a02ec0cf881d09b620fa012c4d509a62074034883e804713b4012802300ca21ec0d688c30d9a0194011802510f606b403488c300771354414402580ca13b401180250212134c46140258046019426d84ed1051008e00b800100ca00ec0d18001003a00940328023033e01a441c84d51035008e03281a3000200740128023105e056c26d881a80f30004325895480eb1364065406789a2276a032c00100ca005c03382370eb9019e27680010f0e019600b8235046213b43b8406180f601e449e40578946057c2998060809f000408e404d8a4605fc0874047829a1354268801711f200043054041853a10ec232402d802e25640168001134e08c43148880805b286c00089a7046600b201ac11d05a2148a016c01712b100a62df84a90a5500362ae800c804f0fd40238110804b00042e8401987ea0ef404e40138956057a006c00d04b61462005c3350ab20fd41c3809d01da0a9437e86ff0e021a6c30785f106260da420d8021004e0a740734009870e0fd419a809d054a1bf4380869b0be202c403a4001802e002c00480010a8a149c008400980ae00060008013017e002408180188013002413584fd03ca013200cc00100ce0352009c00101fa189406887f102c2037a000c625000e006405f85450002029400985b9001209ac01480f1085613f40b4862d004a0fac25381e50c3e079c2e68d9d04ea052c14282af025636340488385005a00d42d985530af500d63b387b300ca1cca016c7710f7a019439e4013806a0282000c019017e152431280070132002413580f1005a13f400984a703ca013c04a8275032a000406b810b07a1006631280d10ed21fac3f88019014a010431e826b0ea218b4262829a8083034431287f10fbe1fac1928007006a1ed41c882590dd61ac4020850109860752020c7f30fbe1e3c08486a500221cd4020814f0fa100d60098100803303443ef80070f8a0e3412c86eb0dd21a6c37c80350fe603c40168735002600643da4035813a139c26e84c30fd9002e0938125006a05bc2ba849506b211dc21f80bf0152089413584ff03ca170c005861e824f049c09280bf001209ac31084fc824f049404cc0bf0a8a0262092c01701a21c643b482370c4a1fc2088c4e9071a142410c404582b6011407c40dd8b7e037206ac1a3077600e406a410b8a76190c012410592f2135447b40ff8eda1324088876c81e7263426a890081c30a3c0498052819f0c4c6db80ce81a301b4312814d0d7d007e0f98267003d015e00b803901c2015c06840ed820a0272070c4a101fd01b60a6806d002e1364336874080db11140a6801702c2134426c806d0ead037e01b802281ab025408540a181be025401c83ab01c1021e00b814d0281018e09b805e803b001c00b80630cee007411980a101aa13444c74063803a08cc09d801d05ea04f202ac4d113b9007600e86770142134426c89dd0212244200ec055003a152c07b808680ab054c00e80550b721a9c26889bb00fe270c4cb89ab11be251407680b300c603ca02ac01d09961e0c268808700aa117c4d88149132e26ac09288df128a006419a89d303d604ba050c0870142012e1f1804a8143049c06a80a10466050a093c017010e054c09f819f024e021c0a9813f033e04b209fc01702ae053409f41578c4209546e884dd0985054e1778086824f08cc2688126825b1344096414f81da11320a1c01709e904f6119813c81431114050414181aa04fe09f8233018d04fe06a807f89a201fa09ec4d10edd047e21a856081ab067c04340c789a2136447f4087888a) (q (ReplayFast.packedGroup 6 0x11e01e812100f900f600b802b12de25c400e896d0242005c08488f509b6252a015c3c7076a0ee431483a9007a01e4003801700560e1425a834b0a9e011c030c0351115011e19a834f0d321a8c02383f5057e0db4107800a808f1ccc0238896807b001c00b803d119d011e0238060807b0f1c31483b507720ea43848957007a011c4b1407780ee000435a407b841e187203bc0010a5e094c053404780f6033a007c0a1000219dc00780870212005c023807680d319dc0a6806880cb01944ce40a18cee00043538001008a02fc00b805380a608cc06c402f806a00ba04fc1e5094616ec6bf84a30b76148c16180ea813b031c47c84d50edd01d650a84e1142d01ae12d81ed0aba0cd41fa8201070e01d2033c03500cd010e01a887e800f010c003806b013a291c00b865f077e00d444e409d8086001c03585fd0fb5022e05b801a805700ac061406b8116042407a806a8117005c4b7807d800219ca003c0430116001c03e80450c7a021c03f40078116010c6e380070442024e2688a388117010c03e8dc70116024626a8920811708cc000808989aa241203fc233136901f600b850509a2014c269896d01260a3c4a54061846226ca015c02b00c208c4408407990fe08c44d240438086292c1e3801712e600044df804314960efc35b40438086005c4b94043800219a2017c0a5005e006a01dc02d14020c7c50b401b8036151401d401b9052006c05c403b9166010c00dc01b118601e44598545007501e633c801b821220a405f801a80e300d43844067878e0efc3844055802e00d60008067046208d402a80710b76125c25880350b8101c60338231046a015403884ab0a8a004c299827301c901c603382310ede019c118823500aa0f1c32e84d112fe01e44c380710752259a038c4e300e2019c118823500aa00241da895a80f3019c11882351b8e0152038c067046208d402a80850079019e03380af096a002a033c0af001612b40388237015e00044e6800b0966019a038c0af001612d4057800b00aa12b4050406b80020c62029c0530edd019626984d713950186363806111b201f446540578836095409583ac80432424043890e800f132452140058122015c43480210ace218400288650082217c032886309ce10e4003404180fe024401085670afe21840028865086a07fc003c091004215ac41e805700f201fc2b4807110d2216400b870903d2153c04e86fd1cb20cd400388568043008432e80908043024443080050c8a2192002c07f00f201c402b8869012200141fa83a910b1001602b886909c6156403f838500f201c400280910e1a14a437e86ff0e021a6c30786130be2134c00383a910ae2164189841b066a0fbc020806b00420a940458e5908ce051c10a820480ff0f1c0484079810a024202bc07f096a0242002c091000a015c00a885e80af0014240809100ae21942418861000e142a02bc481012200140038654800b01e4431800509922192002c00510be01e4431809100ae133442a407f87fe0242002c091000a0224432400580f2218c21b8857090202442dd801705fe1c2441e830d10b20cd42ca85e50b82067c1c2800510a901e604f885f10ae024400b870900f221942dd845f05fe21a441e81e90aba01fc42c8085014601c203fc07f0121028e2408335070e17fc34d8e5908920fba03cc09f10be120c03c8090813f019404f886480cb0194048409f812202b426a881e8123219c00b8709000204a2044c48300f319744304065850e128c29e843103ca019403c407f8b761af2020c55f008101e6253833e80ef000404f407588021bf4225842c807b00f403a810912f101d601e84d10a8a25d201ec07512f616fc03b807912ee12d43148625048a0f1c1ff8709007a24fa03cc0750cba25ea03bc07512f612c42e083bf004501d6082807900ea08bc03b407980da25d203bc59d11ed01d603a828f129901d626d88f680e3005c4a4807513e218a403840758002264c00b80da80e3217400082311325013e2708018809b16144b84007809a001c1da83b700ea001c1da83b7009e01c4459404f876e0ed4003804d0a96013a03ac82909b2133c459811b117d013e26b84cb10f622fc1f18048809b001c1da83b711861b3400383b5076e230c14884c9012622fa003c3b7000e0134000810c809b170c1cf83b701521294091867105220134168804e805f005c0834007875e0ed41db8077076e001c19e80a8800f0edc00384d3099223042a580f710ed001e1db83850aa2134c003857d0dd21be4017807500f204d435588770a4e22da03cc39f076e13244494075867a00be03683850aa2001c2be86e90df20e7c1db888f09d204d435584dd115e00bc45640698002003a02ac0af0002005c03c80cb00ea261402a84ad015e067c03440758002005c03a8079802e15144c281090cdd01d6057807480d3002c1188235002e26342688985002e002c11a8231131a134c03c806901e5015626d80788047002c011805500ee08c411a801712f501de00088a90cc2005c419405589f60ed400580550462008c0af8569111a0ffc455854f030e228c440833500fe01dc108820f01220224452409183d210e4273861b0b121bfc2e985a506ca11a2044c3cb02bd01fe000815f0ad202aa03bc00b00aa08c4011815f0a66061c45183ff1156026445384e309a6) (ReplayFast.packedGroup 5 0x5c03340158012097425780108027002400984ab0a663672008cdd50011003e3358008801b0214004c0190012003408482210021002600a800f00aa00240008138804301ec1004019833e006200ec38701d90036006800e80370fc407740098012006a00cc00904ad0056004808280230024019400f801217b2006c1310013005c0a6800f001208cc00680e4801f0024119800d0ede038400780090466003404e400f801208cc03680450ed100360cf8035001208cc3848001021202dc21885ce8013000400880a90012042405b8431011d0026006806d0002004400780a9007203ec00c800907560054071801d0096025200ec001002201b40324019800201b40088579015200dc07e899d09b60082008c045002200040228121011a014a006c00100da003400c88db008a232426784db11ba023446b4019801a0064000806d01521a944e58063022500662bc84ad003200ba006c00d046600d4384801980020172006c23300da2344022800d119a048404680fe801b08cc03688d1008a136c4634007801a001a00ac017026e00743bf82330ed1003603b806e8013273c4e589c1004e26ba003c00d1b5e001c006802b004a005425480dd00520f1c3148385077200b400489ad002e08c44b14009801a0f1c1c2802d013e00f401180090076006201ec00d013e137401e8a3109c20554517403d8ab600341e3838507ea00f42f3860f0e021b1402b85a2807b0fd4006809f088a00f402084e3008e285c24e8da2808326dc6d88a12807b13742ad800d013e12440aa82970c6201d2016c00d013e225c445889d10de0c7c00c804f09ba055444d4025801a021400b800d0c5201c40068629000200f400683c7076a18a4024800700c2009401a859e804b157400683c7070a0104016889701360092020c00d0b7e010c0cd804d00d60102026c077033600ac31b84d710dd0126006862900aa2262006c00d005600040438017006a012442289b50d4a151404489ba8093005c1198764801b01240068a0309a60424523404980a2003603b800d148e00ac1f38049148604242678920801b01dc2688a39009a00ac2a2800d0b220f8405e400d800e013452184e109a228e42a2892113da000400689bc809b13440468a38808f26d404f89ba807b00d4422402b800200ac01e8047012600ac023803d0a8a0242023c04d008a011a026c03d002e022411984d511e9011e00e80170c1900f60158047007a291c00e8a36807b00f40268047003a01fa026c047005628e4015804d0996290a026c4310056005c026808a808f00ac0238a47024200ac0848050808f00f4023807d021208cc48284db1331))) (q (q (ReplayFast.packedGroup 3 0x1a6c328835106250046004800b0c52003c02a84d309a221ac441828f0025002e004800d0c52000400c800f00161aea006c009096a0262005c00900aa18a46d78001001a01a40028019078e0e1444a884f114e231440b8521066a1a6435186f907ea0082003c65d001100160048dc700120094002800702be14dc31a8009000a057c29b801f0b7e12e413b4005800a001e25a8008800b009409b812b002a005c00880350046002c0028009078e0e14003826100360f9c46284d310f90096004802500be18a400a8017006a0312012c0090b7e105a003c0090b7e001a00ac0090c5200540848009013e015402d40198012) (ReplayFast.packedGroup 2 0x18a4000800700d200641e38385066a00340188853117a206418981e90d3201640a5811f116a1514060882b099e2302006c009001600341a585330c5236bc0038069000a005c00785bf09a6004c01f815110ea095434780b300e5004e004801100160d2c2998629001e001400b84e30d56134400e86fd050a)) (q (ReplayFast.packedGroup 1 0x18a40118009001618a46d780010d12002400c80110c5236bc002880f01020d2c2998017001e025c2a2868f1046000c4364001801200440028017001e) (ReplayFast.packedGroup 0 0x5c01a8009096a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25016 : (runProg 6 (evenMask 217) (s25016,get4 s25016 0) p25016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h54 h64 h69 h79 h84 h94 h96 h100
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s25016 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u69 Z4712 69),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5709,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2433,(R (R Z6901 u70 70) u77 77),Z2433,Z2433⟩,Z3422⟩,⟨⟨Z459,Z4861,Z459,Z459⟩,⟨(R u1 Z1672 1),(R (R Z6040 u70 70) u77 77),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,(R (R Z7182 u77 77) u101 101),Z2666,Z2666⟩,Z3645⟩,⟨⟨Z657,Z5206,Z657,Z657⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),(R Z6464 u85 85),(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z7509 u85 85),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,Z3885⟩,⟨⟨(R u84 Z1009 84),Z5404,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2239,Z6763,Z2239,Z2239⟩,Z3118,(R u69 Z4352 69)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1386,Z5792,Z1386,Z1386⟩,⟨Z2485,(R Z6955 u70 70),Z2485,Z2485⟩,Z3470⟩,⟨⟨Z518,Z4883,Z518,Z518⟩,⟨(R Z1787 u36 36),(R Z6188 u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R (R Z7295 u77 77) u85 85),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3715⟩,⟨⟨(R u7 Z719 7),Z5290,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z2052 u36 36),Z6576,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2928 u118 118),Z7604,(R Z2928 u118 118),(R Z2928 u118 118)⟩,(R u69 Z4044 69)⟩,⟨⟨(R Z1049 u5 5),Z5461,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2272,Z6807,Z2272,Z2272⟩,(R (R Z3233 u61 61) u64 64),(R u69 Z4528 69)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4803,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1447,Z5832,Z1447,Z1447⟩,⟨(R u121 Z2538 121),(R (R Z7023 u70 70) u101 101),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3522⟩,⟨⟨(R u28 Z558 28),Z4900,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1854 100),(R (R Z6272 u77 77) u101 101),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2738,(R (R Z7340 u77 77) u85 85),Z2738,Z2738⟩,Z3758⟩,⟨⟨(R u1 Z814 1),Z5321,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2102 57),Z6652,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),(R Z7672 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 Z4192 69)⟩,⟨⟨(R u7 Z1135 7),Z5488,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2291,(R Z6850 u101 101),Z2291,Z2291⟩,(R u126 Z3304 126),(R u69 Z4592 69)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4821,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1574 u32 32),Z5871,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2623,Z7073,Z2623,Z2623⟩,Z3591⟩,⟨⟨(R Z597 u92 92),Z4975,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1888,(R Z6356 u85 85),Z1888,Z1888⟩,⟨Z2827,(R Z7405 u101 101),Z2827,Z2827⟩,Z3839⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5381,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2194,(R Z6718 u70 70),Z2194,Z2194⟩,⟨(R u57 Z3033 57),(R Z7770 u101 101),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R u69 Z4272 69)⟩,⟨⟨(R u84 Z1221 84),Z5537,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z2390 126),(R Z6884 u70 70),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3357,(R u69 Z4656 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4728 69),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z1342 28),Z5741,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6912 u70 70),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3428⟩,⟨⟨Z479,Z4867,Z479,Z479⟩,⟨Z1729,(R (R Z6056 u70 70) u85 85),Z1729,Z1729⟩,⟨Z2677,(R Z7209 u101 101),Z2677,Z2677⟩,Z3661⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5216,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u7 Z1984 7),(R Z6480 u85 85),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u54 Z2881 54),Z7519,(R u54 Z2881 54),(R u54 Z2881 54)⟩,(R u69 Z3988 69)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z5412,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2245,(R Z6768 u77 77),Z2245,Z2245⟩,(R Z3123 u92 92),(R u69 Z4380 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1390 u92 92),Z5799,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2495,(R (R (R Z6976 u70 70) u85 85) u101 101),Z2495,Z2495⟩,Z3489⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z4887,(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z1791,(R Z6212 u101 101),Z1791,Z1791⟩,⟨(R u100 Z2706 100),(R Z7304 u77 77),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3725⟩,⟨⟨(R u7 Z725 7),Z5301,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z2067 100),Z6592,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2950 121),(R Z7619 u101 101),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R u69 Z4064 69)⟩,⟨⟨(R u54 Z1080 54),Z5467,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u100 Z2276 100),Z6813,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3254,(R u69 Z4544 69)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4807,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5836,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2563,(R Z7031 u70 70),Z2563,Z2563⟩,Z3547⟩,⟨⟨Z564,Z4922,Z564,Z564⟩,⟨(R u100 Z1858 100),(R Z6288 u77 77),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z7367 u77 77),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z3763⟩,⟨⟨(R u1 Z827 1),Z5333,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2136,(R Z6672 u101 101),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7676 u85 85) u101 101),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 Z4216 69)⟩,⟨⟨(R u7 Z1143 7),Z5495,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6857 u101 101),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3318,(R u69 Z4608 69)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4825,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1583 96),Z5972,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2639,Z7081,Z2639,Z2639⟩,Z3606⟩,⟨⟨Z603,Z5020,Z603,Z603⟩,⟨(R Z1897 u5 5),(R Z6404 u85 85),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2839,(R Z7455 u101 101),Z2839,Z2839⟩,Z3858⟩,⟨⟨(R Z941 u20 20),Z5389,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2210,(R Z6732 u77 77),Z2210,Z2210⟩,⟨(R u121 Z3047 121),(R Z7784 u101 101),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R u69 Z4292 69)⟩,⟨⟨(R u57 Z1239 57),Z5562,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2396,(R Z6888 u70 70),Z2396,Z2396⟩,Z3375,(R u69 Z4672 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4743,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1349 28),Z5758,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2459,(R (R Z6923 u70 70) u77 77),Z2459,Z2459⟩,Z3445⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4871,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u100 Z1752 100),(R (R Z6080 u70 70) u101 101),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2694,(R Z7235 u85 85),Z2694,Z2694⟩,Z3689⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z5221,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨(R u7 Z1992 7),Z6500,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,(R Z7553 u101 101),Z2888,Z2888⟩,(R u69 Z4008 69)⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z5423,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2254,(R Z6775 u77 77),Z2254,Z2254⟩,(R u126 (R u121 Z3157 121) 126),(R u69 Z4404 69)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4791,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z1397 28),Z5820,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2506,(R (R Z6986 u70 70) u101 101),Z2506,Z2506⟩,Z3500⟩,⟨⟨Z547,Z4891,Z547,Z547⟩,⟨(R u100 Z1846 100),Z6232,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u84 Z2710 84),(R (R Z7320 u77 77) u85 85),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3735⟩,⟨⟨(R Z779 u32 32),Z5307,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6616,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z2954 121),Z7628,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R u69 Z4092 69)⟩,⟨⟨Z1088,Z5478,Z1088,Z1088⟩,⟨Z2280,(R Z6818 u85 85),Z2280,Z2280⟩,Z3260,(R u69 Z4560 69)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4811,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z5857,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R Z2607 u118 118),(R Z7047 u101 101),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3566⟩,⟨⟨Z574,Z4946,Z574,Z574⟩,⟨(R u100 Z1862 100),Z6308,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7379 u77 77),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z3793⟩,⟨⟨Z884,Z5369,Z884,Z884⟩,⟨(R (R Z2161 u46 46) u58 58),Z6692,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),(R Z7699 u101 101),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R u69 Z4232 69)⟩,⟨⟨(R u7 Z1149 7),Z5499,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6869 u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3323,(R u69 Z4628 69)⟩⟩,⟨⟨⟨(R u1 Z404 1),Z4852,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 Z1642 96),Z5996,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2652,(R Z7114 u85 85),Z2652,Z2652⟩,Z3611⟩,⟨⟨Z615,Z5193,Z615,Z615⟩,⟨Z1928,(R Z6428 u101 101),Z1928,Z1928⟩,⟨Z2852,(R Z7475 u101 101),Z2852,Z2852⟩,Z3863⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5395,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2220,Z6751,Z2220,Z2220⟩,⟨(R u121 Z3057 121),Z7795,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R u69 Z4308 69)⟩,⟨⟨(R u121 Z1268 121),Z5570,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2404,(R Z6893 u70 70),Z2404,Z2404⟩,Z3384,(R u69 Z4688 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4750,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1367,Z5771,Z1367,Z1367⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6937 u70 70),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3454⟩,⟨⟨Z493,Z4877,Z493,Z493⟩,⟨Z1776,(R Z6108 u77 77),Z1776,Z1776⟩,⟨(R u100 Z2698 100),Z7264,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3707⟩,⟨⟨(R u7 Z710 7),Z5264,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1997 7),Z6516,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2911,(R Z7577 u85 85),Z2911,Z2911⟩,(R u69 Z4028 69)⟩,⟨⟨Z1038,Z5456,Z1038,Z1038⟩,⟨(R Z2266 u36 36),Z6789,(R Z2266 u36 36),(R Z2266 u36 36)⟩,(R u126 (R (R Z3210 u94 94) u118 118) 126),(R u69 Z4416 69)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4796,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5826,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u57 Z2518 57),(R Z7005 u70 70),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3506⟩,⟨⟨(R u28 Z554 28),Z4895,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1850 100),(R (R Z6248 u77 77) u85 85),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u54 Z2722 54),(R Z7330 u77 77),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3753⟩,⟨⟨Z797,Z5311,Z797,Z797⟩,⟨(R u57 Z2091 57),Z6636,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2958 121),(R (R Z7654 u85 85) u101 101),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R u69 Z4108 69)⟩,⟨⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),Z5484,(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118)⟩,⟨(R u100 Z2285 100),(R Z6826 u85 85),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 (R u96 Z3294 96) 126),(R u69 Z4576 69)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4817,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1565,Z5863,Z1565,Z1565⟩,⟨Z2613,(R (R Z7062 u77 77) u101 101),Z2613,Z2613⟩,Z3583⟩,⟨⟨Z583,Z4956,Z583,Z583⟩,⟨(R u100 Z1868 100),Z6336,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7386 u77 77) u101 101),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3830⟩,⟨⟨(R u84 Z901 84),Z5375,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2185,Z6712,Z2185,Z2185⟩,⟨(R u57 Z3029 57),(R Z7719 u101 101),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R u69 Z4248 69)⟩,⟨⟨(R (R Z1204 u20 20) u32 32),Z5505,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u126 Z2382 126),(R Z6873 u101 101),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3351,(R u69 Z4640 69)⟩⟩,⟨⟨⟨Z452,Z4856,Z452,Z452⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6016,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2662,Z7141,Z2662,Z2662⟩,Z3632⟩,⟨⟨(R Z625 u5 5),Z5202,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1937,Z6444,Z1937,Z1937⟩,⟨(R Z2872 u103 103),Z7484,(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3880⟩,⟨⟨(R u84 Z1002 84),Z5400,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2228,Z6757,Z2228,Z2228⟩,Z3071,(R u69 Z4332 69)⟩,⟨⟨(R u28 Z1291 28),Z5580,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2425,(R Z6897 u70 70),Z2425,Z2425⟩,Z3390,(R u69 Z4700 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4716 69),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5730,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2439,(R (R Z6905 u70 70) u85 85),Z2439,Z2439⟩,Z3424⟩,⟨⟨Z461,Z4862,Z461,Z461⟩,⟨Z1680,(R Z6044 u70 70),Z1680,Z1680⟩,⟨Z2667,(R Z7184 u77 77),Z2667,Z2667⟩,Z3647⟩,⟨⟨Z663,Z5211,Z663,Z663⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R Z6468 u85 85),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z7511 u85 85),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R u69 Z3966 69)⟩,⟨⟨(R u84 Z1012 84),Z5405,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2241,(R Z6764 u77 77),Z2241,Z2241⟩,(R Z3119 u92 92),(R u69 Z4356 69)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1387,Z5793,Z1387,Z1387⟩,⟨Z2487,(R Z6956 u70 70),Z2487,Z2487⟩,Z3471⟩,⟨⟨Z519,Z4884,Z519,Z519⟩,⟨(R Z1788 u36 36),Z6192,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2703,(R Z7298 u77 77),Z2703,Z2703⟩,Z3716⟩,⟨⟨(R u7 Z720 7),Z5292,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z2053 u36 36),(R Z6580 u101 101),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2930 u118 118),(R Z7606 u101 101),(R Z2930 u118 118),(R Z2930 u118 118)⟩,(R u69 Z4048 69)⟩,⟨⟨Z1076,Z5462,Z1076,Z1076⟩,⟨(R u100 Z2273 100),Z6809,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R Z3234 u61 61) u64 64),(R u69 Z4532 69)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4804,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1461,Z5833,Z1461,Z1461⟩,⟨(R u121 Z2544 121),(R (R Z7024 u70 70) u101 101),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3524⟩,⟨⟨(R u28 Z560 28),Z4901,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1855 100),(R Z6276 u77 77),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2766 u101 101) u118 118),(R (R Z7347 u77 77) u101 101),(R (R Z2766 u101 101) u118 118),(R (R Z2766 u101 101) u118 118)⟩,Z3759⟩,⟨⟨(R u1 Z817 1),Z5323,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2112 121),(R Z6656 u101 101),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),(R (R Z7673 u85 85) u101 101),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R u69 Z4196 69)⟩,⟨⟨(R u7 Z1137 7),Z5491,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2295,Z6852,Z2295,Z2295⟩,(R u126 (R u96 Z3305 96) 126),(R u69 Z4596 69)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4822,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1577 u32 32),(R Z5956 u70 70),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2632,(R Z7076 u101 101),Z2632,Z2632⟩,Z3593⟩,⟨⟨(R Z598 u92 92),Z5013,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1893 u5 5),Z6360,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2830,(R Z7417 u101 101),Z2830,Z2830⟩,Z3840⟩,⟨⟨Z917,Z5382,Z917,Z917⟩,⟨Z2198,(R (R Z6719 u70 70) u85 85),Z2198,Z2198⟩,⟨(R u57 Z3034 57),(R Z7776 u101 101),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R u69 Z4276 69)⟩,⟨⟨(R u96 Z1223 96),Z5551,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u126 Z2391 126),(R (R Z6885 u70 70) u77 77),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3359,(R u69 Z4660 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u69 Z4732 69),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z1343 28),Z5747,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6918 u70 70) u77 77),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3430⟩,⟨⟨Z482,Z4868,Z482,Z482⟩,⟨(R Z1735 u36 36),(R Z6060 u70 70),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7221 u101 101),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3663⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5218,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u7 Z1986 7),(R Z6484 u85 85),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u54 Z2882 54),(R Z7533 u101 101),(R u54 Z2882 54),(R u54 Z2882 54)⟩,(R u69 Z3992 69)⟩,⟨⟨(R u84 Z1019 84),Z5414,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2246,(R Z6770 u77 77),Z2246,Z2246⟩,(R u126 (R u121 Z3151 121) 126),(R u69 Z4392 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1391 u92 92),Z5809,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2501,(R (R Z6978 u70 70) u85 85),Z2501,Z2501⟩,Z3491⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4888,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u100 Z1799 100),Z6216,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u84 Z2707 84),(R (R Z7308 u77 77) u85 85),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3727⟩,⟨⟨Z758,Z5302,Z758,Z758⟩,⟨(R u100 Z2068 100),Z6596,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2951 121),(R Z7620 u101 101),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R u69 Z4068 69)⟩,⟨⟨Z1082,Z5470,Z1082,Z1082⟩,⟨(R u100 Z2277 100),Z6814,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3257,(R u69 Z4548 69)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4808,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5837,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u54 Z2566 54),(R Z7032 u70 70),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3550⟩,⟨⟨(R u28 Z565 28),Z4937,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1859 100),(R Z6292 u77 77),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7369 u77 77),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3786⟩,⟨⟨Z864,Z5365,Z864,Z864⟩,⟨Z2151,Z6676,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7677 u85 85) u101 101),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R u69 Z4220 69)⟩,⟨⟨(R u7 Z1145 7),Z5496,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6863 u101 101),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3319,(R u69 Z4616 69)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4849,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1586 96),Z5980,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2645,(R Z7089 u101 101),Z2645,Z2645⟩,Z3608⟩,⟨⟨Z605,Z5047,Z605,Z605⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,⟨Z2840,Z7457,Z2840,Z2840⟩,Z3859⟩,⟨⟨(R Z942 u20 20),Z5390,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2211,Z6735,Z2211,Z2211⟩,⟨(R u121 Z3048 121),(R Z7785 u101 101),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R u69 Z4296 69)⟩,⟨⟨(R u57 Z1242 57),Z5563,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,(R (R Z6889 u70 70) u85 85),Z2401,Z2401⟩,Z3376,(R u69 Z4676 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4745,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1350 28),Z5763,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2461,(R (R (R Z6926 u70 70) u77 77) u101 101),Z2461,Z2461⟩,Z3446⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4872,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨Z1755,(R Z6084 u70 70),Z1755,Z1755⟩,⟨(R u100 Z2695 100),(R Z7242 u101 101),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3690⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z5231,(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨(R u7 Z1993 7),Z6504,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u54 Z2890 54),(R Z7569 u85 85),(R u54 Z2890 54),(R u54 Z2890 54)⟩,(R u69 Z4012 69)⟩,⟨⟨Z1025,Z5424,Z1025,Z1025⟩,⟨Z2255,(R Z6776 u77 77),Z2255,Z2255⟩,(R u126 Z3195 126),Z4405⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4792,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u28 Z1398 28),Z5822,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2507,(R Z6988 u70 70),Z2507,Z2507⟩,Z3501⟩,⟨⟨Z551,Z4892,Z551,Z551⟩,⟨(R u100 Z1847 100),(R Z6236 u77 77),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 (R u84 Z2711 84) 100),(R (R Z7326 u77 77) u101 101),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩,Z3737⟩,⟨⟨Z780,Z5308,Z780,Z780⟩,⟨Z2083,Z6624,Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R (R Z7637 u85 85) u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R u69 Z4096 69)⟩,⟨⟨(R u54 Z1092 54),Z5481,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2281,(R Z6820 u85 85),Z2281,Z2281⟩,(R u126 Z3291 126),(R u69 Z4564 69)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4812,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5858,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨(R Z2608 u118 118),(R Z7053 u77 77),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3570⟩,⟨⟨Z576,Z4947,Z576,Z576⟩,⟨(R u100 Z1863 100),Z6316,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z7383 u77 77) u101 101),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z3797⟩,⟨⟨(R Z885 u20 20),Z5370,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6700,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z7706 u101 101),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 Z4236 69)⟩,⟨⟨Z1182,Z5500,Z1182,Z1182⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6870 u101 101),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3325,(R u69 Z4632 69)⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4853,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1652 96),Z6004,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2658,(R Z7115 u85 85),Z2658,Z2658⟩,Z3613⟩,⟨⟨Z618,Z5197,Z618,Z618⟩,⟨Z1931,Z6432,Z1931,Z1931⟩,⟨Z2853,(R Z7476 u101 101),Z2853,Z2853⟩,Z3866⟩,⟨⟨(R u84 Z997 84),Z5396,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2222,(R Z6752 u85 85),Z2222,Z2222⟩,⟨(R u121 Z3058 121),(R Z7822 u101 101),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R u69 Z4312 69)⟩,⟨⟨(R u121 Z1274 121),Z5571,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2405,(R Z6894 u70 70),Z2405,Z2405⟩,Z3385,(R u69 Z4692 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4768,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1378,Z5772,Z1378,Z1378⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6940 u70 70) u101 101),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3456⟩,⟨⟨Z503,Z4879,Z503,Z503⟩,⟨Z1777,(R Z6172 u77 77),Z1777,Z1777⟩,⟨(R u84 Z2699 84),Z7267,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3708⟩,⟨⟨(R u7 Z713 7),Z5265,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2030,Z6524,Z2030,Z2030⟩,⟨Z2914,(R Z7582 u101 101),Z2914,Z2914⟩,(R u69 Z4032 69)⟩,⟨⟨(R Z1044 u5 5),Z5457,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z2267 u36 36),(R Z6800 u101 101),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3211,(R u69 Z4420 69)⟩⟩,⟨⟨⟨Z261,Z4798,Z261,Z261⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z5828,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨(R u57 Z2521 57),(R (R Z7010 u70 70) u101 101),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3517⟩,⟨⟨Z555,Z4896,Z555,Z555⟩,⟨(R u100 Z1851 100),(R Z6252 u77 77),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u54 Z2723 54),(R (R Z7334 u77 77) u85 85),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3754⟩,⟨⟨(R u96 Z800 96),Z5316,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u57 Z2095 57),Z6640,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2959 121),(R Z7660 u85 85),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R u69 Z4112 69)⟩,⟨⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),Z5485,(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118)⟩,⟨(R u100 Z2286 100),(R Z6828 u85 85),(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u126 Z3301 126),(R u69 Z4580 69)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4818,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1566,Z5866,Z1566,Z1566⟩,⟨Z2619,(R Z7064 u77 77),Z2619,Z2619⟩,Z3585⟩,⟨⟨Z585,Z4960,Z585,Z585⟩,⟨(R u100 Z1869 100),Z6340,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7393 u77 77),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3833⟩,⟨⟨(R u84 Z903 84),Z5376,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2186,(R Z6713 u70 70),Z2186,Z2186⟩,⟨(R u57 Z3030 57),(R Z7720 u101 101),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R u69 Z4252 69)⟩,⟨⟨(R Z1205 u20 20),Z5506,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2384 126),Z6878,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3352,(R u69 Z4644 69)⟩⟩,⟨⟨⟨Z453,Z4857,Z453,Z453⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z6020,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2663,(R Z7158 u101 101),Z2663,Z2663⟩,Z3633⟩,⟨⟨Z652,Z5203,Z652,Z652⟩,⟨Z1961,Z6448,Z1961,Z1961⟩,⟨(R Z2873 u87 87),(R Z7495 u101 101),(R Z2873 u87 87),(R Z2873 u87 87)⟩,Z3881⟩,⟨⟨(R u84 Z1003 84),Z5401,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2233,(R Z6758 u101 101),Z2233,Z2233⟩,(R u28 Z3091 28),(R u69 Z4340 69)⟩,⟨⟨(R u28 Z1302 28),Z5581,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2427,(R Z6898 u70 70),Z2427,Z2427⟩,Z3408,(R u69 Z4704 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4720 69),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5739,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6909 u70 70),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3425⟩,⟨⟨Z462,Z4863,Z462,Z462⟩,⟨Z1712,(R Z6048 u70 70),Z1712,Z1712⟩,⟨Z2668,(R Z7185 u77 77),Z2668,Z2668⟩,Z3649⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5214,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R Z6472 u85 85) u101 101),(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩,⟨Z2878,(R Z7516 u101 101),Z2878,Z2878⟩,(R u69 Z3976 69)⟩,⟨⟨(R u84 Z1015 84),Z5406,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2242,(R Z6766 u77 77),Z2242,Z2242⟩,(R Z3120 u92 92),(R u69 Z4360 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1388 u92 92),Z5795,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2489,(R (R Z6965 u70 70) u101 101),Z2489,Z2489⟩,Z3472⟩,⟨⟨Z529,Z4885,Z529,Z529⟩,⟨(R Z1789 u36 36),Z6200,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2704 100),(R (R Z7301 u77 77) u101 101),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3719⟩,⟨⟨(R u7 Z722 7),Z5299,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2054,Z6584,Z2054,Z2054⟩,⟨(R u57 Z2940 57),(R Z7612 u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R u69 Z4056 69)⟩,⟨⟨Z1077,Z5465,Z1077,Z1077⟩,⟨Z2274,Z6811,Z2274,Z2274⟩,(R Z3237 u61 61),(R u69 Z4536 69)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4805,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1464,Z5834,Z1464,Z1464⟩,⟨Z2560,(R (R Z7025 u70 70) u101 101),Z2560,Z2560⟩,Z3545⟩,⟨⟨(R u28 Z562 28),Z4902,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1856 100),(R Z6280 u77 77),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R (R Z2769 u85 85) u101 101) u118 118),(R (R Z7364 u77 77) u101 101),(R (R (R Z2769 u85 85) u101 101) u118 118),(R (R (R Z2769 u85 85) u101 101) u118 118)⟩,Z3760⟩,⟨⟨(R u1 Z823 1),Z5324,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2115 121),(R Z6660 u101 101),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2964 121),(R (R Z7674 u85 85) u101 101),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R u69 Z4200 69)⟩,⟨⟨(R u7 Z1139 7),Z5492,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2310,Z6855,Z2310,Z2310⟩,(R u126 (R u96 Z3306 96) 126),(R u69 Z4600 69)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4823,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1578 u32 32),Z5964,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2634,Z7078,Z2634,Z2634⟩,Z3595⟩,⟨⟨Z600,Z5015,Z600,Z600⟩,⟨(R Z1894 u5 5),Z6392,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2831,(R (R Z7428 u85 85) u101 101),Z2831,Z2831⟩,Z3841⟩,⟨⟨(R Z938 u20 20),Z5383,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2207,(R (R Z6725 u70 70) u101 101),Z2207,Z2207⟩,⟨(R u121 Z3045 121),(R Z7782 u101 101),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R u69 Z4284 69)⟩,⟨⟨(R u96 (R u84 Z1226 84) 96),Z5559,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u126 Z2393 126),(R Z6886 u70 70),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3372,(R u69 Z4664 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4736,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z1346 28),Z5748,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6919 u70 70) u77 77),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3441⟩,⟨⟨Z485,Z4869,Z485,Z485⟩,⟨(R u100 Z1749 100),(R Z6068 u70 70),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7229 u85 85),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3665⟩,⟨⟨Z691,Z5219,Z691,Z691⟩,⟨(R u7 Z1987 7),(R Z6488 u85 85),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,Z7536,Z2884,Z2884⟩,Z3993⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z5415,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2248,(R Z6772 u77 77),Z2248,Z2248⟩,(R u126 (R u121 Z3155 121) 126),(R u69 Z4396 69)⟩⟩,⟨⟨⟨Z141,Z4784,Z141,Z141⟩,⟨(R Z1392 u92 92),Z5811,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2503,(R (R Z6979 u70 70) u85 85),Z2503,Z2503⟩,Z3495⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z4889,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z6220,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z7309 u77 77),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3729⟩,⟨⟨Z771,Z5303,Z771,Z771⟩,⟨Z2070,Z6600,Z2070,Z2070⟩,⟨(R u121 Z2952 121),(R Z7621 u101 101),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R u69 Z4084 69)⟩,⟨⟨(R u54 Z1083 54),Z5473,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2278,Z6815,Z2278,Z2278⟩,Z3258,(R u69 Z4552 69)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4809,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5839,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2576,(R Z7037 u77 77),Z2576,Z2576⟩,Z3551⟩,⟨⟨(R u28 Z566 28),Z4941,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1860 100),Z6300,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7371 u77 77) u101 101),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3787⟩,⟨⟨Z873,Z5366,Z873,Z873⟩,⟨(R (R Z2157 u46 46) u58 58),Z6680,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7683 u85 85),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R u69 Z4224 69)⟩,⟨⟨(R u7 Z1146 7),Z5497,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2342 u101 101),Z6866,(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3320,(R u69 Z4620 69)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4850,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5984 u85 85),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2646,(R Z7101 u101 101),Z2646,Z2646⟩,Z3609⟩,⟨⟨Z609,Z5051,Z609,Z609⟩,⟨Z1925,Z6416,Z1925,Z1925⟩,⟨Z2848,(R Z7468 u101 101),Z2848,Z2848⟩,Z3860⟩,⟨⟨Z943,Z5391,Z943,Z943⟩,⟨Z2212,(R Z6742 u101 101),Z2212,Z2212⟩,⟨(R u121 Z3055 121),Z7791,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R u69 Z4300 69)⟩,⟨⟨(R u57 Z1248 57),Z5564,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2402,(R Z6890 u70 70),Z2402,Z2402⟩,Z3378,(R u69 Z4680 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4746,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,Z5764,Z1355,Z1355⟩,⟨Z2463,(R (R Z6928 u70 70) u77 77),Z2463,Z2463⟩,Z3447⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4873,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6092 u70 70),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u84 Z2696 84),(R Z7259 u101 101),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3691⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z5261,(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨(R u7 Z1995 7),Z6508,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,(R Z7570 u85 85),Z2897,Z2897⟩,(R u69 Z4020 69)⟩,⟨⟨Z1027,Z5426,Z1027,Z1027⟩,⟨Z2258,Z6780,Z2258,Z2258⟩,(R u126 Z3198 126),(R u69 Z4408 69)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4793,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u28 Z1404 28),Z5824,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u57 Z2509 57),(R Z7001 u70 70),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3503⟩,⟨⟨(R u28 Z552 28),Z4893,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1848 100),(R Z6240 u77 77),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z7328 u77 77),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,Z3739⟩,⟨⟨(R Z783 u32 32),Z5309,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u57 Z2086 57),Z6628,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),(R Z7639 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 Z4100 69)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z5482,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨(R u100 Z2282 100),(R Z6822 u85 85),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3292 126),(R u69 Z4568 69)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4815,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1553,Z5859,Z1553,Z1553⟩,⟨Z2610,(R (R Z7056 u77 77) u85 85),Z2610,Z2610⟩,Z3575⟩,⟨⟨Z577,Z4951,Z577,Z577⟩,⟨(R u100 Z1864 100),Z6324,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z7384 u77 77) u101 101),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z3821⟩,⟨⟨(R Z887 u20 20),Z5371,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2177,Z6704,Z2177,Z2177⟩,⟨(R u57 Z3021 57),(R Z7712 u101 101),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R u69 Z4240 69)⟩,⟨⟨Z1198,Z5503,Z1198,Z1198⟩,⟨(R u126 Z2377 126),(R Z6871 u101 101),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3326,Z4633⟩⟩,⟨⟨⟨Z410,Z4854,Z410,Z410⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z6008 u101 101),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2660,(R Z7122 u101 101),Z2660,Z2660⟩,Z3620⟩,⟨⟨(R Z620 u5 5),Z5200,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u54 Z1934 54),Z6436,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2856,(R Z7477 u101 101),Z2856,Z2856⟩,Z3868⟩,⟨⟨(R u84 Z999 84),Z5397,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2224,Z6753,Z2224,Z2224⟩,⟨(R u121 Z3059 121),(R Z7841 u101 101),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R u69 Z4316 69)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),Z5577,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2407,(R (R Z6895 u70 70) u101 101),Z2407,Z2407⟩,Z3386,Z4693⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1379,Z5775,Z1379,Z1379⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6943 u70 70),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3458⟩,⟨⟨Z514,Z4880,Z514,Z514⟩,⟨Z1779,Z6176,Z1779,Z1779⟩,⟨(R u100 Z2700 100),Z7288,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3710⟩,⟨⟨(R u7 Z714 7),Z5266,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2033,Z6528,Z2033,Z2033⟩,⟨(R Z2925 u118 118),(R Z7599 u101 101),(R Z2925 u118 118),(R Z2925 u118 118)⟩,(R u69 Z4036 69)⟩,⟨⟨(R Z1046 u5 5),Z5458,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2269,Z6803,Z2269,Z2269⟩,Z3231,(R u69 Z4516 69)⟩⟩,⟨⟨⟨Z267,Z4799,Z267,Z267⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5829,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u57 Z2522 57),(R (R Z7016 u70 70) u101 101),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3519⟩,⟨⟨(R u28 Z556 28),Z4897,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1852 100),(R Z6260 u77 77),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u54 Z2729 54),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3756⟩,⟨⟨(R u96 Z803 96),Z5317,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u57 Z2099 57),Z6644,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2960 121),(R (R Z7661 u85 85) u101 101),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R u69 Z4116 69)⟩,⟨⟨(R (R (R Z1128 u70 70) u94 94) u118 118),Z5486,(R (R (R Z1128 u70 70) u94 94) u118 118),(R (R (R Z1128 u70 70) u94 94) u118 118)⟩,⟨Z2287,(R Z6833 u101 101),Z2287,Z2287⟩,(R u126 Z3302 126),(R u69 Z4584 69)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4819,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1568,Z5869,Z1568,Z1568⟩,⟨Z2620,(R Z7067 u77 77),Z2620,Z2620⟩,Z3586⟩,⟨⟨(R Z595 u92 92),Z4962,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1879,Z6348,Z1879,Z1879⟩,⟨Z2825,(R Z7394 u77 77),Z2825,Z2825⟩,Z3835⟩,⟨⟨(R u84 Z905 84),Z5377,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2188,(R Z6714 u70 70),Z2188,Z2188⟩,⟨(R u57 Z3031 57),(R Z7721 u101 101),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R u69 Z4256 69)⟩,⟨⟨(R (R Z1207 u20 20) u32 32),Z5507,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u126 Z2386 126),Z6879,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3353,(R u69 Z4648 69)⟩⟩,⟨⟨⟨Z456,Z4858,Z456,Z456⟩,⟨(R u1 Z1663 1),Z6028,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,(R Z7160 u101 101),Z2664,Z2664⟩,Z3642⟩,⟨⟨Z653,Z5204,Z653,Z653⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z6452 u85 85),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R (R Z2874 u87 87) u103 103),(R (R Z7506 u85 85) u101 101),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,Z3882⟩,⟨⟨(R u84 Z1006 84),Z5402,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2236,Z6759,Z2236,Z2236⟩,(R (R Z3092 u58 58) u64 64),(R u69 Z4344 69)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),Z5583,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2428,(R Z6899 u70 70),Z2428,Z2428⟩,Z3413,(R u69 Z4708 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u69 Z4724 69),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1341,Z5740,Z1341,Z1341⟩,⟨(R Z2450 u79 79),(R (R Z6911 u70 70) u101 101),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3427⟩,⟨⟨Z478,Z4865,Z478,Z478⟩,⟨Z1717,(R Z6052 u70 70),Z1717,Z1717⟩,⟨Z2671,(R Z7196 u101 101),Z2671,Z2671⟩,Z3651⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5215,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u7 Z1981 7),(R Z6476 u85 85),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u54 Z2879 54),Z7518,(R u54 Z2879 54),(R u54 Z2879 54)⟩,(R u69 Z3984 69)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z5407,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2243,(R (R Z6767 u77 77) u85 85),Z2243,Z2243⟩,(R Z3121 u92 92),(R u69 Z4364 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4781,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1389 u92 92),Z5796,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2493,(R (R Z6973 u70 70) u85 85),Z2493,Z2493⟩,Z3473⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),Z4886,(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R Z1790 u36 36),Z6208,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u84 Z2705 84),(R Z7303 u77 77),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3722⟩,⟨⟨(R u7 Z723 7),Z5300,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z2055 u36 36),Z6588,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7618 u101 101),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R u69 Z4060 69)⟩,⟨⟨Z1079,Z5466,Z1079,Z1079⟩,⟨Z2275,(R Z6812 u101 101),Z2275,Z2275⟩,Z3245,(R u69 Z4540 69)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4806,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5835,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u54 Z2561 54),(R (R Z7026 u70 70) u101 101),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3546⟩,⟨⟨(R u28 Z563 28),Z4921,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u100 Z1857 100),(R Z6284 u77 77),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R Z2770 u85 85) u101 101) u118 118),(R Z7366 u77 77),(R (R (R Z2770 u85 85) u101 101) u118 118),(R (R (R Z2770 u85 85) u101 101) u118 118)⟩,Z3762⟩,⟨⟨(R u1 Z825 1),Z5325,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u121 Z2121 121),(R Z6664 u101 101),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7675 u85 85) u101 101),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 Z4212 69)⟩,⟨⟨(R u7 Z1141 7),Z5494,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2313,Z6856,Z2313,Z2313⟩,Z3317,(R u69 Z4604 69)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4824,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1580 96),(R Z5968 u77 77),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2635,Z7079,Z2635,Z2635⟩,Z3596⟩,⟨⟨Z602,Z5016,Z602,Z602⟩,⟨(R Z1895 u5 5),Z6400,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2836,(R Z7438 u101 101),Z2836,Z2836⟩,Z3854⟩,⟨⟨(R Z940 u20 20),Z5384,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2209,(R Z6728 u70 70),Z2209,Z2209⟩,⟨(R u121 Z3046 121),(R Z7783 u101 101),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R u69 Z4288 69)⟩,⟨⟨Z1235,Z5561,Z1235,Z1235⟩,⟨(R u126 Z2394 126),(R Z6887 u70 70),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3373,(R u69 Z4668 69)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u28 Z1347 28),Z5750,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2454,(R (R (R Z6920 u70 70) u77 77) u85 85),Z2454,Z2454⟩,Z3443⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4870,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u100 Z1750 100),(R Z6076 u70 70),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2693,(R (R Z7232 u85 85) u101 101),Z2693,Z2693⟩,Z3670⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5220,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R u7 Z1990 7),(R Z6492 u85 85),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2885,(R Z7552 u101 101),Z2885,Z2885⟩,(R u69 Z3996 69)⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z5416,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2249,(R (R Z6773 u77 77) u101 101),Z2249,Z2249⟩,(R u126 (R u121 Z3156 121) 126),(R u69 Z4400 69)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4788,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1393,Z5819,Z1393,Z1393⟩,⟨Z2504,(R (R Z6981 u70 70) u85 85),Z2504,Z2504⟩,Z3498⟩,⟨⟨Z546,Z4890,Z546,Z546⟩,⟨(R u100 Z1845 100),Z6224,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2709 100),(R (R Z7314 u77 77) u101 101),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3733⟩,⟨⟨Z773,Z5304,Z773,Z773⟩,⟨(R u100 Z2073 100),Z6612,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2953 121),(R Z7622 u101 101),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R u69 Z4088 69)⟩,⟨⟨(R u54 Z1086 54),Z5475,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u100 Z2279 100),Z6817,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3259,(R u69 Z4556 69)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4810,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5847,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2602,Z7038,Z2602,Z2602⟩,Z3563⟩,⟨⟨Z573,Z4944,Z573,Z573⟩,⟨(R u100 Z1861 100),(R Z6304 u85 85),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7377 u77 77) u101 101),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3789⟩,⟨⟨Z882,Z5367,Z882,Z882⟩,⟨(R (R Z2159 u46 46) u58 58),Z6688,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3018,(R Z7686 u85 85),Z3018,Z3018⟩,(R u69 Z4228 69)⟩,⟨⟨(R u7 Z1148 7),Z5498,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6868,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3322,(R u69 Z4624 69)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4851,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1640 96),Z5988,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2649,(R (R Z7112 u85 85) u101 101),Z2649,Z2649⟩,Z3610⟩,⟨⟨Z611,Z5053,Z611,Z611⟩,⟨(R u54 Z1927 54),Z6424,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2851,(R Z7474 u101 101),Z2851,Z2851⟩,Z3861⟩,⟨⟨(R u84 Z952 84),Z5394,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2217,(R Z6748 u77 77),Z2217,Z2217⟩,⟨(R u121 Z3056 121),Z7792,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R u69 Z4304 69)⟩,⟨⟨(R u121 Z1265 121),Z5565,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2403,(R Z6892 u70 70),Z2403,Z2403⟩,Z3382,(R u69 Z4684 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4748,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1358,Z5765,Z1358,Z1358⟩,⟨Z2472,(R (R Z6934 u70 70) u85 85),Z2472,Z2472⟩,Z3449⟩,⟨⟨(R Z492 u66 66),Z4876,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1765,(R Z6100 u70 70),Z1765,Z1765⟩,⟨Z2697,Z7262,Z2697,Z2697⟩,Z3696⟩,⟨⟨(R u7 Z707 7),Z5262,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1996 7),(R Z6512 u101 101),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2910,(R (R Z7572 u85 85) u101 101),Z2910,Z2910⟩,(R u69 Z4024 69)⟩,⟨⟨Z1032,Z5428,Z1032,Z1032⟩,⟨(R Z2263 u36 36),(R Z6787 u101 101),(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u126 Z3202 126),(R u69 Z4412 69)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4794,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u28 Z1410 28),Z5825,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u57 Z2512 57),(R (R Z7003 u70 70) u101 101),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3505⟩,⟨⟨Z553,Z4894,Z553,Z553⟩,⟨(R u100 Z1849 100),(R Z6244 u77 77),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2719,(R Z7329 u77 77),Z2719,Z2719⟩,Z3741⟩,⟨⟨(R u96 Z796 96),Z5310,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u57 Z2089 57),(R Z6632 u101 101),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z7642 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 Z4104 69)⟩,⟨⟨(R (R (R Z1124 u85 85) u94 94) u118 118),Z5483,(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u100 Z2283 100),(R (R Z6823 u85 85) u101 101),(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u126 Z3293 126),(R u69 Z4572 69)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4816,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1564,Z5860,Z1564,Z1564⟩,⟨(R Z2612 u118 118),(R Z7059 u77 77),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3581⟩,⟨⟨Z579,Z4955,Z579,Z579⟩,⟨(R u100 Z1867 100),(R Z6328 u101 101),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7385 u77 77) u101 101),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3823⟩,⟨⟨(R Z888 u20 20),Z5374,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2183,Z6708,Z2183,Z2183⟩,⟨(R u57 Z3022 57),(R Z7718 u101 101),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R u69 Z4244 69)⟩,⟨⟨(R (R Z1203 u20 20) u32 32),Z5504,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u126 Z2380 126),(R Z6872 u101 101),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3328,(R u69 Z4636 69)⟩⟩,⟨⟨⟨Z440,Z4855,Z440,Z440⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6012,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2661,(R Z7139 u101 101),Z2661,Z2661⟩,Z3627⟩,⟨⟨(R Z621 u5 5),Z5201,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u54 Z1936 54),Z6440,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2862,(R Z7478 u101 101),Z2862,Z2862⟩,Z3875⟩,⟨⟨(R u84 Z1000 84),Z5398,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2225,Z6756,Z2225,Z2225⟩,(R u121 Z3060 121),(R u69 Z4328 69)⟩,⟨⟨Z1288,Z5578,Z1288,Z1288⟩,⟨Z2413,(R Z6896 u70 70),Z2413,Z2413⟩,Z3388,(R u69 Z4696 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4770,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1384,Z5780,Z1384,Z1384⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6953 u70 70) u101 101),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3469⟩,⟨⟨Z515,Z4882,Z515,Z515⟩,⟨Z1782,Z6184,Z1782,Z1782⟩,⟨(R u84 Z2701 84),Z7292,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3713⟩,⟨⟨(R u7 Z716 7),Z5280,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2044,Z6532,Z2044,Z2044⟩,⟨(R Z2926 u118 118),Z7602,(R Z2926 u118 118),(R Z2926 u118 118)⟩,(R u69 Z4040 69)⟩,⟨⟨(R Z1047 u5 5),Z5460,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u100 Z2270 100),(R Z6806 u85 85),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R (R Z3232 u61 61) u64 64),(R u69 Z4524 69)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4802,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5831,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R u121 Z2535 121),(R (R Z7022 u70 70) u101 101),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3521⟩,⟨⟨Z557,Z4899,Z557,Z557⟩,⟨(R u100 Z1853 100),(R Z6268 u77 77),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2735,(R (R Z7339 u77 77) u85 85),Z2735,Z2735⟩,Z3757⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5320,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u57 Z2100 57),Z6648,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2961 121),(R (R Z7667 u85 85) u101 101),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 Z4120 69)⟩,⟨⟨(R u7 Z1132 7),Z5487,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2288 100),Z6849,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u126 (R u96 Z3303 96) 126),(R u69 Z4588 69)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4820,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1569,Z5870,Z1569,Z1569⟩,⟨Z2622,(R Z7070 u85 85),Z2622,Z2622⟩,Z3589⟩,⟨⟨(R Z596 u92 92),Z4963,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1885,Z6352,Z1885,Z1885⟩,⟨Z2826,(R Z7396 u77 77),Z2826,Z2826⟩,Z3837⟩,⟨⟨Z908,Z5379,Z908,Z908⟩,⟨Z2189,(R (R Z6715 u70 70) u77 77),Z2189,Z2189⟩,⟨(R u57 Z3032 57),Z7728,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R u69 Z4260 69)⟩,⟨⟨(R u96 (R u84 Z1219 84) 96),Z5535,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u126 Z2388 126),Z6882,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3355,(R u69 Z4652 69)⟩⟩,⟨⟨⟨Z458,Z4860,Z458,Z458⟩,⟨(R u1 Z1669 1),(R Z6036 u70 70),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2665,Z7168,Z2665,Z2665⟩,Z3644⟩,⟨⟨Z654,Z5205,Z654,Z654⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z6460 u85 85),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z7508 u85 85),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,Z3883⟩,⟨⟨(R u84 Z1008 84),Z5403,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2238,Z6761,Z2238,Z2238⟩,Z3105,(R u69 Z4348 69)⟩,⟨⟨Z1322,Z5585,Z1322,Z1322⟩,⟨Z2430,(R Z6900 u70 70),Z2430,Z2430⟩,Z3415,Z4709⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25016 ok25016)
