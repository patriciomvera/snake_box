import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s39591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 7969687076654419230742) (lf 57349)) (node (lf 1351717) (lf 1144037459110920203) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 1026930672914726964) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911075) (lf 7231817306008113594376) (lf 16040911075) (lf 16040911075))) (node (node (lf 79174032212100) (lf 9060122652) (lf 6789140494130157486106) (lf 79174032212100)) (node (lf 3288719399) (lf 109955995090972) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 8486484158687564480566) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452463) (lf 7674737322161552801800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805715081) (lf 123151745122315) (lf 7969786163542802956324) (lf 10805715081)) (node (lf 135802505322647) (lf 128649974415400) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967054535) (lf 9150566955237920948296) (lf 14967054535) (lf 14967054535)) (node (lf 3187075) (lf 6272640659568023879692) (lf 3187075) (lf 3187075))) (node (node (lf 32437673631771) (lf 126453166161978) (lf 7674728336952530599984) (lf 32437673631771)) (node (lf 14161600707) (lf 139646432870444) (lf 14161600707) (lf 14161600707)) (node (lf 12913288357382577569822) (lf 9371972933313251541088) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260715) (lf 8781370836397368541204) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335429) (lf 3375461) (lf 7969732112650693017622) (lf 1335429)) (node (lf 56628540153895) (lf 1117021359777448042) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 1117009263874179124) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 6272631650169745866760) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42333143965709) (lf 125353654517788) (lf 7969903251635556663322) (lf 42333143965709)) (node (lf 12819226791) (lf 1008918473160097820) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 918844280247222330) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 6789068428839538032652) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 116553870114827) (lf 6789194543922755797030) (lf 12013723795)) (node (lf 66524279119913) (lf 128649974464552) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108004269683425430) (lf 9372062992111659581512) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3195149) (lf 8191183108030599725068) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635348) (lf 1008916277022687304) (lf 8781541992974418231352) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 1008916274136809516) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 5682227753418909384712) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 7231871355800711905300) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 7969822184643240591382) (lf 4630585349)) (node (lf 31339370061863) (lf 139646432772124) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058124478159274122) (lf 1053968763756265524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630361895557480490) (lf 7969741112153366380552) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385055) (lf 3892641803) (lf 7453277327278972731424) (lf 385055)) (node (lf 3959857203) (lf 1144034160575987740) (lf 3959857203) (lf 3959857203)) (node (lf 15101206673) (lf 1117012562409111610) (lf 15101206673) (lf 15101206673)) (node (lf 2089207) (lf 7674521151578461880332) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 900819990092513334) (lf 7969876236634862157862) (lf 1237015)) (node (lf 11732696719070564040734) (lf 981901273039798312) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 16711885013) (lf 9372062994310682837068) (lf 16711885013) (lf 16711885013)) (node (lf 3408153) (lf 6789077440436839301140) (lf 3408153) (lf 3408153))) (node (node (lf 10805829783) (lf 1144026464867303500) (lf 7674737355146901635140) (lf 10805829783)) (node (lf 43435608825923) (lf 1144034160575987756) (lf 43435608825923) (lf 43435608825923)) (node (lf 1859683) (lf 6272559592575707807752) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 7453277320681902964756) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 7969930271034297679894) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 123151745187868) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 936861435992506508) (lf 8265042165009354391606) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503516619794991923246) (lf 7674674271766769500168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7600842271574581133446) (lf 126453166161960) (lf 6789149506826970382372) (lf 7600842271574581133446)) (node (lf 65424633159703) (lf 109955994976296) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 8412634141893413404744) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523604031) (lf 6272613637970259607564) (lf 8523604031) (lf 8523604031))) (node (node (lf 5973155863) (lf 1116992772475125814) (lf 7453367404769078444074) (lf 5973155863)) (node (lf 1515697) (lf 1144037459110920232) (lf 1515697) (lf 1515697)) (node (lf 122610245066907) (lf 8412724223781565628506) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359011) (lf 7305604288900155785236) (lf 3359011) (lf 3359011))) (node (node (lf 123156108132496) (lf 1035947767908483083) (lf 123156108132496) (lf 123156108132496)) (node (lf 40136939708425) (lf 981884780365135924) (lf 40136939708425) (lf 40136939708425)) (node (lf 195719848542276) (lf 6493929528659879837704) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244363) (lf 7969876226739257507860) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548869) (lf 3490133) (lf 6789122477532624715798) (lf 548869)) (node (lf 55528894341157) (lf 1117018060974129252) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013061) (lf 1144024264971190324) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 6125039683181291503624) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960827576454) (lf 100064886702108) (lf 6789167515727921758234) (lf 109960827576454)) (node (lf 4228243499) (lf 136347495383068) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 8486511180285328752694) (lf 14966972619) (lf 14966972619)) (node (lf 16040730801) (lf 8191264170624869285896) (lf 16040730801) (lf 16040730801))) (node (node (lf 14027071633) (lf 128651921014828) (lf 7453313358275015016484) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 900819985864507432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564253847) (lf 8634085142770878251080) (lf 14564253847) (lf 14564253847)) (node (lf 3318163) (lf 7010528436916257636364) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 136347495383051) (lf 7969903263730184568880) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 1008906378532012076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195679) (lf 9150639026026098540640) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 6789140490831622602772) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3506533) (lf 6494019608349008805910) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 1144050654123114616) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 1035947767908483124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892553) (lf 7305649318299359805448) (lf 1892553) (lf 1892553))) (node (node (lf 80999653353768227677749252) (lf 136347495137291) (lf 6493992592248802672672) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 981901273039798300) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1026930672914726970) (lf 123709085573325) (lf 123709085573325)) (node (lf 135255098540210) (lf 7453151215494289850380) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7748434236364146507923) (lf 123154631229492) (lf 7010591501604692099110) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 954873077803057192) (lf 16644513974) (lf 16644513974)) (node (lf 53332287332425) (lf 9150566957436944203852) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 7453376395475658784780) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 1053952273028038728) (lf 8191291218610912624696) (lf 1302559)) (node (lf 125908377215173) (lf 1144024264971190316) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332689952801) (lf 6493884492663606050824) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 7969741118750436147220) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 8191210135125922136086) (lf 2483200005)) (node (lf 26940786647049) (lf 116553870049308) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 1144042956669141044) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 7453250292487068925960) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302673) (lf 109960491499560) (lf 7453313356075991760928) (lf 1302673)) (node (lf 100067571941522) (lf 1117015860944044060) (lf 100067571941522) (lf 100067571941522)) (node (lf 6107586627) (lf 1053965465221333050) (lf 6107586627) (lf 6107586627)) (node (lf 2023607) (lf 6272586616372495335436) (lf 2023607) (lf 2023607))) (node (node (lf 12282159251) (lf 954863182198259723) (lf 7674755353052736733222) (lf 12282159251)) (node (lf 17114325175) (lf 1053958868151468072) (lf 17114325175) (lf 17114325175)) (node (lf 123709622493385) (lf 8412724220483030745172) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277083) (lf 7453160227091591118868) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 1035944471588290644) (lf 7969903275824812474438) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 1117015860944044076) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7181492323) (lf 7231790284410349322248) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 7231952420594004721684) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3383707) (lf 6125039693076896153626) (lf 319495)) (node (lf 128654538793098) (lf 136347495333916) (lf 128654538793098) (lf 128654538793098)) (node (lf 1695823) (lf 9150485880549023481910) (lf 1695823) (lf 1695823)) (node (lf 16040943847) (lf 7231979435594699227144) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 136348770959400) (lf 7674593222366639472676) (lf 3288473613)) (node (lf 101717107957927) (lf 125351036813352) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522401300) (lf 9371864833728054919240) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140204310388927) (lf 7231844329804901122060) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3825377289) (lf 112159514787898) (lf 7969903260431649685546) (lf 3825377289)) (node (lf 104465954111648) (lf 1117019159478976552) (lf 104465954111648) (lf 104465954111648)) (node (lf 122060489244826) (lf 9371954915616207143002) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162407) (lf 6051252713483388846100) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 1117012563684425818) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 1053942375476805684) (lf 48933703852101) (lf 48933703852101)) (node (lf 195719848296484) (lf 7305586267904576503816) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375437) (lf 7674737328758622568468) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 7674566193072293806102) (lf 548875)) (node (lf 11074289796) (lf 1144039658134208523) (lf 11074289796) (lf 11074289796)) (node (lf 119310502109321) (lf 1053954470104891444) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 7231844327605877866504) (lf 15503777959) (lf 15503777959))) (node (node (lf 221195) (lf 112159514787868) (lf 7231952423892539605018) (lf 221195)) (node (lf 7449600047) (lf 981894675969933340) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 8486529194683838267446) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 8781623031379431981064) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 100064618266676) (lf 7453340379872779288612) (lf 1543675923)) (node (lf 1515577) (lf 1035927976698888232) (lf 1515577) (lf 1515577)) (node (lf 14161600663) (lf 8634103157169387765832) (lf 14161600663) (lf 14161600663)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 918844284475113544) (lf 7453367412465659838520) (lf 981871590588432522)) (node (lf 55530505183301) (lf 109955995090988) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202833862863) (lf 9150639028225121796196) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211569) (lf 7453223277486374420500) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3424615) (lf 7305703369191469744150) (lf 1335443)) (node (lf 819750800901554310) (lf 109955994943516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 1026943867054456884) (lf 120410282221763) (lf 120410282221763)) (node (lf 16711983305) (lf 8191093033839028895752) (lf 16711983305) (lf 16711983305))) (node (node (lf 79174300680324) (lf 2953117707) (lf 8781388857392947822624) (lf 79174300680324)) (node (lf 11215841098488869093392) (lf 1053958868151468060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556937) (lf 1144024264971190330) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704687637) (lf 128651921014836) (lf 7674674288259443916838) (lf 5704687637)) (node (lf 1414164371814629402) (lf 1035937872303685672) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973385289) (lf 9150593979034708475980) (lf 5973385289) (lf 5973385289)) (node (lf 3260687) (lf 8191264172823892541452) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 1144024265844047944) (lf 7674728344649111994430) (lf 6375612447)) (node (lf 125908377182341) (lf 1008922871206674476) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179297) (lf 7305541231908302716936) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440955) (lf 6789167512429386874900) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 3424627) (lf 7969876227838769135638) (lf 11074084997)) (node (lf 10920724715757726105608) (lf 128649974349852) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1495237412451287052) (lf 954863182198292534) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857655943338) (lf 7305703361494888349704) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433739) (lf 119855827861544) (lf 7453376406470775062560) (lf 1433739)) (node (lf 1387137825643986964) (lf 1117019159478976540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916739) (lf 1144039658134208570) (lf 14295916739) (lf 14295916739)) (node (lf 16712130777) (lf 7231817308207136849932) (lf 16712130777) (lf 16712130777))) (node (node (lf 1543675913) (lf 1008906381418037302) (lf 6789194546121779052586) (lf 1543675913)) (node (lf 140200551833759) (lf 1026940568519524392) (lf 140200551833759) (lf 140200551833759)) (node (lf 1794139) (lf 9371954912317672259668) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 8781325800401094754324) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 1117009263874179083) (lf 8191327255104513048646) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 1117019159478976556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 7969660047360073564168) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 7969822183543728963604) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 9328607239) (lf 7231844337501482516506) (lf 1368199)) (node (lf 24741897609229) (lf 918834384642424860) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 9371864823832450269238) (lf 7449747535) (lf 7449747535)) (node (lf 17114718439) (lf 7969849198544423469064) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957257) (lf 3892674571) (lf 7231889378995314442276) (lf 5435957257)) (node (lf 135802505339063) (lf 100059182432296) (lf 135802505339063) (lf 135802505339063)) (node (lf 118761551708356) (lf 8486457146985404858440) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204243271870) (lf 7969714092754625363980) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5972959241) (lf 119856096297018) (lf 7305739412282139934768) (lf 5972959241)) (node (lf 5033746499) (lf 100059182432300) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 9150621008329054142554) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 6789122476433113088020) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 1035951068658057312) (lf 12013838499) (lf 12013838499)) (node (lf 12101460469257547055112) (lf 123151745237044) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15369543845) (lf 8191029983444245594120) (lf 15369543845) (lf 15369543845)) (node (lf 3490125) (lf 8191264177221939052564) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 6493992586751244533782) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 1117019160754192486) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399305) (lf 1008922871206674484) (lf 14027399305) (lf 14027399305)) (node (lf 135805726941383) (lf 7969714090555602108424) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1269899) (lf 119856096296988) (lf 7969822186842263846938) (lf 1269899)) (node (lf 16040468655) (lf 1053952271081603100) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 9371981917422762115126) (lf 53331750395977) (lf 53331750395977)) (node (lf 679987) (lf 6051198665889813790732) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 9328607284) (lf 6494019617145101828134) (lf 10403094675)) (node (lf 3825655849) (lf 109955995090984) (lf 3825655849) (lf 3825655849)) (node (lf 16577519767) (lf 9150620998433449492552) (lf 16577519767) (lf 16577519767)) (node (lf 3227913) (lf 7305739392490930634764) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 981894679258415176) (lf 8781532985775163473976) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 139646432919596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202699612367) (lf 9372063008604333998182) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326257) (lf 8781388850795878055956) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3441003) (lf 7010591492808599076886) (lf 1089541)) (node (lf 8486322024707295297670) (lf 125351036780572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1144037459110920244) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 7231871349203642138632) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112159649513604) (lf 9328558120) (lf 7969741125347505913888) (lf 112159649513604)) (node (lf 1450159) (lf 1026940568519524380) (lf 1450159) (lf 1450159)) (node (lf 123709085556881) (lf 1008922871206674490) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114800375) (lf 6272568601973985820684) (lf 17114800375) (lf 17114800375))) (node (node (lf 14228299922) (lf 136348770959412) (lf 7453340380972290916390) (lf 14228299922)) (node (lf 34638576148527) (lf 954875276826345512) (lf 34638576148527) (lf 34638576148527)) (node (lf 8120967257) (lf 9150621000632472748108) (lf 8120967257) (lf 8120967257)) (node (lf 3227927) (lf 6051207677487115059220) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 1053954472319729740) (lf 7969885257028256448574) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 1144030862041055276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709958062240) (lf 5682263782215928414216) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162431) (lf 7969759133148945661972) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 7674755344256643710998) (lf 13221601413)) (node (lf 58827831894059) (lf 109955995041820) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 1144014369366425654) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 7010591485112017682440) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695879) (lf 123154631229480) (lf 8191264183819008819232) (lf 1695879)) (node (lf 34638441930775) (lf 1144050653250650140) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728659) (lf 1144050653250650170) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 7969687071156861091852) (lf 2089087) (lf 2089087))) (node (node (lf 3825475607) (lf 1035927978913873974) (lf 7674674290458467172394) (lf 3825475607)) (node (lf 1564833) (lf 1026943867054456872) (lf 1564833) (lf 1564833)) (node (lf 1558297154224275482) (lf 9371981933915436531796) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178785) (lf 6272586620770541846548) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777233) (lf 1144030862913814612) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486430125394151096454) (lf 1144050653250650156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442819) (lf 5903633718300100444168) (lf 15772442819) (lf 15772442819)) (node (lf 3408201) (lf 7969849205141493235732) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2751602697) (lf 9328459804) (lf 7969714100451206758426) (lf 2751602697)) (node (lf 1351104630041640972) (lf 1035927976698888220) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 8634031089679745056822) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 7969876220142187741192) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9731940489) (lf 112159514787884) (lf 7010555471708161441828) (lf 9731940489)) (node (lf 105015642841239) (lf 119852807651368) (lf 105015642841239) (lf 105015642841239)) (node (lf 118761551593620) (lf 8265123239698251857992) (lf 118761551593620) (lf 118761551593620)) (node (lf 1040505) (lf 7010501415318493364236) (lf 1040505) (lf 1040505))) (node (node (lf 10330573028833030750228) (lf 123154631229498) (lf 8781478938181588418608) (lf 10330573028833030750228)) (node (lf 13624713411) (lf 119852807651372) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451359) (lf 9372063002007264231514) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522857) (lf 7453205263087864905748) (lf 3522857) (lf 3522857))) (node (node (lf 15235080355) (lf 1117015861950873696) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 918844280247222324) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 6125012661583527231496) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 8191327227616722354196) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 6051252714582900473878) (lf 90117)) (node (lf 29140078370853) (lf 1144037459983581280) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270279) (lf 1035937872303685684) (lf 14564270279) (lf 14564270279)) (node (lf 15504007367) (lf 7453178234893030866952) (lf 15504007367) (lf 15504007367))) (node (node (lf 900799099506311300) (lf 3489890315) (lf 7453223280784909303834) (lf 900799099506311300)) (node (lf 4228259887) (lf 119852807700508) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 9150566945342316298294) (lf 14966989007) (lf 14966989007)) (node (lf 9372022478413690945710) (lf 7969885227341442498568) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11879456905) (lf 123154631229484) (lf 7010591500505180471332) (lf 11879456905)) (node (lf 135801968320663) (lf 136347495333928) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577716441) (lf 9371927884122838220872) (lf 16577716441) (lf 16577716441)) (node (lf 3195139) (lf 6789149493632830849036) (lf 3195139) (lf 3195139))) (node (node (lf 32437539397651) (lf 128649974464523) (lf 7453376415266868084784) (lf 32437539397651)) (node (lf 15235342531) (lf 100059450884140) (lf 15235342531) (lf 15235342531)) (node (lf 15101321435) (lf 8634112177562782056544) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 6125057704176870785044) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597573) (lf 3391845) (lf 6789149499130388987926) (lf 1597573)) (node (lf 56628540137507) (lf 1144042956669141003) (lf 56628540137507) (lf 56628540137507)) (node (lf 99739700883462732043010058) (lf 1144030862041055284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892581) (lf 6493992579054663139336) (lf 1892581) (lf 1892581))) (node (node (lf 24740957888517) (lf 126450682527755) (lf 8191264180520473935898) (lf 24740957888517)) (node (lf 16040452263) (lf 1035940071326973980) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 954873077803057210) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 116557561364532) (lf 7305703377987562766374) (lf 14161207443)) (node (lf 8120639541) (lf 136347495383080) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568620961942) (lf 8265096220299510841420) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3244301) (lf 8781478918390379118604) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635340) (lf 1026930675532202056) (lf 7674755362948341383224) (lf 1279039888305635340)) (node (lf 125908377182403) (lf 1026930672914726956) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 5903588682303826657288) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506485) (lf 7305658332095684329492) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3260783) (lf 8191183113528157863958) (lf 1409392645)) (node (lf 26940786663433) (lf 3490021404) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 1117019159478976564) (lf 1679437) (lf 1679437)) (node (lf 13355938164155175485482) (lf 6494019600652427411464) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81605370723245044590002182) (lf 9328607272) (lf 7674638256163890004000) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 1026943867054456860) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 1144034160575987770) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783927) (lf 7969669056758351577100) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691175955) (lf 900819990360948790) (lf 7453376409769309945894) (lf 3691175955)) (node (lf 96114251522628260181950494) (lf 1008922871206674472) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101272265) (lf 8486484175180238897236) (lf 15101272265) (lf 15101272265)) (node (lf 3490073) (lf 7010438369321756573716) (lf 3490073) (lf 3490073))) (node (node (lf 12819112095) (lf 981901276328181844) (lf 7969885260326791331908) (lf 12819112095)) (node (lf 56629748359235) (lf 1026943867054456876) (lf 56629748359235) (lf 56629748359235)) (node (lf 6913040483) (lf 6493920521460625080328) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 7674638249566820237332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3187075) (lf 8191327228716233981974) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 125351036878876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260748) (lf 8412616117599299239990) (lf 114362968260748) (lf 114362968260748)) (node (lf 13503584176538449985582) (lf 7969822176946659196936) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187857) (lf 128652189450280) (lf 7231871364596804927524) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 116553870049320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522516036) (lf 8486421118188385828936) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438225983) (lf 6493974566855176880140) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214764553) (lf 1144014370239397942) (lf 7674728333653995716650) (lf 2214764553)) (node (lf 1515681) (lf 1053967664244621352) (lf 1515681) (lf 1515681)) (node (lf 122610245001371) (lf 8486511200076538052698) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178789) (lf 7453178241490100633620) (lf 3178789) (lf 3178789))) (node (node (lf 1335331) (lf 1053962168901124186) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 1008906378532012084) (lf 48933703852103) (lf 48933703852103)) (node (lf 195719848542244) (lf 6789077433839769534472) (lf 195719848542244) (lf 195719848542244)) (node (lf 3260747) (lf 8191237155624174780436) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286727) (lf 3539285) (lf 7231844335302459260950) (lf 286727)) (node (lf 88253503491431971867082756) (lf 1117018059967332363) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 954875276826345524) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 6493974564656153624584) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960827576452) (lf 3892543499) (lf 7453250302382673575962) (lf 109960827576452)) (node (lf 7449468971) (lf 139646432919580) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8634085132875273601078) (lf 16040714443) (lf 16040714443)) (node (lf 1712305) (lf 7969930263337716285448) (lf 1712305) (lf 1712305))) (node (node (lf 14027202705) (lf 136347495268363) (lf 7674674287159932289060) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 954863182198259752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577667223) (lf 9150593976835685220424) (lf 16577667223) (lf 16577667223)) (node (lf 3326211) (lf 7453250294686092181516) (lf 3326211) (lf 3326211))) (node (node (lf 85232590831888008332066826) (lf 136348770959418) (lf 8191264192615101841456) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 1026920777309929516) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 9371999954911015813216) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 7010501419716539875348) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3539301) (lf 7453250300183650320406) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 2953117724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 1053962166686400564) (lf 113813212455107) (lf 113813212455107)) (node (lf 16711999689) (lf 7453223270889304653832) (lf 16711999689) (lf 16711999689))) (node (node (lf 81000833945388945089052676) (lf 136348770959388) (lf 6789140497428692369440) (lf 81000833945388945089052676)) (node (lf 26941189365801) (lf 1008922871206674460) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448525) (lf 1035937872303685690) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 7674512144379207122956) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 125351036878859) (lf 7231952430489609371686) (lf 1220629)) (node (lf 34638576050203) (lf 981894675969933352) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 8412724216084984234060) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 7674737324360576057356) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1117002667811340360) (lf 8781650079365475319864) (lf 2214846491)) (node (lf 125908377247941) (lf 954875276826345516) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332287299617) (lf 6789032397843495747592) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522871) (lf 8191102047635353419796) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 7305793441184017317910) (lf 4630683653)) (node (lf 31338833158153) (lf 123151745122332) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 1144050653250650164) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 7674611221371986198536) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433745) (lf 112159514787880) (lf 7969822190140798730272) (lf 1433745)) (node (lf 31339638464533) (lf 1144037459110920220) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 1117015860944044090) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 6493947545257412608012) (lf 2039929) (lf 2039929))) (node (node (lf 12282224791) (lf 954863185889493046) (lf 7969903258232626429990) (lf 12282224791)) (node (lf 17114325167) (lf 1117009263874179112) (lf 17114325167) (lf 17114325167)) (node (lf 136904298930389) (lf 8486511196778003169364) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293467) (lf 7674521155976508391444) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 1035944469373550603) (lf 8191264204709729747014) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 1144037459110920236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181459491) (lf 7305577260705321746440) (lf 7181459491) (lf 7181459491)) (node (lf 3342661) (lf 7305739396888977145876) (lf 3342661) (lf 3342661)))) (node (node (node (lf 581639) (lf 3408255) (lf 6272613645666841002010) (lf 581639)) (node (lf 128654337392778) (lf 139646432870428) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436465227) (lf 9371846809433940754486) (lf 5436465227) (lf 5436465227)) (node (lf 17114718443) (lf 7305766411889671651336) (lf 17114718443) (lf 17114718443))) (node (node (lf 5435957261) (lf 139646432772107) (lf 7969741127546529169444) (lf 5435957261)) (node (lf 101717107957911) (lf 128649974349864) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 8043735289215570313288) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310257855) (lf 7305631306099873546252) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5972860937) (lf 116553870163979) (lf 8191264189316566958122) (lf 5972860937)) (node (lf 1597507) (lf 1144040757645852712) (lf 1597507) (lf 1597507)) (node (lf 122060489179290) (lf 9150612001129799385178) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211559) (lf 6125039689778361270292) (lf 3211559) (lf 3211559))) (node (node (lf 87650737709102135901454371) (lf 1144034161448697946) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 44535120437257) (lf 1116992771199516724) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369789637) (lf 7453160220494521352200) (lf 15369789637) (lf 15369789637)) (node (lf 3391821) (lf 7969885233938512265236) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 7969714098252183502870) (lf 286739)) (node (lf 15302172834) (lf 1053968763756265483) (lf 15302172834) (lf 15302172834)) (node (lf 13490495625) (lf 1117004865827602484) (lf 13490495625) (lf 13490495625)) (node (lf 131407143526599) (lf 7305631303900850290696) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 352267) (lf 116557292929052) (lf 7305739400187512029210) (lf 352267)) (node (lf 11879702699) (lf 1008916274136809500) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 9150611981338590085174) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 5534689831825006821388) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 100059182432267) (lf 7674728330355460833316) (lf 1812111379)) (node (lf 31339772813353) (lf 1053942375476805672) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577716423) (lf 9150611991234194735176) (lf 16577716423) (lf 16577716423)) (node (lf 3383707) (lf 7453277316283856453644) (lf 3383707) (lf 3383707))) (node (node (lf 119857371897994) (lf 954873077803057159) (lf 7674728341350577111096) (lf 119857371897994)) (node (lf 55531042054213) (lf 116553870164012) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862815) (lf 9372063007504822370404) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244337) (lf 7674584206371291693076) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3457383) (lf 7453277321781414592534) (lf 1597587)) (node (lf 1035923583015338118) (lf 116553870016540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206375243971) (lf 1035951066443415604) (lf 129206375243971) (lf 129206375243971)) (node (lf 2040009) (lf 6272640657369000624136) (lf 2040009) (lf 2040009))) (node (node (lf 918813498284261508) (lf 9328492584) (lf 6494001599448057430048) (lf 918813498284261508)) (node (lf 1369121227842879504) (lf 1117009263874179100) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432137) (lf 1008918473160097850) (lf 14027432137) (lf 14027432137)) (node (lf 8523800679) (lf 5682272791614206427148) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801187861) (lf 128652189450292) (lf 7969822193439333613606) (lf 46732801187861)) (node (lf 1414164371814563866) (lf 1053952271081603112) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120901717) (lf 9371954907919625748556) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 8781559983183671934988) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 954875280517398604) (lf 7969876249829001691198) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 1035944469373550636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025113761) (lf 7453115184498247565320) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473723) (lf 7231889370199221420052) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 7453376400973216923670) (lf 13221568645)) (node (lf 10920724719606218129416) (lf 136347495268380) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1495239061920055308) (lf 1008906378532044854) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 129207784521898) (lf 7453277314084833198088) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695883) (lf 119856096297000) (lf 7969885240535582031904) (lf 1695883)) (node (lf 1387139475112755220) (lf 1144040757645852700) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14295916691) (lf 1117019159478976570) (lf 14295916691) (lf 14295916691)) (node (lf 16712130745) (lf 7305604284502109274124) (lf 16712130745) (lf 16712130745))) (node (node (lf 3825393685) (lf 1026920779659116598) (lf 7453277332776530870314) (lf 3825393685)) (node (lf 1144019320927797406) (lf 1053962166686400552) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 52232909905947) (lf 9150611997831264501844) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440925) (lf 5903651739295679725588) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104918) (lf 1117009265149542484) (lf 7969930299621600002122) (lf 8191210140627843104918)) (node (lf 13893181639) (lf 1144040757645852716) (lf 13893181639) (lf 13893181639)) (node (lf 15369789603) (lf 8191020976244990836744) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 8191183112428646236180) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 112159246352395) (lf 7305631313796454940698) (lf 1630343)) (node (lf 26941055082509) (lf 954863182198259740) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 8043735279319965663286) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 7305793433487435923464) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 9328607276) (lf 7453250307880231714852) (lf 3288604689)) (node (lf 101717107859607) (lf 109955995041832) (lf 101717107859607) (lf 101717107859607)) (node (lf 118761551708308) (lf 8634031099575349706824) (lf 118761551708308) (lf 118761551708308)) (node (lf 140204243140798) (lf 6125057699778824273932) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5973155873) (lf 123151745236999) (lf 7453313364872084783152) (lf 5973155873)) (node (lf 5570617411) (lf 3892740140) (lf 5570617411) (lf 5570617411)) (node (lf 69825498701915) (lf 9371981937213971415130) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 7010483405318030360596) (lf 3326247) (lf 3326247))) (node (node (lf 15235063971) (lf 1035951066443415563) (lf 15235063971) (lf 15235063971)) (node (lf 12101460473106039078920) (lf 128649974464564) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 125909249589412) (lf 8781325793804024987656) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539277) (lf 8781559987581718446100) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 6789140491931134230550) (lf 1106053)) (node (lf 15302172804) (lf 1144040758250029158) (lf 15302172804) (lf 15302172804)) (node (lf 14564270217) (lf 1026937269984591924) (lf 14564270217) (lf 14564270217)) (node (lf 135805726941351) (lf 8191075019440519381000) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1400971) (lf 123154362794012) (lf 7453340374375221149722) (lf 1400971)) (node (lf 11745452199) (lf 1117002666804314140) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 9150639002936354357302) (lf 53331750363153) (lf 53331750363153)) (node (lf 1666396739890462770) (lf 6124985642184786214924) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 109960223064116) (lf 6789167522324991524902) (lf 12013707411)) (node (lf 66524279136297) (lf 119852807700520) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568621060294) (lf 9371981927318366765128) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3293449) (lf 7453313345080875483148) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 1008916274136809479) (lf 7453376419664914595896) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 918844280247222316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587343) (lf 9372063010803357253738) (lf 17114587343) (lf 17114587343)) (node (lf 3375413) (lf 6272640663966070390804) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3457387) (lf 7305739397988488773654) (lf 872488965)) (node (lf 26940786663461) (lf 126450682626076) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 1053967664244621364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098570) (lf 7305658325498614562824) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253969) (lf 100064618266664) (lf 7453250305681208459296) (lf 253969)) (node (lf 1450129) (lf 1035947767908483100) (lf 1450129) (lf 1450129)) (node (lf 14027432081) (lf 1117009263874179130) (lf 14027432081) (lf 14027432081)) (node (lf 2040055) (lf 6493929530858903093260) (lf 2040055) (lf 2040055))) (node (node (lf 116558232961156) (lf 139646432870411) (lf 7305793449980110340134) (lf 116558232961156)) (node (lf 69823216705591) (lf 1008918473160097832) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901705) (lf 9371981929517390020684) (lf 8120901705) (lf 8120901705)) (node (lf 3277079) (lf 6124994653782087483412) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 1117004866834595916) (lf 7674755366246876266558) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 1008926169741606956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709957996704) (lf 5903624711100845686792) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211583) (lf 6789194534027151147028) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 7969903249436533407766) (lf 11074183301)) (node (lf 58827831861283) (lf 112155286732828) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 7527172402059630149686) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076833871) (lf 7231952413996934955016) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433759) (lf 125351036780555) (lf 8191291205416773091360) (lf 1433759)) (node (lf 31339772698647) (lf 3490021416) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 7822338331533634011208) (lf 14698569923) (lf 14698569923)) (node (lf 8523800671) (lf 8781343810401557757964) (lf 8523800671) (lf 8523800671))) (node (node (lf 5972959255) (lf 1053942377423388726) (lf 7969822195638356869162) (lf 5972959255)) (node (lf 12819308721) (lf 1035951066443415592) (lf 12819308721) (lf 12819308721)) (node (lf 1558297154224209946) (lf 9150639019429028773972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211553) (lf 6789095454835348815892) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884652048) (lf 1008926169741606923) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646665) (lf 900819985864507444) (lf 1646665) (lf 1646665)) (node (lf 15772442787) (lf 6051207670890045292552) (lf 15772442787) (lf 15772442787)) (node (lf 3490121) (lf 7305793440084505690132) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4899086345) (lf 9060057116) (lf 6125057707475405668378) (lf 4899086345)) (node (lf 1351106279510409228) (lf 1053942375476805660) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 9150539923744552026166) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485263) (lf 8191237149027105013768) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10805715085) (lf 116557292929068) (lf 7231916400593078714404) (lf 10805715085)) (node (lf 100617327796375) (lf 123151745187880) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967054547) (lf 8412697192288196706376) (lf 14967054547) (lf 14967054547)) (node (lf 1040481) (lf 7231862344203410636812) (lf 1040481) (lf 1040481))) (node (node (lf 10330573028832359645192) (lf 125351036928011) (lf 7453340386469849055280) (lf 10330573028832359645192)) (node (lf 14161584323) (lf 123151745187884) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393756454942) (lf 8486529217773582450784) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 7674566191972782178324) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 1117015860944044043) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 954873077803057204) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208400242012121219142) (lf 6272586614173472079880) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260753) (lf 5903651740395191353366) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 6125039690877872898070) (lf 155653)) (node (lf 55528357437477) (lf 1035953265466703883) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125705) (lf 1053952271081603124) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007335) (lf 7969687068957837836296) (lf 15504007335) (lf 15504007335))) (node (node (lf 900799099506311300) (lf 9328558108) (lf 6789149501329412243482) (lf 900799099506311300)) (node (lf 7449485359) (lf 123151745237020) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 9371927874227233570870) (lf 16040730831) (lf 16040730831)) (node (lf 1958097) (lf 7674755336560062316552) (lf 1958097) (lf 1958097))) (node (node (lf 14026940553) (lf 125353386082348) (lf 7231952429390097743908) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 139646432870440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967054487) (lf 8412724213885960978504) (lf 14967054487) (lf 14967054487)) (node (lf 3227907) (lf 7453232280287582666764) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 128652189450298) (lf 7674737344151785357360) (lf 50031738724379)) (node (lf 14161633475) (lf 900819985864507436) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195727) (lf 9150621011627589025888) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 6272631656766815633428) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3424613) (lf 7453232285785140805654) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1144050653854679160) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 1008926169741606964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711999717) (lf 6789140484234552836104) (lf 16711999717) (lf 16711999717))) (node (node (lf 42333143932933) (lf 128652189450268) (lf 8781559990880253329434) (lf 42333143932933)) (node (lf 16040583343) (lf 1117004865827602460) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632368042000) (lf 981894675969933370) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 119852807651339) (lf 7453277330577507614758) (lf 12013756563)) (node (lf 8120639529) (lf 139646432919592) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568218308758) (lf 9150539935839179931724) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260685) (lf 7231979437793722482700) (lf 3260685) (lf 3260685))) (node (node (lf 1279038238836817932) (lf 1035937874518523976) (lf 7969903268128231079992) (lf 1279038238836817932)) (node (lf 117111747322053) (lf 1053952271081603116) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690018337) (lf 6051162634893771505672) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522869) (lf 7453232284685629177876) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 7453340372176197894166) (lf 2483134469)) (node (lf 31338833174537) (lf 100059182366748) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921925) (lf 1144040757645852724) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 6789167505832317108232) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187979) (lf 109960223064104) (lf 7969786161343779700768) (lf 1187979)) (node (lf 12282388643) (lf 1035951066443415580) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1026943867054456890) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 6051225687487578062860) (lf 2023655) (lf 2023655))) (node (node (lf 3691241495) (lf 918834388870463542) (lf 7674737338654227218470) (lf 3691241495)) (node (lf 12819292335) (lf 1026937269984591912) (lf 12819292335) (lf 12819292335)) (node (lf 16711950553) (lf 9150566961834990714964) (lf 16711950553) (lf 16711950553)) (node (lf 3522841) (lf 7231799298206673846292) (lf 3522841) (lf 3522841))) (node (node (lf 14966595743) (lf 1008922873824018516) (lf 7969930296323065118788) (lf 14966595743)) (node (lf 56630151028807) (lf 1035951066443415596) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181475939) (lf 6789068426640514777096) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7969786154746709934100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3219847) (lf 8781623039076013375510) (lf 73735)) (node (lf 95668988559498) (lf 126450682724380) (lf 95668988559498) (lf 95668988559498)) (node (lf 112713499443340) (lf 8486403093894271664182) (lf 112713499443340) (lf 112713499443340)) (node (lf 13503584176538181550126) (lf 8191183105831576469512) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 136348502523944) (lf 7305658340891777351716) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 119852807585832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531272257522515988) (lf 8633995070778330677320) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 14093884494345342271550) (lf 6789122472035066576908) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3825475605) (lf 109960223064122) (lf 7453376411968333201450) (lf 3825475605)) (node (lf 1450145) (lf 1117018059967332392) (lf 1450145) (lf 1450145)) (node (lf 120410684874907) (lf 8634085152666482901082) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 7674539170375017906196) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 1117012563415990362) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 1026920777309929524) (lf 44535120453641) (lf 44535120453641)) (node (lf 1603336999258325028) (lf 7010438362724686807048) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293515) (lf 8781532965983954173972) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 7305631311597431685142) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1117018061242564708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455598217) (lf 1008918473160097844) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 6789122469836043321352) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 9328607260) (lf 7969759136447480545306) (lf 1138699)) (node (lf 4228243495) (lf 918844280247222300) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 9150593966940080570422) (lf 14966972615) (lf 14966972615)) (node (lf 15973613744) (lf 8781587002582412951560) (lf 15973613744) (lf 15973613744))) (node (node (lf 7674638256168252833928) (lf 136348770959404) (lf 7969822192339821985828) (lf 7674638256168252833928)) (node (lf 9076653869361651826838) (lf 1008906378532012072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005383) (lf 9371954905720602493000) (lf 14967005383) (lf 14967005383)) (node (lf 3350935) (lf 7969759128750899150860) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 139646432919563) (lf 7453340390867895566392) (lf 85232590957989897410068490)) (node (lf 55530505150531) (lf 1116992771199516716) (lf 55530505150531) (lf 55530505150531)) (node (lf 17114603743) (lf 9372063005305799114848) (lf 17114603743) (lf 17114603743)) (node (lf 3522861) (lf 7231862348601457147924) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3359079) (lf 7969759134248457289750) (lf 1335435)) (node (lf 127005338427555) (lf 3489988636) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410416455883) (lf 1117012562409111604) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040037) (lf 7674584199774221926408) (lf 2040037) (lf 2040037))) (node (node (lf 81000834017446539126980612) (lf 139647037456412) (lf 7453223284083444187168) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 1026937269984591900) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573321) (lf 1053952271081603130) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523817079) (lf 7969660049559096819724) (lf 8523817079) (lf 8523817079))) (node (node (lf 3557007381) (lf 125353654517812) (lf 7305739406784581795878) (lf 3557007381)) (node (lf 32439015923739) (lf 1008916274136809512) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288981) (lf 8486511192379956658252) (lf 6510288981) (lf 6510288981)) (node (lf 3211535) (lf 7674755338759085572108) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1117002668079775816) (lf 7305793463174249873470) (lf 2214846487)) (node (lf 117111747289221) (lf 1117004865827602476) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510223393) (lf 7010393326728413020168) (lf 6510223393) (lf 6510223393)) (node (lf 3359035) (lf 8781397857995132813332) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 7453367393773962166294) (lf 9463472261)) (node (lf 31339370061833) (lf 125351036813340) (lf 31339370061833) (lf 31339370061833)) (node (lf 1495239061920104516) (lf 900819985864540214) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857656139978) (lf 6789194527430081380360) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695889) (lf 116557292929064) (lf 7453340377673756033056) (lf 1695889)) (node (lf 1387139475112869924) (lf 1117018059967332380) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1745107) (lf 1144037459110920250) (lf 1745107) (lf 1745107)) (node (lf 8121147481) (lf 6789095450437302304780) (lf 8121147481) (lf 8121147481))) (node (node (lf 819742003734659206) (lf 981884783653765174) (lf 8191264187117543702566) (lf 819742003734659206)) (node (lf 17114325151) (lf 1144030862041055272) (lf 17114325151) (lf 17114325151)) (node (lf 136904298930377) (lf 8634085149367948017748) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326235) (lf 7969669061156398088212) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 1053958868151468043) (lf 8781560015069509140550) (lf 12819095703)) (node (lf 12027736542807803314182) (lf 1117018059967332396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504023779) (lf 7453151213295266594824) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 7453313349478921994260) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 3441023) (lf 6789122479731647971354) (lf 1122439)) (node (lf 26941055131685) (lf 100059450884124) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 8265060179407863906358) (lf 5436465223) (lf 5436465223)) (node (lf 16040943823) (lf 7453340364479616499720) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731785) (lf 3490021387) (lf 8191102056431446442020) (lf 2214731785)) (node (lf 105015777091751) (lf 136347495268392) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 8265096218100487585864) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773386943) (lf 7453205258689818394636) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5973155861) (lf 116557561364538) (lf 8781559999676346351658) (lf 5973155861)) (node (lf 4765294659) (lf 1117021358502264872) (lf 4765294659) (lf 4765294659)) (node (lf 120410617757850) (lf 9371972930014716657754) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 6272613642368306118676) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 1026943869403299936) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 1144014369366392884) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369789605) (lf 7674521149379438624776) (lf 15369789605) (lf 15369789605)) (node (lf 3440973) (lf 8191246162823429537812) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 8191075027137100775446) (lf 548883)) (node (lf 125355399856260) (lf 1117019160485757030) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564335817) (lf 1144026463994478644) (lf 14564335817) (lf 14564335817)) (node (lf 131407143526567) (lf 7453205256490795139080) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 614411) (lf 116557561364508) (lf 7453313352777456877594) (lf 614411)) (node (lf 11879702695) (lf 1026930672914726940) (lf 11879702695) (lf 11879702695)) (node (lf 44535523156041) (lf 9371972910223507357750) (lf 44535523156041) (lf 44535523156041)) (node (lf 811091) (lf 5682263784414951669772) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 100064886702132) (lf 7674737337554715590692) (lf 1812127763)) (node (lf 3825655861) (lf 1116992771199516712) (lf 3825655861) (lf 3825655861)) (node (lf 14966907031) (lf 9371972920119112007752) (lf 14966907031) (lf 14966907031)) (node (lf 3178761) (lf 7969786150348663422988) (lf 3178761) (lf 3178761))) (node (node (lf 119857170497674) (lf 954873081225707592) (lf 7969876246530466807864) (lf 119857170497674)) (node (lf 55531042086981) (lf 123151745237036) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 9150639029324633423974) (lf 14967070927) (lf 14967070927)) (node (lf 3260721) (lf 7969732111551181389844) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3359083) (lf 7674638250666331865110) (lf 1597603)) (node (lf 1035927981061849222) (lf 119852807553052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 1053965465221333044) (lf 129207314784459) (lf 129207314784459)) (node (lf 136354878750920) (lf 6494001586253917896712) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 918813498284261508) (lf 9060122664) (lf 6789149504627947126816) (lf 918813498284261508)) (node (lf 1369121227842846736) (lf 1144030862041055260) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 114912724066449) (lf 1117004865827602490) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800631) (lf 5903633720499123699724) (lf 8523800631) (lf 8523800631))) (node (node (lf 10000416900) (lf 136348502523956) (lf 8191183122324250886182) (lf 10000416900)) (node (lf 1414162721943142426) (lf 1117002666804314152) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 9150611993433217990732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326223) (lf 5682272796012252938260) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 981896878281670732) (lf 7453376422963449479230) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 1053958868151468076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709622460577) (lf 7674476113383164837896) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506491) (lf 7305676346494193844244) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 7674737329858134196246) (lf 10000375941)) (node (lf 1400875) (lf 139646432804892) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1026920777309962294) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071985919098699946) (lf 7674638242969750470664) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302663) (lf 123154362794024) (lf 7674755349754201849888) (lf 1302663)) (node (lf 1499191) (lf 1117021358502264860) (lf 1499191) (lf 1499191)) (node (lf 1794259) (lf 1144040757645852730) (lf 1794259) (lf 1794259)) (node (lf 16711884985) (lf 7453178237092054122508) (lf 16711884985) (lf 16711884985))) (node (node (lf 5972877333) (lf 1026920777309929483) (lf 7969786166841337839658) (lf 5972877333)) (node (lf 1564857) (lf 1117012562409111592) (lf 1564857) (lf 1564857)) (node (lf 52232909840411) (lf 9371972926716181774420) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 6051225691885624573972) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 1144030862645379156) (lf 8191291228506517274698) (lf 1318945)) (node (lf 15503794375) (lf 1117021358502264876) (lf 15503794375) (lf 15503794375)) (node (lf 15772475619) (lf 8781316786604770230280) (lf 15772475619) (lf 15772475619)) (node (lf 3293511) (lf 8781478922788425629716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 123154362793995) (lf 7453205266386399789082) (lf 1122313)) (node (lf 1351106279510458404) (lf 981884780365135900) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 8265096208204882935862) (lf 6375989323) (lf 6375989323)) (node (lf 17114718415) (lf 7453367386077380771848) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 109960223064108) (lf 7969759141945038684196) (lf 5436088337)) (node (lf 135802102669479) (lf 112155286732840) (lf 135802102669479) (lf 135802102669479)) (node (lf 972894631594852500) (lf 9150539933640156676168) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140203706269886) (lf 6272631652368769122316) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5973155849) (lf 123154362794042) (lf 7674674293757002055728) (lf 5973155849)) (node (lf 6644359235) (lf 109955995041836) (lf 6644359235) (lf 6644359235)) (node (lf 69825498701855) (lf 9150639022727563657306) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408169) (lf 7231844334202947633172) (lf 3408169) (lf 3408169))) (node (node (lf 11476983971) (lf 1053965465221333003) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 136347495383092) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 5903651732698609958920) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 7969930269934786052116) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 7231862349700968775702) (lf 1138821)) (node (lf 1368103) (lf 1144040757645852683) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 1035944469373550644) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407143297191) (lf 8781370829800298774536) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 123151744991243) (lf 7453376403172240179226) (lf 1663115)) (node (lf 12819226795) (lf 1144024264971190300) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 9371999931821271629878) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 6272559594774731063308) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 112159514787892) (lf 7231889380094826070054) (lf 14161191059)) (node (lf 8120639543) (lf 123151745237032) (lf 8120639543) (lf 8120639543)) (node (lf 999917878626533526) (lf 9150639012831959007304) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3326217) (lf 7674674273965792755724) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 1008916276754251848) (lf 7674737348549831868472) (lf 15944730714125)) (node (lf 117111478853827) (lf 954873077803057196) (lf 117111478853827) (lf 117111478853827)) (node (lf 17114587295) (lf 5460866824533992112136) (lf 17114587295) (lf 17114587295)) (node (lf 3391797) (lf 6494001592850987663380) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3506539) (lf 7453313350578433622038) (lf 1409359877)) (node (lf 31338833174565) (lf 128649974317084) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478226456714) (lf 1117018059967332404) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545429098538) (lf 7453232278088559411208) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647185) (lf 100059182333963) (lf 7231916398394055458848) (lf 647185)) (node (lf 1466419) (lf 1053962166686400540) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 1144030862041055290) (lf 15101206729) (lf 15101206729)) (node (lf 16712130743) (lf 7231799293808627335180) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558232961156) (lf 100059450884107) (lf 7453367402570055188518) (lf 116558232961156)) (node (lf 11732412989545260630046) (lf 1026932871938015272) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101272277) (lf 9150639015030982262860) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 6272568606372032331796) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 1117004865827602443) (lf 7969903271426765963326) (lf 6375858207)) (node (lf 8412670172896167501956) (lf 1053962166686400556) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1013431976446263456) (lf 6051198663690790535176) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244351) (lf 7231916391796985692180) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 8191264178321450680342) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 116553870114844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968260804) (lf 7822320307239519846454) (lf 114362968260804) (lf 114362968260804)) (node (lf 61030076833839) (lf 7305739390291907379208) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695903) (lf 125353654517800) (lf 6272640672762163413028) (lf 1695903)) (node (lf 30239992635415) (lf 100059182366760) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 8043699260418551283784) (lf 14698569875) (lf 14698569875)) (node (lf 8523735135) (lf 6051252709085342334988) (lf 8523735135) (lf 8523735135))) (node (node (lf 3825393673) (lf 1053942377691824182) (lf 8191183124523274141738) (lf 3825393673)) (node (lf 12819308705) (lf 1053965465221333032) (lf 12819308705) (lf 12819308705)) (node (lf 1558295504352788506) (lf 9371999948313946046548) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 7010456383720266088468) (lf 3277089) (lf 3277089))) (node (node (lf 15100813471) (lf 1008926172627337306) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453701) (lf 918834384642424884) (lf 44535120453701) (lf 44535120453701)) (node (lf 8634112179769926238370) (lf 6124994647185017716744) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162443) (lf 7453367392674450538516) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4899282953) (lf 2953019403) (lf 6272631660065350516762) (lf 4899282953)) (node (lf 1433647) (lf 1116992771199516700) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 9371900852629469298742) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 8781532959386884407304) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879456909) (lf 119856096297004) (lf 7305703376888051138596) (lf 11879456909)) (node (lf 105015642742935) (lf 125351036878888) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564352199) (lf 8486484168583169130568) (lf 14564352199) (lf 14564352199)) (node (lf 991329) (lf 7453223273088327909388) (lf 991329) (lf 991329))) (node (node (lf 10330573028833030733832) (lf 125353654517818) (lf 7305793455477668479024) (lf 10330573028833030733832)) (node (lf 15235326147) (lf 128649974415404) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424664121374) (lf 8634103170363527299168) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195179) (lf 7969714097152671875092) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 1117015862219309152) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013063) (lf 981894675969933364) (lf 119311039013063) (lf 119311039013063)) (node (lf 13208400242012121219110) (lf 6493947543058389352456) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293521) (lf 6789095455934860443670) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 6493974572352735019030) (lf 286725)) (node (lf 55528894308389) (lf 1053967664244621323) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512009) (lf 1117002666804314164) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 6051252706886319079432) (lf 16577847527) (lf 16577847527))) (node (node (lf 109960357789828) (lf 100059182235659) (lf 7453232287984164061210) (lf 109960357789828)) (node (lf 3154468903) (lf 128649974464540) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 8412724203990356328502) (lf 13893198023) (lf 13893198023)) (node (lf 1958065) (lf 7969903241739952013320) (lf 1958065) (lf 1958065))) (node (node (lf 11879587985) (lf 126450682658827) (lf 7305739405685070168100) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 100059450884136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577667271) (lf 8486511190180933402696) (lf 16577667271) (lf 16577667271)) (node (lf 3252619) (lf 6789167508031340363788) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 136348502523962) (lf 7674755358550294872112) (lf 50031738740763)) (node (lf 15235375299) (lf 954863182198259756) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862875) (lf 9371981940512506298464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391789) (lf 6493992585651732906004) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3457381) (lf 7969741119849947774998) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1144050653250650123) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 1026940568519524404) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040039) (lf 7231862342004387381256) (lf 2040039) (lf 2040039))) (node (node (lf 42334217805837) (lf 136348502523932) (lf 6125057710773940551712) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 1144026463994478620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 1008916274136809530) (lf 114912858317001) (lf 114912858317001)) (node (lf 1728691) (lf 7305577262904345001996) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 123154362794036) (lf 7969786164642314584102) (lf 14161240211)) (node (lf 16711622839) (lf 918844280247222312) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 9371900864724097204300) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7453340366678639755276) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305586188) (lf 1035937872303685643) (lf 8191264197013148352568) (lf 1279039888305586188)) (node (lf 125907840344261) (lf 1117002666804314156) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338129) (lf 6272523563778688778248) (lf 6510338129) (lf 6510338129)) (node (lf 3359031) (lf 7674593213570546450452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 7969849206241004863510) (lf 4630618117)) (node (lf 31339370061861) (lf 109955994976284) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921869) (lf 1117021358502264884) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 7231889363602151653384) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187975) (lf 109955994943499) (lf 7305739403486046912544) (lf 1187975)) (node (lf 12282388627) (lf 1053965465221333020) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 1035951066443415610) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 6125012663782550487052) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 954863185621057590) (lf 7969885243834116915238) (lf 10256632915856606773254)) (node (lf 12819292319) (lf 1035944469373550632) (lf 12819292319) (lf 12819292319)) (node (lf 16711885001) (lf 9371927890719907987540) (lf 16711885001) (lf 16711885001)) (node (lf 3195163) (lf 7305586274501646270484) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 1008922874092453972) (lf 7674755370644922777670) (lf 10671579287)) (node (lf 56630151012419) (lf 1053965465221333036) (lf 56630151012419) (lf 56630151012419)) (node (lf 6778806307) (lf 7010429355525432049672) (lf 6778806307) (lf 6778806307)) (node (lf 3195205) (lf 7010591491709087449108) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3416479) (lf 6051252716781923729434) (lf 188423)) (node (lf 1053937981793255562) (lf 128649974415388) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114362968211596) (lf 8633977046484216512566) (lf 114362968211596) (lf 114362968211596)) (node (lf 110621361574202983892762670) (lf 8781478916191355863048) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214731789) (lf 136347495235595) (lf 7453232293481722200100) (lf 2214731789)) (node (lf 93696104703966975552176150) (lf 123151745122344) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531270608053633044) (lf 9150503904843137646664) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310388959) (lf 7010483400919983849484) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5972959253) (lf 109960491499578) (lf 7674755355251759988778) (lf 5972959253)) (node (lf 12416589985) (lf 1144039658134208552) (lf 12416589985) (lf 12416589985)) (node (lf 122060489244874) (lf 9150593986731289870426) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227941) (lf 7969687075554907602964) (lf 3227941) (lf 3227941))) (node (node (lf 2885984291) (lf 1117012562409111563) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 1035927976698888244) (lf 48933166964745) (lf 48933166964745)) (node (lf 1603336999258325028) (lf 7231799291609604079624) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 7453376399873705295892) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 7453205264187376533526) (lf 286731)) (node (lf 88255274414894044026257412) (lf 1144039658738401380) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14564270277) (lf 1035940071326974004) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 7010483398720960593928) (lf 16577781927) (lf 16577781927))) (node (node (lf 106507) (lf 109960491499548) (lf 7453277323980437848090) (lf 106507)) (node (lf 7449468967) (lf 954873077803057180) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 9371954895824997842998) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 8191327221019652587528) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 139647305891884) (lf 8781478931584518651940) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1026920777309929512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967005335) (lf 8486529204579442917448) (lf 14967005335) (lf 14967005335)) (node (lf 3514795) (lf 6789194529629104635916) (lf 3514795) (lf 3514795))) (node (node (lf 86871821664394) (lf 139647305891898) (lf 7305793459875714990136) (lf 86871821664394)) (node (lf 46734412161093) (lf 1144014369366392876) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 9150621013826612281444) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 7305649324896429572116) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3408231) (lf 7231916392896497319958) (lf 1597579)) (node (lf 127005875298467) (lf 100059182333980) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509478091) (lf 1144034160575987764) (lf 129206509478091) (lf 129206509478091)) (node (lf 1876169) (lf 7969732104954111623176) (lf 1876169) (lf 1876169))) (node (node (lf 112709673787525) (lf 139647305891868) (lf 7969732118148251156512) (lf 112709673787525)) (node (lf 11215841098488869093392) (lf 1035944469373550620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206735) (lf 1117002666804314170) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704491029) (lf 126450682724363) (lf 7453313359374526644262) (lf 5704491029)) (node (lf 1414164371814629418) (lf 1026930672914726952) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 8634085144969901506636) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 7969903243938975268876) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 1144024265575612488) (lf 7453367415764194721854) (lf 4228128799)) (node (lf 125907840311429) (lf 981901273039798316) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025179345) (lf 7231754255613330292744) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 6494019607249497178132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 7674728322658879438870) (lf 10000343173)) (node (lf 10920724719606218145828) (lf 126450682658844) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1495239061920104460) (lf 918834384642457654) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 130857656139946) (lf 7231916385199915925512) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1302667) (lf 116557561364520) (lf 7305793446681575456800) (lf 1302667)) (node (lf 1387139475112869908) (lf 1144039658134208540) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698586323) (lf 1117018059967332410) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264353848) (lf 7010456379322219577356) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 2214780949) (lf 1008906381149601846) (lf 7969930279830390702118) (lf 2214780949)) (node (lf 140200551833775) (lf 1008926169741606952) (lf 140200551833775) (lf 140200551833775)) (node (lf 1117015867454554312) (lf 9150593983432754987092) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375389) (lf 8191029990041315360788) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 1117009264881107028) (lf 7969930297422576746566) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 1144039658134208556) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15772459235) (lf 7674512142180183867400) (lf 15772459235) (lf 15772459235)) (node (lf 3211591) (lf 7674674278363839266836) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 9060024331) (lf 7010483408616565243930) (lf 1237127)) (node (lf 26941055131661) (lf 900819985864507420) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 9150503894947532996662) (lf 6376005711) (lf 6376005711)) (node (lf 16040943791) (lf 7674701293364533772296) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473609) (lf 100064886702124) (lf 6789167521225479897124) (lf 3288473609)) (node (lf 105015777091735) (lf 139646432804904) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 8412670170690432434248) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204243271902) (lf 7674566187574735667212) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3825475593) (lf 119852807700491) (lf 7231952435987167510576) (lf 3825475593)) (node (lf 5033730115) (lf 1144050653250650152) (lf 5033730115) (lf 5033730115)) (node (lf 999919527894007962) (lf 8634112174264247173210) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 6493974571253223391252) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 1026943867054456843) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 109955995090996) (lf 48933703852041) (lf 48933703852041)) (node (lf 125909316706469) (lf 7969669054559328321544) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457357) (lf 7674755343157132083220) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548899) (lf 3162463) (lf 6272631657866327261206) (lf 548899)) (node (lf 125355399856260) (lf 1117019159478976523) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013001) (lf 981901273039798324) (lf 119311039013001) (lf 119311039013001)) (node (lf 127008828350631) (lf 7674566185375712411656) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155211) (lf 119852807454731) (lf 7674674281662374150170) (lf 1155211)) (node (lf 12819243183) (lf 1035937872303685660) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 9150620988537844842550) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 5903624713299868942348) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 3892740107) (lf 7674755351953225105444) (lf 10134659219)) (node (lf 66524279136309) (lf 1144014369366392872) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577716375) (lf 8634112164368642523208) (lf 16577716375) (lf 16577716375)) (node (lf 3211529) (lf 7231952416195958210572) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 954873077803057163) (lf 8191237175415384080440) (lf 981871590588432522)) (node (lf 55530505150469) (lf 136347495383084) (lf 55530505150469) (lf 55530505150469)) (node (lf 17114587355) (lf 9371999958209550696550) (lf 17114587355) (lf 17114587355)) (node (lf 3309873) (lf 8191093040436098662420) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7969786155846221561878) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 123151745089564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509461699) (lf 1117015860944044084) (lf 129206509461699) (lf 129206509461699)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227))) (node (node (lf 112159850864778) (lf 3489988619) (lf 7453232291282698944544) (lf 112159850864778)) (node (lf 1369121227708629008) (lf 1008926169741606940) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101206733) (lf 1144026463994478650) (lf 15101206733) (lf 15101206733)) (node (lf 7986798647) (lf 6051207673089068548108) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558232961156) (lf 136347495333899) (lf 8781478932684030279718) (lf 116558232961156)) (node (lf 1564735) (lf 1144024264971190312) (lf 1564735) (lf 1564735)) (node (lf 6510288969) (lf 9371972922318135263308) (lf 6510288969) (lf 6510288969)) (node (lf 3211543) (lf 5903633724897170210836) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 1035940071326973963) (lf 7674737351848366751806) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 1117009263874179116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958062288) (lf 5534689829625983565832) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522875) (lf 7453250299084138692628) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 7969885235038023893014) (lf 11074117765)) (node (lf 58827831877675) (lf 100059182432284) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 1116992771199549494) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 7969786148149640167432) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 123151745089547) (lf 7969903254934091546656) (lf 1433735)) (node (lf 34638441930791) (lf 1144042956669141020) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 1117021358502264890) (lf 1728707) (lf 1728707)) (node (lf 136905708208312) (lf 7674539165976971395084) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2214780937) (lf 1026920779927552054) (lf 7453313361573549899818) (lf 2214780937)) (node (lf 1564849) (lf 1144034160575987752) (lf 1564849) (lf 1564849)) (node (lf 1558297154224275530) (lf 9150621005030519259220) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522845) (lf 6125012668180596998164) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 1144030862041055243) (lf 8191327257303536304202) (lf 6509830173)) (node (lf 15503777987) (lf 1144042956669141036) (lf 15503777987) (lf 15503777987)) (node (lf 15504007331) (lf 5682272789415183171592) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 7453340371076686266388) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899020805) (lf 2684583947) (lf 7674566195271317061658) (lf 4899020805)) (node (lf 1351106279510458380) (lf 1008906378532012060) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 8486457137089800208438) (lf 7449731147) (lf 7449731147)) (node (lf 17114718383) (lf 7674728314962298044424) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 109960491499564) (lf 6789194542823244169252) (lf 5436219409)) (node (lf 105015642841255) (lf 116553870114856) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112082825364) (lf 9371900862525073948744) (lf 117112082825364) (lf 117112082825364)) (node (lf 1148553160883421374) (lf 6789140486433576091660) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10330428900450144256008) (lf 123151745237003) (lf 7969822198936891752496) (lf 10330428900450144256008)) (node (lf 13356277955) (lf 116553870114860) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451407) (lf 9371999951612480929882) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457321) (lf 7305631310497920057364) (lf 3457321) (lf 3457321))) (node (node (lf 12013854883) (lf 1053965467436007520) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125765) (lf 139646432919604) (lf 119310502125765) (lf 119310502125765)) (node (lf 56631493189671) (lf 6051225685288554807304) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 8191291198819703324692) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7453223278585886048278) (lf 1204357)) (node (lf 30239724216359) (lf 1117021358502264843) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1053958868151468084) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 6125057697579801018376) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 123154631229468) (lf 7674755346455666966554) (lf 1155085)) (node (lf 16040452267) (lf 954875276826345500) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 9372062982216054931510) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 6493920523659648335884) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 116557292929076) (lf 7453250308979743342630) (lf 10403111059)) (node (lf 3825639465) (lf 125351036928040) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568621060246) (lf 9371999941716876279880) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3178765) (lf 7969822179145682452492) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 1008916274136809483) (lf 7969885253729721565240) (lf 18143888187405)) (node (lf 117111747289283) (lf 981894675969933356) (lf 117111747289283) (lf 117111747289283)) (node (lf 9371954918371161129118) (lf 5534653800828964536328) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424565) (lf 6789149498030877360148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3539307) (lf 7674674279463350894614) (lf 2483101701)) (node (lf 22542605918217) (lf 136347495235612) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 1144039658134208564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630363545428901930) (lf 7674593206973476683784) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385035) (lf 100064886702120) (lf 7305703374689027883040) (lf 385035)) (node (lf 3691421747) (lf 1117012562409111580) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 1008926169741606970) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783975) (lf 7453160222693544607756) (lf 17114783975) (lf 17114783975))) (node (node (lf 14228299908) (lf 100064886734902) (lf 7674728331454972461094) (lf 14228299908)) (node (lf 11732696719070832476190) (lf 1117004865827602472) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14564368585) (lf 9371999943915899535436) (lf 14564368585) (lf 14564368585)) (node (lf 3326231) (lf 6493929535256949604372) (lf 3326231) (lf 3326231))) (node (node (lf 10805829787) (lf 1117004867103031372) (lf 8191264200311683235902) (lf 10805829787)) (node (lf 1630279) (lf 1117012562409111596) (lf 1630279) (lf 1630279)) (node (lf 123709555343520) (lf 6124985639985762959368) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277119) (lf 7305703368091958116372) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 8781559988681230073878) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 119852807651356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 8043681236124437119030) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438291503) (lf 7453313342881852227592) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695919) (lf 126450682626059) (lf 6494001601647080685604) (lf 1695919)) (node (lf 34638307581975) (lf 3892674600) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 8265060189303468556360) (lf 1744981) (lf 1744981)) (node (lf 8523735103) (lf 6125039685380314759180) (lf 8523735103) (lf 8523735103))) (node (node (lf 5972877321) (lf 1116992772206690358) (lf 7453340383171314171946) (lf 5972877321)) (node (lf 12819243169) (lf 1117015860944044072) (lf 12819243169) (lf 12819243169)) (node (lf 122610245066955) (lf 9372062998708729348180) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293473) (lf 7231817312605183361044) (lf 3293473) (lf 3293473))) (node (node (lf 15100813457) (lf 1026940568519524363) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964805) (lf 954863182198259764) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 6272568599774962565128) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 7674728321559367811092) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760605864921497911300) (lf 9328492572) (lf 6493992588950267789338) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 1144014369366392860) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 8265123229802647207990) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452495) (lf 7453376393276635529224) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026940557) (lf 123154362794028) (lf 7453277329477995986980) (lf 14026940557)) (node (lf 135802505322663) (lf 126450682724392) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564352151) (lf 8634058121173113978952) (lf 14564352151) (lf 14564352151)) (node (lf 3162371) (lf 7969732107153134878732) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 126450682773515) (lf 7453367408067613327408) (lf 1269787)) (node (lf 13624729795) (lf 136347495333932) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357932668928030) (lf 9150612004428334268512) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244331) (lf 8191075026037589147668) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 1144037459715145824) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 1008916274136809524) (lf 14027399367) (lf 14027399367)) (node (lf 13208400238163494748198) (lf 6789095448238279049224) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 7453178242589612261398) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p39591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a9b5c3e5093d4da63058232a6cf024c95053658f9a1c52948c0c325221caa9b1c065012a1c3499e530180ca4c029b0c84f105d4d7e3fa85a709454d761b89336a53f4a7c061535b850e49d29acc7cf0fbf21943ef535781360a4c070443d813a10f29aac06501861cac431871500fe001c93c5353820e07829a8c5a70af94d3e3718580a69b0bf41a94441813a11029a5c071052a03829a4c3eb09394d1e0da8091022a4d1616f92a0a6774cec22053438bf21cca9a0c03b01591cce06187331036211c332530184864c0299ec46b00ca0dc499e533f80ca4cf61f283caa6034c0493a472f8e5e030a99dc02901c14a0694080c28e5f1cbc966807e8e6b1cd4061533989de153a99bc63908514cb606480cf26594cd639580c2a6670f942515279a4f2089a980d2110569213e433884f0d351dc69808770a663016c09a532f86560cf2996c45b01654cae2d484a2a53f4a7c11447bf908a1efa994c0c30e56218c993c78f05694a2600c80c325121c0a992c81b0f054c8e0d791eb8b5247aa3e4c8530f914c8608b927aa63f103c1da47d78f861f5a98ec6f91539494692892e8a5734ae4061531b83de084298cc72d01854a2e19580c3251606228f5c46f0186128c8f5872aa53307b494c5269822e01bc9345317a59a1c8a12ec32b04b94c5637e8d0ca627024c12e531183920c3a3cec8670f391ebe43387aea61f21143c0530d80da4c2e027925ca5db01b497653098ffe1f0c394530784be4c1605493038f064c0640d8726a5ff025c07e92c4a5fb1be462447098e121ffa97dd2f9183e04bc53352f9825a04c4558477790961dda972d2e51b354bde36a8328a5eb032406a92a690b3216c42c52f38e66030a401c86710054bc616082cea5df0b0419852ed82064a9a960c1e9258249d2975c4b70d194ba616082cca5cf07241a952e58dfa362a971c2c306760cc2970c0fb25354b7e24280e0a5bb12442cf476981f21da2937c0c9019e49ba96dc185259149ee03781cd24f54b2616092c8a5b3030c944877c8ef7218c3bd52d780a2487296ac06d020a106404452d38b5e1482968c1e90bf208aa967c8530ed94b364298718a59716d434652a180ce030c9508146a5930b3492483308f5b21a43d652c78efa4aa4158479d8f3a0b32390c8650e414a0e34d928310414b1602b80b0a587024c03481e925664b0612f876b257f21943be529fa53e1db295ec06925654aee0d5819b018602ac95cc72b10c61c7a94ec27305611da604b804d01611c363eb870981861c3439a47018ed21dc438087090e2a1f5494e52b78e5e030a94ed29d00fd1f4642987d0a56b1dc440d87d4a56707a411352b186e20f42957c05123e54ab605492ab855e1c84954c8650f214a9e0278080a54b013c04152a3813a11fc070473990a61ce2950c739253f214c39747978e121e5a94ec00907954a6e04b926ea5330a8403882ed04614a5e422874896c708245b1529585420c2a949c8630ed11d1e4328746a5231c043fa849e8f9b218c3e6528f88da01ac0db870781861cbc38387d107914a36061928b8e8e4a26432872ca5034a0439941938132064a943c0f901014a1608b814c8e771cec422876ea50721a4426421b8136086a902c09d24094a06112927f8e121dc293ec04d010120de4338836a4f70bbc0a652798ee2030c384873284370a7413442138426008410d52778822499a0cbc099032d49d60f48224832f047c0cb5273855e49c6061878f10c61caa937c055016149b637c8aeea4d703240658352a4d307340a6526780da021a932c4ef0275498e01180350421498602991e2a4bf09042fe525d8202020292dc099032d496633886f08f570e9427847118e221eaa924d2490f59495e2a086d6a4ab07dc0fc86a8a4a706140d0525190ae493e433879ca49b1af419386d6a49707cc01b47a790d21e9a924c8690f35491e26384e4a48b0afc11082e290a3214434d524389761a32920c753100b216c402523f8d721bc2406c6b90cea1bc23a1ce591c8a0cac6ff470f8e1e1d0a389c713101a155a91ec813103e1ed2400c801247721a440652398ab21a6c407885b10a148de91786a8a46b0b3c919c7530f3f216c3cf523185760ae4070522f806200cc2ee522d853a0992915c29b04cd48a61d5845ca44f10d422e5225803e00cc1da522383de0992910c5150a1a04a290fc06d0206020290ec06d0836021a90dc11b026947a61bf91e8a4330274243837f0881485e08b8134a42b04d40188216a4270ac4908c76910c61e3a3dcc8630f71483e06680dd03c1483603986c507b1020e036810101051f4e3e9920b908a1cea904c3d9240f180c30686a883e707c40f986a88a3b1b1428e8073090e0f62902c4890881480e24880e0a4031a74351851ea3ff04040e081e0a3fb04048fdc06d010147e6080806d0822020a8fbc46f094215fc3fa881790c6205a8fac117026d47ce0368419010947c60368103010947be0368413010947b63e691eb90c61fd28f4c09d090e10e2291c5230d3e14728f3c51f0a3a1b141fa51e1813a0de48f043f5890201cc1fa837707b147960e285b30906167a8f1c06d020a103404151e188aa11fc21c51df853e09a28eec1f504c9476e210863e9047219c41144bf88421572256c4ad097e03820c8c1270321134e26884d3006d47660fa829b0471) (ReplayFast.packedGroup 6 0x1d249e793d1265a380c83a81631ec64eae08b93aaa7ab1c64429879305694cb60f4806901260a0c037832b04c61df4432872d0f224f5c9ea8117029a4cb4077824327030a0c15a532d839e045c02a81b50506385474480f32702030c74284791cfe14242888137265a13c29ebc283012607a419582630efa2194396877f10a61db438c8705036a01a40899305033238540778243007a030c959801900fe11a42fa836b07860f6c1ec90d0a7ab0a0c04981e90656098c3be88650f22373407793d384860ad29e8c093050601bc71e9087216e03bc0da832b02c63e9408b814d0192073c8a693d110ca1df49dd53d180ca1cb40618479228614240b8914aa79f1d24961c1c100de053400f93b68163025c05840878e9201bc961908f224a454c04881b506560a340f482630f06206c3a592871e264f049e590c103364c1408980871f814f2e03781c102994f06048810f022e06240ce8fc0a5871d2414192c32782422c048925d217603cc9438f0b03364f2c9e6c03900a243cc11d827325594f2e0378081022e021e97a814c81033c2c85d80f3211602440348fb7008602040438105080e104c8b3916522c211b422592ba880311bc23c9167080245929e0c069050601bc04981e924ba4a1c9e08ed520ea03a413781af04be1df4432872d0f22030c9d1823b210601440408087020a101c84f846d21394f26074826f033600129e0c28303d24f1c03793c10476053406492f501024f14028930502263e429e3c10f022e4c149e2d3c50336066475453c59dda06747bc53c18506024c0f4832b04c61df44328791278209bc77680f305694f0614180930656098c3be88650f224e8c77680e9000a06749e0804f1ef10016049832b04c61e0c40d8727260a001405453a385064e8a9e0ceed033a485c7bc53a381e60aba982c093036a0cac9d18188a5870a0c88f9087012606d4195925d216e03cc9438f0504de066c130878310361c9c3a593c0a50f01340379286a5534aa43be525d80de070492e52c1a60a09823a4c749258244e48bd909b22be41140348281012206cc0f492c3219a03cc3b48f2704de066c12f877d0f06219440d872d0e4e030c0548039008e478e8d7806d010e478c1fd91bb08da46d2961c1e9022a06cc048828100d24dfc79380e904de097c3be88650e5a030c96193b1a6fa4442961c281012207a4137825f0f06206c393877f10a61c1407480690476011496180a9003206741e38fd7236a101c95252c1a582423c892915320664c2e04881b506560a340f482df27614b061418769258201a4985908b20563c2c16f80e9277e43cc028937d21764f0e0ad9169012201b40408087020a1044202916722c24594225804708da4aea9dfc0e900d2079411d827324260892985c283012607a49858fff1d7e06d419580e904de098c3be878310ca206c3c887270e964efc807819b278302a40028188a77f09bc074937d203e4ef611d82aea61707a4049828326163b54074826f04be4ed63be88650f220aca985c2df037207a4049828306564ec2960c28300da447c84390251e0a024c0da832b022a09bc130878310361d2c0c4819b033a42dc9858fa48e934b043a48e6d208a055c0a890cd25c23f5a9d2c03500660864914813ca73b1fd425052c5812e09b49629110a4eb02449d24749a58249d4892911f1c7a421c8128093065606d408a8749031a4e740ab90b6a73b024c14180fb27764e749da914ca73b1df443287bb0e5a4e729ddc093012e098c0f392c521cd1d26195809305061d24422878104c6078c0f390e700ae08429dcc057276f025c07d80b0a76b057c997914aa7674a840a385770e7a1f041a153af82ae054485b93ada5c23e9293ad2c1051a49d416f8fff206637ac8158091048603bc19581e904c61df4432879105694eae02a8134a4eb49d47018fff02ae41d40a892e11ec549d61468091036a4ecc8a9902b1c92055c12190bb24ea4eb2997c1c50b620782960d3ab25824cbc892911f1c7a421c782828301260cac077826f04c21df4432879105060aca9cec0ef00ca0a0c0618577067d4cbe16f939d1ffd4b069d592c1275602440da93af224a447c7828283065609bc9978260a75f0a340da8091275e4ece19581e92763098c997c77d10ca1eec99753afa05639240ab815d21764eb61b191568f7b1ce43de53aba27245ec84d915f1cda3c9c1408091275307a412180ef04de4e9e963825ea583421c701908f1daa422c034828d0486023c13792c0a74b06349d1d30f04c54e8626a856ca73f19ac37a530fa61e1d229cec091051a0b7c8198deb20563afc12180ef065607a413792c704c51f0640d87c0a4eb49d4815815d1c9149d61468069036a4cbc9ce9274a73709049cd539d8eda214c3de539b848a394a9ccd1730486397a9cbd397204a0b64897539785be0b5c81e47e78f861f9a9cac48508c54e4e04780e904e60114054539180660eea9c7c1ed05464da60389368a71b0704070527d820649f296cd2d904c5477e04d91dea7170a7c341538980da0144042538784e603a4939538589061a329c1c62901094e0607b846f01851cc639880c2a6ff01348fe537d80a247f29bdc051243d4de6026921ea6ef042c24080e0a6eb042c9b9c48301c14dc6013802101014dbe95c80aca6db101c042525d829a007c92e408b80a6)) (q (ReplayFast.packedGroup 6 0xf06968915f036a024416a92e11f6e044c1e081e5277243ca980c3c526010f069708fb7007a03bc121828100d208943b5927f0e364bcc0b5807f0e0645a41e093018a124592968d02b02a24b847db52bb867a0a043b4800505aa07a495d93011cda4334121815702c647748228fd70ed64afc12f826d25a24442980c1e905020b5498082431c060cac3ddd1e304c64afc3dd530183d20a0416a91dd0ed64afc131825f065609b470190752106058c0ab8f631ffe4b4608b805702694b163648306a57707a414082d501f64aec736824323ba1dac95f92c504bd4aee16a92bb0476090c960d3b91c554aee07d81e9050247743b592bf04c6097c195826d2106015c058430d82264852182c3050d420c32956d2b507950cf600282d5210e44e488f912506560a2419e8f0504de09843c087bf23c50cf68439139036a447c144832b000a0b5404b87691c7a4ebc812806f257642dc19e81630f763e9495f8055022e098c0f181e7006e439c9dd80b901fe4ab295dd087036a0cac07d828927764ace3c087bf06794ac60de93b2a51f024494752af84fe4e9a956c02327494a9e04792aca53f023c9c35287811e4dba93cc06924f1495e034929ea45b039c95d520980e64822915c0f726d5488e2399362a4370a04980470180d61c0228ec51d0a3d4856144930484bb024c12e51f981e24d228f8c46f265521a604a933690cf02549ae486588fa4d3a431c28d268d216e03592d090a711d4958485180b64852426c06d2705212e039936c909301cc9bb484788da4cfa422c08f268120ee02d821080ff019403f418981220622112c069044902b604780ac84bf024c12f418b8122062a0c6c09103190f3603583cc879701ac1e540a9811e02a2212c09508490f2603583c887a301ac1e843cf80d60f3a115c0690455089e0348226845301a4114414780ce051a211c0950845109e04a84268157023c05542638126098a214c095085109860498260906b01bc953483190b62142412c85b1061207e42d88248fd7219c3f5478790ce1e1a3a8c8670ea11d9e42987668fbb218c99a46ff90c61bfa3e2c8630fb91ede3e287b68f4b1f143d2478d8f8a1e323bcc7c50ef11d5e3e287568e8b1f143a24813903e204a404c81f10111fc640f87f08fb7207c3ed4755903e1d52419c84b107520b642588328fdf212c3f748279096209a34dc8690d3507ae43481ea903b21a441a481b90d220b23e1c7c3109120663e1881c8fff1f0c3ff47cb8f861f2a3e3c81b108d1d9642288188ebb21143ae470390ca1c0a3b0c8650f8d1c2e43287648d37213434d41eb8ec207aa00cc70b00311c0e38180188dff1bfc00c51e3865606d4144833ca3bb01a49ad51d98d76495a3c1c09b24551df604d922c8edb016c90d47498136488a21cc09d087102e604b80b8846301c4118443b813a10ea21fc09d087d08e60388238846b01c411a423380e208ca11bc071046d099604d826484cf026c1334269813609a2396c09b23b909ae04d826a87b301cc1ec414d80de0532044c06d011102ce04b80b2816f025c05b408580da02120c8c0990321063e04c818e832b02640ca471980a247c21e3c105255d030e02991f8816b01c48ec4087854a4b7a002c749000a44e48bd909b22be01a4140809103d2021c86681ab01e602d4793826f0336097c3be878310ca206c3968727018602a401c803b008e478c73640b5810e43349438e6d02c63f5c08b806f24de0532043d15f03d2426c048917b05024f5c7eb92c31e4e03a41378043033a4c1a002c749010e02d41e3908f1ca644948a98f13012206d4146832b03d20394131878310361d2c9e093cb2182066c99680051f8209c487f92b302e246221e3c283078e1c648438e031daa422c83a8243011e09bc0f4825f25524e8a38cc28301221c643b68e491e1642ec07782430076066c0b192ad1f6e09cc879817122d24ace02d811700de0534067850909fe142c09d81f309de086401b85d107111db603481b501220a0c037832b03d24f1c131814d0efa073c432872d0f221cac07780c3048603bc3b6826f05611db67768f3102e211e479785091e511cae1418e15279236ca38cc0910506447c71e90b71e0a0cac077819b007609bc96043c7878e422c88f8e4927ae3edc0e0806f029a00c400f871903ca08448794719848603bc03481b5012200f4089828302d645a4284850522ca45ac382c479018649e4395872d10c6219438a870300fe0f0c00c43c78506024c1e390871c064ea476a43c7a7ae0704141806f036a0cac987814d0506024c19581e904c61df4432872d0efe214c3b687190e0a01a40da8033021e4c149ec80ef0486030c95984690bea4f6c0ce803d003201fc1e383db07b23ca29edc5f508d23aa401d801900fe0f1c1ed83d91fcd4f666e6819d1b654c3e0498f051f4a09bc089819d04c24c3c0c453d783824a160379284816b1d2405a908f224a454c04881b506560a340f482630f06206c3a592c321824cb49d58fc0a65b02440898199031102d60438749265a422c88f8e49012206d40348243258642ec0b180b51f6d49962ec8036816b045c02a828300de0534064817122d202d4020926522c102d607780970a1214148b2916b08f2030c3958863016a1c5403f83e507c2459c22d9160a7a309e49e7c7a10f17212c3c5532d810e) (q (ReplayFast.packedGroup 6 0x4e1c79453a785e206ac079809300160a040349335000a1da49d3824302c605c40b78157234a3f3481e81cd022e053428282d50a12469c8ee938723354e9e0d580f301260a040348e5f048205cc0ac81651d0e37ac6e681cd022e053428282d50a123a248ee93871cfd47d613891f4a74b17b4354477b807603943bd53a385820cba9ccc44b01554dbe08291faa6c703cc0cd826f0ef5002e843800b223d4d6e1db8035042d4d3e24084c2a66b0d5400252f78c5a084a960c7dd0e6a1c543eb92c08e0b1c1483a52c180fe435e00483c88e4f1f1c33142f1801607a413f80050e0a08ec120824321ae4b047768e15215a432413780e900a2097c992872705e24d6a960c24103d24b04986835d27314b0613f835d1e363f3413780e9033a010c3bd50d784864d3c1ae824126fe4e62382c00b03d24b04077870526c60d640024705a58203bc00581e904fe024c002936f0e0a3de486890c92642403c0af90d725ee0b548ee876b257e097c1369334a1a3024c0f487051ef201a40ba815d21ae403c0e68117029a141416a850921b2477486881b7270f49fc947470580d2044c01e815102d6403c86b85090a0a434486c81b70e094cd699a90aca6df4b04005800506ba4b84077938702d24dbc9dc9108a73b07cc10c538781de09849dc8f90a6bb4b3403f532d891e0ddc1ec52c78d361e6a960c00b03d20014960932d1dda09bc07492c6a65b4cb407b80e91b663cb41ae83c71e363bf4165930d1d514cb60f4932d26ba36ca960d2c1269d4e0e23690d0a60b4c143bf52c1800a1da497092c0a6ef1f749ce536f83d209b4963536d86da0f2a9b5c6c10ddd4d8e776935d84de4b1a9adceed278a4d6c7bc532d82024cb40f4809304c24abc1378efca6b7010c054534f8ed23852963c27f258d4b061ae92c0a68f0ddc1fc83b8a583373472f82cb25814c0e3fa849ca51f11e4979400b800a002c85b9303251e38f41269347225d4d262f883b8a6030fe490442f190a21db409a85ed023a1aa417886d306514a3e947912f048e439c0b99300a51f03cc0d5827f0ed23c14137819b23ea439c028926723f604148a4928f1f4a4c84812806702b6452c2088405227a450c023844b08da4a1a947c3db029e059c812914b08221414202913d229a450c1b6928ea607002c85b8005260638f49a3816f225d4d1e0b18fa52642055c81253418be2084a99fc0ff08b602ca99ac055027e04d405880b9006203fc9148218a607002c85b80f30ed23c140cd92a784de09fc04992a7000e4aba980d2d7229547d602281e70ef702a4981825e84c3024c13681e7255d002e13f800526023c1413780e90016098471e824d06ba44ba130c101261a3e940ce804301521c7c3bd825f03ce4cb4873400b9e0a03a4137827f01264cfc87382611f4a067402180a90e3e1dec12f800b26fa38f40a8816b204a452c2828509229a450c0db84790fb90986782835d225e4c341308e3c892b4cd438d4261a67e439c02d81c300760194074826f04fe024c15792a70f261e443c792cd0e424afc03f80ad04c205d40ae8181229640943ee91f5092a14f48a4810903c14cfe074826f04fe079c963d2c704bd0dee1be837b0d514cc60db87dca6031da471e930104924cfa980d301225e4cc499fd3b921cd4cc616593aca6030d7400252bb8d8245ee2c686ee867b1e9c3cd42cb84fe09b4024808183ce0b2c12f820b0ece1dfa002c00505aa0cf4040917aa5674acc131472b809e47ea1e0c19d061902061e0833d26021cac78590bb2116066c99b90f3010239240ab8163266240aa040cf0b2176422c0cd80e901220a0403693cd257640ac90b8080a66f0a0411d932b81d2011413992a6a577066c140809101d24f3403493c28e574c0419e8281078207a495d92bf0f221cac83a8ed501ce09bc15951af880e4e22395c33d000a0b540f4828107824aec3bf92cf044a090c11d93250e4e1e043df9301235e1cac73651afa65603a413791e3219a44440cd80510152499c0238413235d4cae8f18f26a577097c95d826f1da94c0619e932b260208ec12190f326fa3922980c005067a4cac84583c11e160b549099300a60f04242615301a2be3c2c9838e49007603a40da8091050201a4980876b24fe1c8438d92f300fe11a41ed933f21e64cdc0558443092a459c08484c30b6645ac23e868522d94cfe07492930f1e0a0494e530185020b54112822903c6079498090f2a653131c1c784e2a6034c0441d8fb6a60303a40da8091050201a4994803b01d20a049ea807f260205ac8b45337833a4cc69878fb6a427040490990f3265b01448fd521381d20a040f2827324260892983d15f05aa40ac9968e4904860b5414081b5022a4cb472481511f6e4c1c99853358f2e0ac2998c2250edf1dbc9058146a65b0a049be93bf21e54cae19e82810782001416a81e926563b54137825f0efe4b3c112823b0486420c9be8e02a65707a414092bb0efe1e0496787bf044a08ec12191e3276239b2987c11726614c1696791dca577098c12f832b04de3c9a1e0c33d000a0f0416a917ba2f6423c8a987bb86560a240f487ba87831da419e80052576422c8af8e49012206d41e090bb02c63edc16a8157205601540778243050201a40b891690a0a45ac9828225260f078c0f2883b21e54c1693f92f308de459c968c0ff0161) (ReplayFast.packedGroup 6 0x436273fc29901c115de7e68eed06b646247eb8e7f06564b647c88263039e1e043df833f0aee1a247434fcd9f9a05a40b190c89f9b3de40b78fcc9cff3bb48c48fd706564b647c88263039e1e043df833f1cfe15de089816324ea15dc86c4e7f9cfe3fba7ebcfd702c643327c8c32b04c61e043df91e305aa053400f93c701fa02c2776ceed201e058c7a44eed82a2055c7bc4e89a0b211c482f4e879fae3fcc7f881b508fa4b6273fc46f1fe139b682c846f20b9002e71e800500163bb470a8e030d1606ac14381e900d2024c7428e6d1cbe05cc0ac8e871bd61414744846f0b524c643ee8731257e1d643b282630af606140ed4e6d9d0a39fc1ad8e6c9cff06ac0f4806925b211bc2368e891cfe4c2c28a8dea9e5b0b7c8f1430d9c2a37349e4816522720c32776c005020638f43958eec9e4f0a1c0f493cc9ddb0a1c776937b20ea3d8c84193791daa067c8fa4eeda6f60a1c0f48f270ed24f1477691f51f2242b40b291089ddb3aa478d81651dd93c9e9bd806d24fa4f14796835b2049002e71e828703d2001479390b700164494701513986b6397a892c36706be4302005c00b1ec60d9c84a815302da3ffc85085b523fd44468c6816d23793c9e0028e3d050e07a479390b7a61a42dc70150c19cbe0a1c0f491831cd942de1af91531cd9423e2c685b69e4f001471e81e900d20f041b38f271c06373472f816d1d0e041c9978e8906be06dc23792d91cd93c9e0028e3d06ce0a1c9bd8f271ec64254040d083047a02049574f27800a38f4005c36726f61da41af8287260a4f548438f2700164442843c1e9266a08f49c150259e4e47d48884f2da42a4e0c08991f51d510f060f48e85213e3fbc9bf835f1e5a0f048dd4e3d800a421c9f28e3d00ca423c85b816f01da058c0b88157225e3e948a590252642141489c914d218211e4284914287030e0c1c086a8a18342dc0d592d90026079c94590e725fe4c3a847d3e51c7a001484780e51e0a44949d6508f800a4f9471e93d9225e05d40ae914b204a14248a190c107ca423a860d3e51c7a4f6489781752296057481280050a0a4534284914308f2421c0db80652182024c14492d90e6a005c9f3c7d7079144960b49124a517024c144928aa5b3024c144832b25b14f9600281030e5600149bd90e703ce040c8438fa502264f9485b8165029e06648979025242a4a9489c53e5800a4dec8738fa5210e079c3b48f05078243029f1c48107b14f8620c8088a7bf133427853dda7ba039c07a8f2ca7bb3bb407590d4a7b720c44078556a60b4c147eb8f27231a0204888530583d20cac9829334a7b30d9c002430d9cda0c346e653d59f2208f47e653cd86564c1616b930504c54f266e681991c294f0e33a86eea7834b3c11253bf833a066c7db930d21754eee41a8fb6a7670fe41ec53b18d1643529d7c46f0fb94ea6015814ca74f01bc0e680e0a737016c9cbc83b271b00c409a53878d821634379530fa78a4c3c75f819b201d4c3e9878efd033642b299ad3351e354e0e77e83c11f214d8e0e7814ca66b0f047e652b38cf61bba957c7691da94a9693d928f803e47ea909d38321a947ce3358650a2a70cac13187810f7e454a8c5c06f271946260da81ab2199460e19581b505ae4aca8bfc0df098545ce1b28004a2a70d9c8f182d527ae4e5a892c367225d43061af9138a11f1a2c8a45033852e07449ba470583a21c127e0c53f099a1eaa798c5ab09393c4e1b683c88103010c04042cb8cda0382002d335000a4494847915322e601a414380910596394c9cd816f02ea05740b490c1231240cc7e092e127ae3c4c16a850501ca47748c5850924fe06dc9479182859745cc89282cb047a43fc02892d723f64624080817321810b2e8b991250596038c79890c102ca03d47e09187009e47ca798c0e322a60a1c9098f30859744948a9828722e645fc78982cb218205cc0cd918923ea4b5c87f42cba24a0a1c165517f81f201340429213218205cc8bf521381f2013404292e11f8205b48bfc41b2311459695e87730f861982043c1cd00de021a798cf1301d6461c930917f008e106495280851f82014487f808184e20202165d1fd009e01447e090ff001706748fa4005a66a0014005806905020b2c8459157012209047988e4901de05bc0ba815d02d242ec8b4902b1f6e4b849eb8f0b05aa0c0417c8505007613fc284916b0d5245940db847925e61f7493f8715044a01fc0f283db07c243cc8b0805b0bda13bc901c37b07713cc68ab8241211602441408069240642ec07981ab02ca05cc0ac8fb722d240ac08b81cd029a141428482d522d6459423c92f324fe08940f28f30a4071da478591570482422c901902b24260b549eb8fb7033a4cdc9be90f2a4070a040b082db277e45a4798d2d721e53cbe3b48f0a8ef70c0417c86a88e0b0a9490142f18b9e194a165c00b266a024c0f482cb04de03a4797800b03d20a04165826f04be4c94074809300d24cd417881ab03364d8c979877b0072011c3828e5f232249848d1846d23360fec9334f2fa12a1c1612092ae8597002c99a8f2f1daa425412082cb0e0a03cc0b7817304c23cc2165c24125c23d8c0b482cb02da3cc6701908325ae4282797c09300160a040349335000a0bc407981ab274e3c6c120817302b205947978ebf1d52073408b814d0a0a0b542848f3123ba)))) (q (q (ReplayFast.packedGroup 6 0x25fe92081a4925f0e9427c4907853e1d2246fc37f07b11fce3f990ad142e1aec09590ad142e023c04986d70622237c497897f0f421e2c48389cb840609e24bfd2f112fd26de2f083bd903e20e21d9c3b300460ef23f9c7f3224a27ca4d3c0ff0165228e3d282cc8fe742b450b89a720be272c04a8091203e3ffc4f087f3136e1aec26a8583082e146c218842d07b11fce0488095011e0e3c22887f30eae228c2c181a303aa16e2892c3330df6287282fc4f3203e417a88fc4cf09e5444621a8416a1e7200c41185e10d2a138a86cc4cf09ed43461d584f6a19b1b2429250c98d920c22860c4cd09e942ee25e85bea16f133427950ad86661be450e50a5875617ca851d24925e1428640287b0a13f173c326509d8ae6156a82fc091012a1314267905ea137024404a8fff098e203c40284e4a10f174c2e88036a107133c2b3501fa03e204282fc55d13c1403e0e4818e940b19dc07047e98cee19d40ef80e0866728144f9858d1146417c80786f5210e420c3f487ad0665421e2dd835f0d19417e50289f30b1a20f43f89083107e1d5c048808f20be16ea841c095011e124c25b844f136d41d609981a4a0bf07540d150458f5a1d3a509c29d0e910cce0488093066e0ccc4bf4a05a08a02440498a05142619ac378833712fe0ccc80f87b2940b02440498a05107e1edc4bf892f20bb0b0419a4a058dfa285c829862d1409416e0f78266a0a702540499024a08b1ae437e8a16a07b216441c502b89061304070500f812a024c32b866b201d407e80f8906a04b1714320501f8126023c3c58279125e080c46f500f8c7e284a7ffc4c70ab93fce14e92e69fe301a43ea87d124fe4adc00782269faf025423b87dc9f9b025c07d80e09f6f007c1084f91a6c217f27b1c05901650d0e19583429e5f10f4220837908cd3ca602d82169e4f1c843e74eed87964d9403f4853838a04249b947d380ce214c3e981469dab17543264e899e6617e47944e87809a02ca73fc11f279516562ca8e4989aa159a2b0c1c7023e063a0c8c561032138f636086f09c07040c3ddc05323dd17de0e3814c882f13542c18566880304641e0c1bf031d0cb60758047089602b2040c18f0326049c2b3400b80a2106c0424005800a002c88f80811c920d9485d816f06c2455a040d08b0206020485d832d22ae05640b293bb20550cb69bd90f3020601b4048806925da49f47db91fb01123c2c0b3814f0092007c0299169205649ec2829161082e10148af8eed22ce0a34225922c81030c348b3808101d63cba186c10327c102068459167020601b4048806926fe47f4785835f003a00e402993bf0112457c8b0828d036a112c055871f0fba11a4200847122d645b40e28e7e80170014005808101da03c41b293b08103002c0028081061a380c83a806d01ce49f476a430d8102002c71e8005065a0c3407192ed1c2a039c94d8db2861b07a418680e327c10cb6040800b1c7a001419683c10f7617dc70a47bb81c620d22fbc0f51d090f069ee81e90ed20c32040c08107824c3470143c18bee02069ec8e3d050e00141e08e031ec642549bd808087834f6400580e31c7a00141e0835f0f760a1c860937b0ed24c14843911127a91eee1af8e6d21810f06002835f0016001471e83c101d64f6414390c126f63a1c3dd8efd047a4c12743ce3d27b21da48604e6d882e0222196c00b000a0cb40ea80f527ba4de4742432d80160cb470a876927b90cb619685f79c7a00141b3835f0bed0cb60058005065a002c71e8005078203ac1b3835f21824dec7369045207a407c11e8f269cdb1da475481530f77468c0758f1a8bef4c34860432d9c2a4de49ee400b9c7a0a1c0f48069012600140059173065a41d40b7816302e2055c84a8f6321423ffc99085052136428c0d785f7213e142484e847925e649fc99287c704c61eec19d8689214a17e433347bb850e216c34490a48bef05bc84a81631ec6055c7ff9321213606bc0b890a10a0a428c14381e900d2024c23785a925e61f74398927f264a1fd43b282631d12477419d857e865b45cc0028e3d00161a2c19645778bb64992196c32d1f2215dc143806901261eec2fb9321234e43248d18e87036211bc28487dd23361fd41f291f08bef3e4473685f68f770cb47c885770f764c842828e869f230a1c122816f21a13a1e864817123491eee19687bb02de39b60ab835b20791eee807815d0bef0d6c864432d8aee0a1c0f48069012646243dd8e6d0282073c74391bb219a46fc0b7817108de16a48de92f30fba1cc493f93250fea1d94131832d1d12477495e86b705ca1ea4284857b236a154c2fb884e9d1301f42514e8783d201a496c8e8702e23a242848eed9dda11bc23c91c69ddb475423691ca9d13474c23791d69cdb46240f480691f224b6473681570d0e3a2230cc6130c321aa2736c1e9050e0cac13187810f7e3cb480747bba3120a1c0f48069012639b408b814d05aa3bb43dd91bb219a46fc0b8846f0b5246f43ee85090fea4ccc8da4eeda312141428a8eed25b243340b891bc9ddb484c0b891d308da4722736d189050e07a403480931f220cac96c8eed1cda04540ab82df24ea4ac486c4eed9f2246247764f91a19a055c8224eed850e07a4034832b25b2098c3c087bf23c60b7c807905902e211b482d850120a515de03481e9050e15da743d0d508de) (q (ReplayFast.packedGroup 6 0x95c84449c781a2025c0168099014e42424d9c6f901a2025c0168099138e27647b989791366270c0538185212308c47ad4ffd896216fa452c1771133227c37c88af1ee625e444888991ffa3d744524ffd813a026c12b842126ca455a465c31b1195234e04e80970136029c7858f0708420c6c4694f5b9d9a3acc16d8ec691ef06144b38f5d13d51eae04d809904ae4de4844440d91de05dc20687ab063622ca3d5c87f0dfa1eac47b48f99ee23d6c0cd8ea091ef1bf448188f90df2243c47b818512f223f247bc09d012e00bc00e80991d9a425422484472122425c25e83b48f573dcc481440d91de05dc9d4888511fa027404b8099063a21fc0c28ecd212a3ff426693330a7a13c484c853b02be23dc6ff87ab081a23e42239096a66721fc06780c50132240c0f081d720d93b9e32b86f092e325c4773832b26654fde2a484f0a7eb178c9f9c8270f414fbe15f812d059d4fb615f82cea7d7029c2108efca7d314f485b53c788ee1cca9d6c7c725e54d867b4819b1d314cce04b8099278e3b9a87cc19f1ff53c46138826d1e2126d6448818513693be677c826f21f105de0bb8328a6034c04101820911b94c0645c820512593dce04e80971eb312dc2314ee1840a4e0a4f1c89913c63b2e12b897092f3027404c85870ad525c604d8f5912e2066c0ce8f6c92e33d6404b809b1d3a0664770496d812e026c04c8185014e4f34765826d1d91259e99988a49247131c272885f9012217c36749198b8a095c31e49158a5a491a446c541216d05de0bb802b003a04d401682c92752034c0178541099a1aec86093010a41221604e8099279105de015801d026a03148fd83112752025c04d8099110a05dc49f8889122a252c16082cf0f461d54404888d12324fd404e84c7129a105c9f489509233222406780c5013a07540f081a1030a105c4a6488da7d64fcc1ae8f42910b2214097812d124522164428131112905de0bb802b003a04d4068802d04624ea406780c5013a25b444a888d03c2105c9d6488d919e031400e91fb012e02649f9896702b6055c0eb8dd10a8a271a0bbc02b003a04d4068802d046203148fd83112752033c04d809912322234442887905860b3c3cd87a30f4e20240bb896712e236fc6db82df02b6371c2728353098e4c8444c49718586055c0b893eb05ca1a4427249679ed636ec79b82df04863dcc1ad8f6e82ef0b0c1888885059e1e8c38788790056007409a80c523f6033c04d809903aa0d740f0817700fa223c2a693ef27d92466015801d026a03440168231018a47ec18893a926c2246446182bf059e1e8c387880912f225c40ea836706ba05dc03e89670a9a4fbc79d82431e7d4fbe9f7815f05be3ea20bbc1771b8e0b7c6df4971813a025c04c93f3082e25c426393f589ca056c0af8dba92f3033c062897903c214b40eb817d1efa01f42a38966a6c300ac00e8135018a47ec9d480cf012e026498793ad03c24fcc9b0854727ea06146dc81571ea54fd646989dd1332075c03e8dbaa6c34d840c289dd0a5a075c7be5361813236e40af9360a7e73cd4749819b1e6d4eb69d480d1005a08c4062801d23f6034c0178545275a4e1c95d858d06ba148c2de860927e30ffc1ec53ada7520344067809b01320d4c9d693eda7d63d0a9d6c09927de0b7c9f693aca7df371c0af8fd8a7db06147ab53eb9e7a0cac79a53e98a5a075c36a8f7ca7cb108432053e1898e14b409893dd89ca4f6616793d58f4a202a9e6c09701360264762907d04de41fa9e4c4cf0ad94f1e9df82df1e6a3fec0cf8eb2a753033c9d453c58ae21bca300c6010d514efe04b809920d23d5c0cf8ec6a777095c19a863d276720cc3d953b1904e1782835c20513e53d6604b809b01323b24835819f1eb14eb64f5833b12994e0e2e285e2a66706144f15321813a0264976c4d50b2e15ba7aec09d013647ca773c09701323b9c7ae506fa6424ccc48a4ee7a5da3dcc0ce8ee69ebb3d748375361812e02649b08f66a6ff025c04c906d1d9a067c7ad5379863623629b2c31b10f14d8683c819f1db14cd62c685b8a6670c8445f5321862e0c6c45c53138dfa227a987c09d01324e82985c6f912c51b5e35d86d69daf067c0cc8ed6a60b19ac3464f5d9eba067c76752ed8332066c7514ef1833a3bc2973c29b03ea08ca958c29524f94abe5a28b3907222ca2954c1fb03fa1aa2945c09304fe4bca93ec1ed046549d6239837107a24d6421446ff80d2079437f526586ee4eca90ac47706e217e41e852138bf20f3a8fec7f3088147d604a84750fb947be14681bd256d475e07480f31b4547562d1857ea3a718dc13351cb820e47260e180e0a38f041c8dfc1c501c146f61498748a30701bc8c151bb8b8a179a8dac447088a3a928d2c80510714636756815f1d2546260a8816b206d460e0398522a2e7123c377516d821203ec755516b85020a147d651698a020e0c377861307b1459e2aa8422a2c3016c09d515f8c3a08e28a9d2970e4a02aa8a6c6390cc5452e04d829d01c1450e3279218a273044408a8e94a24b017c01b50ad84fe0abc9549312a0bf09fc0f3826d04bd407e13992ab0159287606f80cd0466008404248df890e237a50bcf4d1e9e14047a349f38b86178a4f0c81b10411fce26a8568827f04640c74139827e007c09c4333a15a285c1998a1d0df627cc31985450fe5) (ReplayFast.packedGroup 6 0x38329dfc06f00da15049bc86d527524eb69c893ad277e37149e6c1591b6d4efe037806d02ca053c6f153ad80de4e440368dd91b76054c70653a9804a006c09b5391a72205bc0ab81631e814e469c88f7102ba3cda9c8c15102d240223b7c76f04554dfe0b48151207d4de606a80c703c14d960a881571efd386e037806d1be2386c0a78dd2a087399482181511fa54d760ab81631e954d369ea92f0a667378c706814f1b8943de121823f21ed4c2e4a08221134949de93b8315063222d293bc8bb063e244292cc07300da39741219170a473006c0138216a34301c403783490609455e20d8088a23347ec0108230a2270a0493c51098e02089a881c36d07be0f2287cc1e521c70a3c113509989e204ea84ac49d14074d743fc404d809a280a848c05324ed41be24783d8a03b0a849a64fb188b23d6e1bc84389ea71b0c3784f35850a03a495b4f25823a133c09b4f09a4aa08c23f2c4250cc21f1c3f24ecf8aaa0632760c1b3022a051a75ec06703764bca759c3870d512ab6143822a8b2b10b42ca4a0381f202124fbd3ad0cc1278e1d8805b0be527760ef84b90b7527662458645070e10ea44cc58d25764e1c29e93e9266a22642db93d705f2133428d84f107ea184c35449c782fe26e620f856a902320cc40849b79e5e118a4dac81d0f35247e3d288610d9d224e449812d02622ab2449ca63025e306a440c91f110204c4449491f825e04b448f49b380e208cc01680e093030b0c0c2923892fb19c44b8c6bf0ddd25a626689678d921aa24b1c04f24cd255e1c9894d8b8a17824a5c6910d264f724a2c6c306921bca4a1c4d50ace237c292493f8722178248ec4cf0b6616d42b48401223d241e34a84e491fb0e4c87948f78b9e0bc4483864c91e710d423248ef8d92146a452c5c5136e18ea451c5c51042207431d4895803e4e42448c059017122268cc8e6707c24682438ce3722560f84896484da23644bc31c91368f57171422fc5e302ef228c415413d82ee04f422f898b11e624fc9d480d1018a025c00e802d0462230c18d87ab043e08844c0884d0c4625f410a82051c4a3bdc072901b0132420404e9109130221c449f80d1019e023416f910306a606cc36c8671278e443a3d5c8f3013a025c00e809b005a446c781912f04de09c489090e10d1608542f88461226244ac222896888bf04f4479893f02ee007401688890c4e2604316897d042a230c10282210632438209ec17708be103409e42d9813a025c231413d88be1eac09e8177121a22ac7b993a901a2033c04e8097013600b404c89bf014e224412b8a2105e222544f481851eb63b34759823905b2175476786550cf20d4a44aca0d137e03440678097005e0074442897913a60eec1a98a29072a0cec7924891a75203440678097013602647838ec91d72061416c89e91e1225e41a9445f827a027404b809b08be2434448888513d222544df88a51442095c2108f0b014e22aa452c13d08be05dc3d58891112a22144f4890d115626fc9d480d1019e025c04c80a7030a3acc76682d91eba0d4c7674895910a27a4486809d012e007404d802d112a28841788651141a118c34488ab127208640c28209279922564868257110a27a4486809d012e007404d802d013211941d588ab127208645068185041241f2448c13d08be22443d58177013a025c23184b31129228619b889f8d7e496244ac90d01a2027404d802d0d161a143288a2104ae08c4062801d013623a404288950c462864110911b22320934719489591d226b44e9890d005e007404d802d141a0ee44524891a75205dc09e87ab08be2254444862f11d226fc4e9890d005e00740168a0d077608541ca8205112122564df89d313fa034c06880c5005e007401689ad076a130c1188499071e44fc82782db23252246882901d05b6438a447c2050bd1117e0bb91d902ee034c06288ef113e1b5c469888f08be130a447c891111e225443f802f003a00b431688a10772085443c8393040a444a448c88f013a025c017801d0932224431683b908c123be0bb88890f564ea406880cf018a00ac00e930f03c204dc47b8971030a0d4c7ae88ee91ef026404b8f5b277e4dfc16d90f91e6923be06780c50056007447e91d903c204dc4f148d38a8e1b5a465c8cb1d82111475e48cb888e112482748bf86e24a22444c0d1005a08c222fc09d012e222420a840f08bd222604e8097005e007431683b908c91eae09e817712c21eac4a88889129a22144a588ef005e007404d802d0df6258c7ae895d0c5a18cc12b895712860ee445f88a5842a0e4c10290f0911322244a880cf018a00ac00e8099030a47644a581e1026e075c0978f528f5704f44b08177081b151436b413d881a1bf409e888912a21eac4a6897926151eae0c280970136026437c89631eba257412b8ec9014e3dcc4a2413d82ee103437e87ab02792266266858d0d82147a3d5c899110a1be43d588a514063d744fb48a58df2025c04c8f73114a029c47b906f1d9922964dc8f5d13811eae04d809904ae234c3d588a5062e42247b989b4914b3dcc48e47ab93ba06143d5413da75205dc20686fd0056007404d88a50df226cc4658a031eba27dc12b813d125204cc18b8fb0919705dc9d4809d082e1be47b988cb13d627040c289c691973d7446589c712ce095c46948cb813602644da88cb1372))) (q (ReplayFast.packedGroup 6 0x3d423688bb1b72218c1aa8dc685bb01b46e880711b7e01bc6db8dc507b6018c43a89f90e1a373c4a9846d06ea3de416e8dd505c217d43438dc300da01c46df88d50c6a08ec2f88dbc85c321d417089f09ef301b407a80f71b760d9c6e1437580de01b46db81b9035a371c1ae8dba85c301b41b980711b7e01bc6db806305ba0b846ea82bd0c010dce03680711b7e0a3c1408dd50d0e370a170d2b70fa20f4400a837506e64a841708f6c85bb17e414792b70fa20f4400a837506e64a8417082dd1edb1b3c34d88549ea316c42d98dd107c6373a484c06d0b42125c48486310a6e500c6e78dd10e1b0f6c06c80c7098601b40388dbf00de36dc0398dcb00c6153c266937909ee36ec22a845b035a37346ce809508e6039c34586851b8637548b5870d24293cf6022922c9d231a8c34e85209d1f0a0403192f324fe050c1124909a806242241dc0271075242624b8631121201c40398fa31fd21a2c7df82431d1d242624b83db07c21f947ef89091d2248e47c94e9180e23e9c11f8e90921301c47d386310be23e4c11f8e8e8fcb036406384c30d0a24240388fa11fca17e4147847b0886035c0138f3d1fba0dc43f286370c72099c7d94f3d80e23e843458fbd048603bc7f2828f0886035c01384571d4a09947d9826f257a1dc4422490988861a2c22a845b12124de479e4f499d2e06b4749490980e23e7474d80711f5a3e9406b802704ca19447cd826f0c72242279ec06f1e7a3d440ab8f809e7b01bc79e8f7902ae3d2279ec5f9051e11ec06b806f004e0dc43f286370c72099c79e81571ed93bae1f091929da700a400d93489d2318c4747c6fd11c939f60398071225a1a2c92c4e7b81aa04fa700c5f10429285e50b9073033a3baa50bc19f03323b4a24bc49b07d60fbc24b83db0c6201cc0378a1726f2434c99c904b02ae433a50bc49b07de125c0378a1726f2256250bc16302ae285a4acc07300de40340a88f768da7133486845ad886a193224dc073092e01b406a80c70b5a0784709449787ba0f9424b849b0c62036406a806d004a1b4c73d89591d1e167c73e925b1c0139f636c806d00de379c0388e3900c602440d988631cd21bb473e828f26853a3e267940309ed256603683dd07ca0f8c73c83db0a9d21ce1b884228da70f6c31888730a9e1b4a45dc0d5004a496a369c02900360f6c43983b90be2188c1f283e3092e126c318807100de01b47478def1c82398c71786d327f21b241aa8e7105be256445d8e9104761a1c72b46d380da01c472086d325021bb474886fd14294a06038806d1c8207940378def00c639c437881b905be0a343438e57047621bc940487387c621cc74789c927fd500e012801b02691b4e038806d1c8201bc6f786c30dce1afc3758e910da639c24e4c6c113914ffe06c80d5004a006ca01859e90e713bc43983e50c62397e06a80c700da009400d83630162063c72f8df59b4236ec6ce819b1b7136866d08da3033a37d26d0c19f0332368272fc6fd114d37fe10485e890e70f741f284970932126c06a80c700e201bc0368063004a006c71b8de31cb613bc6e2887327fe02c40c78dab1bfe010c0ce80ab03664ae2439c06d011e02544398dab08b2397a9ffc28f0502399c3438e4ca77f462472e53ad802e001c77651d18b8617828c4c3e507d6463a318d3bf0c61448e9bc8910a17301bc0368e5b02a6379a4a9c07312a6415e1f283eb1fb5254e039806d128f372c1ee8dc8922301bc03693ac828705140a19288919b1c543e683c88da70b7c4ac46318c5a233431886d300e2006c01386d7042e244485c90eb06ce09248934911847e090ca0483672201233682b8946916b04c42744631a0ae1b4c36b86bb00da009400d8631116a272409d88cd02623742318d24d00e201b4720806f1bde006c0138631042e38bc11d8e5706b639c416f8911040e254a82bc06d0da6462403983db0dae1aec82b8e8307ba39e4014801b0c5a503282bd24d00e601c403783e521a6415c8a3835d237201f416f88ba9d1f01cc0368e8f07ca4742869c07300de0f9482b815721a5251e31988c48da7251c36986d6928f49349ff9411128d439687282492245504635d89c8a58f4b1c166530b840e05da318c6250c624c2aa07c23b047e395a0bbc17713e53a46039806d1d2217e4741540d93920ee29fcc0d901aa01cc03793f90b3d502e3458e0aa81301bc03690211c5e055c8575407848605ac7c354059bc205546e150b980e201bc0368e41204e055c85c51898d764efc038806f00da009400d918927fe390481381511f52272409d53ff804a006c4e4813b27fb01c4037806d27fa37740b58f3aa7fb01c4036815f02aa36fa9fdc2bf040e170c4f986b7250546269df86bb27f60c9c8c48947139301cc03784cd0a41251e4a3862b139214c4296899c9393271429b8994928f4ff49ff852d139208844a353ff929e08844f853fd91aa14b44665189a7f64ff49df806d23123a2c037806d1bde036406a8073004a006c35d8521099a135409d859f1ba2053c70c835d0d0a48fa8c4d3fb277e4ffc8c45403826a447a8c4c07300de009400d86bb0a42133409d8f4d00de058c80983672312090ca00c8b5026223329ffc0d5018e01cc0378025003605440ab86bb0a42133409d81e11ef94ff69df9182a7f74efc36b53f989aa1482706cdd902c2) (q (ReplayFast.packedGroup 6 0x382c79ed2391c0e0794140823b06ea3cf4391814527813f0e24984629f63158c92d4e3380e201b403187df0e06109431b8fb11c6607a40f38e1e9c6701c40368e3303ca38827d8c0d7004e099a7a3c2110be53d16047809301ae01b40138f4f04ca369a76cc08f012a3c12769c19f03323b6272fc07702a2397a73dc06f00e6148c06c80d5223e27242cf4e5f80ee055472f4953a16e18c44a985290a5e27e2732c69f0d4e0c3a72fc0770fca01b40a783631c311f9603b806d0fca397c0a881551cc5397e3f2837300de01b46f183e720811f9603b812b122201b41b9806f0fca378c1f2918f26fd1f9603b81510fca01b403b812b12220dcc85c83dd231e39823f2ce5f00da01dc0a8812b1222463c730870d1c4a0dcc23680711c6e16c47328f4f037636ac1b28e4d04761f9272fc0770256448a44dd1ab234e18e48ae437380ee01cc03783731136054481d4e13818e006c0594db580364cfa4acc2730151226e1b180771b6a0dcc0958958892f125c0cf889a9c2308fc87e4db586e6058c03b44978b52125a4e2c19f01ce02aa4a9c9c50a6a273a468c0d5004a063a1b9c06d00e601dc0378de91cba053c1b18e1285bb1a8c27b40779ff201dc1b982dd07b61b54a0188898a9e0b8626684f685bb2344170807705ba01cc038806f00da018c72e8e371bc6396c23c81bb06da1a1434588891c9a17e41e887d71cf6397a468c07705c2254a41dc07300da384470b83dd1c251f960478063050203a46da927286e70b8403b8ff905ba234403687e500da254c2da940b00da254c2da8dbb0ae220ec7a78db506e5254ea0189529cf7023c14080e90e69397e7a78daa91a30b747fc807705c223426eac06f00da379c4d3c3dd1bd9254e03689531b9d234646889058036009c10848d18ae207542dd801b11a223ee25b89a691a307542dd88d10d1601b4a018dc291a301b46da83730fcb500c6e443739cf614f42f988fb07262412170c2e11ff20dcc46885b50fca01cc6ea48d185c2234403993791bab500c7bb48d185c21f96039806f2806055c7a3437386e60fac170807328063fa222dc6c50a490dd613980ac86e701dc170807328063f6a170c3e507c201dc7fc83db280601bc7ef8f450fca16d40ab8f7480ef006c1ed802900ee3fe446886d5076a13ac16e857100e601bc29286c9065101de7fc82e100ed088e037806d036206ec6ec407786e6088c0368077096e373a03bcff911a20b741ba8373044637540dd847900e20d8472f8ed308b611647d38fc31fde02541b880769da73aac2da8e7d82ae3a5a72fc4431baa06ec1b084b71cbe3f0a6eac44300de3d2c22d85b51d263cdc0d88dd50d163cfa6eac06f00da36dc072803b00e23cec031801b004e090c79e8e011e71088e1b982dd06ea11e446883db071601c40378dd50fca3d2c7d381bb1cfa3aac22c8fef06e20d847e1809500ef0a0412180ef00c64adc03b87d11d1e0f440098223254139f61ed838b0fca110c72f83611f85397e072803b00e23e9c031801b004e090c79e8e011f253756036847900de373c6db8e5f08aa116c0dd8dcd1b3a01b40388dbf00c61a143458dd51b8648543e88f349cbf023c04a8d9d08b237321b9c37507ca234416e844308f2397c036837300de36dc0dd80d900c60d8c6dd80f509421fd440b91f50fba15ec6e6808f0aa23ec46ce4e5f9ff223441ba83e50daa397a1bac8d11cfa01cc0368dcb00de3d1c1b183749cfb0b847fc4e7b80e601bc351869d0a4923461ed82dd00e600a400d90cf22d60ed422a8ed31f9639ec0398e7d233615c4849856b0aaa2342869c80b0f4a0b4a769c06d1ff23b4c1708dc49da73b4c8b593a89da7433c1ed8029003645ac1da845b08860b74038806f00c63d047cf8ea1037600ec0728ed31f1208fc79e90d2a2d7433c7fc84ef22d63dc48c7c5b526f145ae0378f4100da055c6e250d38d163eea867cff900e601b486784ef21a337147e583e51f9d433e7fc90cf05c23f3a867d0cf00da0f949d48dc4a19f3fe403982e11f9541ce35386a10a4940368068e5d07da463a806c3e707be396a7fcc2dd0ae2460a7f2c3630b713efe1f28ff49f5b07a493c4f9b84123e061698f79a7e617a27a8c28725793cf614081e504e63cf27a7c0c7003602c279ed287015a0f143918e85a59e089a6dcc23b222536d606b806d004e09946da8da504da369a6dac26f04e63882484ce85089236d243ac64904cd0b8627793a885bb500c17082dd00e601b46e5890910e90b8616e807300da372c1708fe907de3fac7f6806f1e8e16c41bac1571eed0b86036807305ba372c7f6806f1e8e0b842d7815f1fd50b8648482dd00da01cc6e580711f461a2c6dc8fbe85bb0b741f0890907b60b843f283749b73090c46a437587c20f941ba8fde90eb01f446a437586ea3e4c386c5f124710dd60388fa7047e2352170c2dd07ce0f9403782e11ff23fdc7a785b526c90b8603782e11fea16c49ae8f7a85c301bc2d785b31e9a055c7be42dd80da374c16e86310a8a37441f183df06e6373c1708dc885bb01b46e9890900da0b741f183df1b9e37241b982e10a7627e2170c06d07b6018c014801b0b064fa47a891e11da60ed46dd8dcd1b7a110c22d88bb012a11cc6ce8f3d1b710b7603680711b7e01bc6db8dc51ba213ec28182dd0b063d442d78dbb1b9e) (ReplayFast.packedGroup 6 0x4b621e1c0f307853c4608080889df33c4477c4f35811e3cd2872c0f70569438e03491eea19f11bc8ea47d383761f4a1a1c289068542e607492a6a12711c4915507981e2488a832c0ef24350dd60228374a0c7091487b4ecf836e3b3a830c47b242541460759398a0930a5c8e5425d8512097280fc0f523e14076079938090d311dc434486788e6219a432c1bd10c9216e145885a9be707dc6f9501580be22b2211c46b08451d8e0e58762a023072c7d84e7ba7d239ea4e2c043138922663608898a017073480e50058546457a2fbc11f0bed3fee08192a49ff3040c425484581ca21121b9c60506e53f0e2a094108323072c0c8472d85361cb27a7c43d0876133c1bc84f69e8b3bc44bd4f3d8bf2368a778c09101264172769c0cb019a099c01a843a9ca7394c715824321fd394e11d823f1ca53b0e10482789d6b15242db4e8f83da08c2743c53f09e1397e32b8e3386923d4a70dc3371ea5385e14a82369c2b0814709c25113e6384641187749c1f045c00f8033216e0ee26f9c2e9046937c60f682349bd71f746eac011079136e60778da29b6b03fc05b4da3a75a44226cfc49103a21bb42cf4aad83d22ab2593c6c109aa165c28d4a638b2e1fca526ced31de241e20b6c16d1b6d25666008cef02662a524a9c39507262c9a47dcd57072a34e245dc0f91d0d22b62f881ef0429229e26785689103072c09f442386de1114211483b8c1241ba3c1c1f50f051f9687282431c211dc608091568ec712242b1859e8e1b047c93d470b8bb210cc32647038e061c2c521820714991c2e101820514c51c0e5158a39041228b224bc11705d605321b9c69d0d464954111c2950465082e02c80b081b337440ae8f4c81ab0fa4225804701d611b41b691030f9e1f443b087f9073214b424e4077812204540d9928880c7040c8ab40498bf2438a013c0d9018e01c403783db00ee0dcc024802700c60f9c01e83e107ca409c82890611b6a1a2c761903701ca090c06a84c30d0a110c83285f90e1a40841ba877121f10356037802700920dcc03b87e500c60f9c1f2906101aa418c2d980d782c6404a06ac5711fc9018e037806d025637bc1f18ded12a6460c037806d1bde16cc025c1671bb1009e06a804906e601dc1ed80d9018e01bc0369379004e0e2c1f0804b1baa130c3428df308f63d3c036806f00e237743458de10502376407984431076018c6cf8465033e48b44408dd7044622ec2b18df0804f03549bc806f00da01241b9807707b6036406b80c700e2018c013820b1bba376441d8de7092e37b42618db5088611546cf8deb008611cc1b889c50e3e1f1421184250aa218dc45d8dd7245a0a1c1338dde892f01b4024806f092e3d3c6cf4497892e01da105d37900de04ac1f2820b0e050f0e0cf8958841700f403783db01b2031c03884c3231e110c1058db502c6401475a868b0e1a03948039003049209cc1408762841701bc8c781632015035602487e506e601dc1e188a70b5e16d4037820b01aa06bc0d883552091035603780d5004a40540db818f1ff5082e1f0803d0b5e16d4037807100c6058c8059005202a36d434584791d6a401c04780e504860a0498c87210e161c3480181e504e62564096820a914f01bc03680491e9e3d146cf806f00da01241e183730b6a16bc6f8822308f2376403b804301ce067c440c06d00de01c46ee80630d16378414093190e4225644828dda9077035c037806d004e024c1328dde8787012441d806f00da0dcc1e188810e1a376a440c06f009201b441d87e500ee0d846f080711bba04ac11d93e9280120ee1b9804900de1f9403b812b07ca0d8c381d35d20210f0e0378dd507c20f94827404980ee05440248e5f00ee04443f28373025601b400d814f0e0620ec2da868b1c1623ec03685b5078520ee03b87e50092053c1b1883a8787368c8eb83c28e0704ac1ed86d51111012603b814f0091126e2c6897c80931f941b18e5f0fca01241b9849b00ed1bfe26384e289371b541ed811102560364063807100da018c0a88e091c2e36d43458da31c16010c8eb83c30a9e130c22183ab1e790f0e03680711c120a0404785af1c3606ec23c92a105be0d54707404980ee053c024420d83ca36e2024c37307ca0f6c72f80770fca04ac036820d07864de46d186d506c2153c7058e13088611643698e15012a0dc402492391c0d01261b983e500da01c470480f708da01dc088804903ca08ec37f8e8f0fea06ec24d84a0878708341b987e500ee0d8c1f280c700da006c6d180b307ca01b41e180490e1a381a1e1c06d07ca368c22c8e1506e2025422180711c120d84705828101ee11b40888063078617c470381e504761c0c0a1876b04490f0e04a806d06c2382c07b85a109421fdc91c8e32841b0dcc03b81110fca04ac021888107864fa41ed80290036083404f8fc2878701dc1b987e5110203ac02183e500e201b445383c308860eac9bc8e0906c248e47058e07050208ec80f4763a5560dd21e1c3db114e00a403b83730fca010c088801b041b0edc2ef808f07ca01c403693791c1217c41b08e071c160794140823b04e608343b192930dfe0f0c11348a78fca0d8c72f807706e61f94440854b005203647fc843906e60f940368077013e124c2dd85630b0e368445386f911593fe61f2806d00e2382444080eb0086018c22183ab06c2))))) (q (q (q (ReplayFast.packedGroup 6 0x36346868d50aa7f32f49748c22aa7b1a9c183549fa93e31ea6c6cd211abe14a46c64d0d8a5e14ac686553ba08e05447385539a242418c726553782964332a9ac11b023a1aa2a99c2c7060d54c616082bf18a554be0908520a1ef07a487b552d96be08846c2552b8b1e052c2924029803600a4036807307761072a94c4b70b7d10ae2318f2f08564812a93c5330a762e72a92c5330a7633ca827c2bf0412412e7bc82cc9bcf413c6f383e520955406a808c9eaa4714849b1851aaa434c3420e54f3871653caa8fcbd10412310aa8ec209040e2bb2a8dc5c50c7526ae01389aaaa330afca6f551790ae1b3aa87c3952a1d54562a18ffc89434c242505513857e4f72a70d4e104f554463ef87f6aa1f0e4c673550d8722223a25cc5910de912a625c84a901c1360637c8d80aa17172431e5479a8f20c745f255098d325242a79d4f30599505637e8c46a3770824a0a91baaa0f18ec408c8110ab53db63588f6caa0b0e7c27b535b80be4d6aa58c571296153a640f879f05a60b34095869729d213daa81c53f216d54061898b6ea9ff0aa413a54fda6121272a54d23b295153ee3e2871ea9f3166c37754f781ee0a149394f6d857e0c5c7b652c7857e0c5c96354f5a7aa139aa5cd4b90f3551261049448a7bb04c429893dca95752ac22954f3a7e646ea389c713104153c603e8252a9df1cc43b2857aa677027499d54ed82620b3aa3bc20728ed5126a248b80a9d7054481b54e98716179aa73c5c50c79539613c93cf05a5538e1048279270653863c6882aa9bf08243d554dd86322f6aa6dc2211c2953669278740896b08842fe44a7894e12d2a6bcfff29ab204431d53e1857e0c549f054d3884211323edc20928750fce41487db07e553461ca86ff25574aac2f454cf9ad21be4a3f54cd857e131c9ee54cb82624f62a64c53719e9531e06e84c2a98b195c2b8942ea9870a7c71e54c18cae0cdc91f54bf89ae4e02a5ec489087952ee26b86a8a97348ec2ac5455857e080ca2a54b78ae218ec32b942e9353009c4d454b588425092a59c489087552c632b86ee922b04c448a54af8c46361aa56c4c7084214a41c7849909c61134a55c7ef100d52a62638558a94f008401a83b49003108440054a584aa027c13c54a38d621abc63b54a18a5a14c46854d519aa214d467b549f991a14a4634549d857e1ac417151e7a7ae479a884d109180e30dc2948c20a2135274884853517f552765ff852f1831526e63a852f18c1246e013891a99331ab435886af1931526621e94978912122ca175495899a4e02a49c5d303fd4dfe19b86f2a34f4dfc232519786f210ea790d1a7232e1124790549184060b32a47c4cd0a8213c2a46c1f30421522e1bc843ea9131e1c42b54878dfa30d2a42c1d70341520e0539234a8530824a1454818d2e0b42a3fcd670df635e2a3ec033004604d22ebc6c70bae1aa2a3dc07d02f951d6351869f28e951e618b8321161d51de1048ae4a8eb08bc3105235857e04b418a9235034951ce37c8a6aa8e301741db546f8d5a1abc69d546d8d8a1aa2a35d3f505a551a641c88250bf9519e267946580be016c27b54639a922ec48358b42a3df47bc1335461a83210faa2fc65728bb0aa43464801871e2002a2dc2310c41516637e8d80a8af04c427251ef8ba647baa2ac3130599514e69094518df6342aa04d15f2811513623f944ca89f017c1dc540b872a43ca972d2e50df2502aa26c4b70879512e18b8176a7b34f64274540da81a20a2a24c20715dd511e35e8327060d51161ca85e0a887029c53454418f42209c4f9543f857e1adc34d543d8d5e2f9a4cac027132950ee15f82cca87314bc2958a9291df13544774ac9a2d22b22a1bc5c527e950d625b85ba8e8b202c3a2817ca867027c2335431896e16daa17c6b90ddd50b602b80b89d670e14759542b97b21bec5e45429840e2b9aa13c6270c66343aa0cc03500465062a12c5c90cb218eaa11c0a708a1457e37e915ea8431be461f541f8df22b5a8b4c6fd22d134c669886fb1a8135fe6c986fb1afd507661f86fb1861506e3f88450a8330e1c1bc8f46a82f17cc31783b48167015c059433d85c60cf49f65415a7e60b42a09c82910561e9440482d128231a64273540d901213a28b5d16b0df61bf46af540b8df63622564cad90df62b22a04cc4b0df630daa00c43b245711fc91553ff840e27ca9fcc6c30de5241e4048906a7830dfc243843aa7531a143775045a08a3bc29ccc45508fe13c426884cf08814e0636086a898ab4bc416782bf18a92c4e18b832116254dfe220847f08cd4de620085b8a6cb0e9409a84f6a6bb07549295349820a02129a1c023042d12d625a80e0a673135c01b52d9870e110295ec23d0bf94aae4048828a54b122c14f92a4a54f20442ae52a584ce00d42204197838e065a943c8572503493c40182cf0d32139293dc6b9278520062638fff1002138a92cc4d902924332924c0f7252148e63cf880ea45b12ac915c48b0d19488e37d86fd19b1486e82e9213a4924ba28f8c5c90cb2190a8f7c1ef0be5475e18b93eca3ab14a42958d12a39714a42958d1ca35748cc16950d3a1a613a28cdc0db031d463e35c86f2a2d7353c37c8d50a2d31be4565515f8df230e24ffc9ff0df227e28aec29f0d19448e35686b117d94426294852b180d42560789094a1fb141c8b450f7836a) (q (ReplayFast.packedGroup 6 0x1c94060875d03b500061ed805d01ce220409a8dd7006200cc0d581db0eb61d7c3ac87210f2e4e4cb228001055e40b2af1d63f02ae4e5e0ad8e568003099413595e304fa0a7c000909f0156110c1db502da72e05c40ab902cac8b01f47db96439c5e056c6ed539784323882820c17102de055c8204e2b80ba4e5a17ac23704660bd492a4001811e000401d87dd1c5211cc715564180621df2b1fd0371bc20f9c818563d881616fab1dd535026958e69f49637822e58d602e8134ac674aa4132563189123d6ab17c15b1b6d58b60fa93689c0b38149f442af84de09fc157562b86fa0eda702c41103aa13bc2dc805d1c0908662f88218ac534aa43be50018c0a1aa2702c881033604d408b8dd79c0a05c40ad8dd69c0b38140ab9000ac4f11fc8cb433185860cc2ad8c1cb031d4f360b293cca3434684ad88dc2a79b07549c893cd2665589617e82f306d110460ea8053082204142df854924cd588e238847b1e5517be2f78218a4e30a1493890e4a15b079c13690ac84c33a7c74c82611d3958860a781591d41587e049827f2c3b09b4939441183aa1042930c27f056910460299261010a10442df47cb8f961ca2736c1051cd9586e53b8a3704422b12b0cc1f5053608c297ac11725ea0532b0bd5f1046e048c06d814cac2b013c09d56139fe20f2cb08c011002e49e2b07c4cd0a3d3cc61f18f30ac1b0de4a59560b88fa199ab04c4350ad9581e1518236ac0b04cc9f6449581de125403f560388d6127a10cc05f0431580625e8eb48e8b1d1427455ff8d821bbc2cb95fd891210e2afdd22b0cda1932afcc34706d157de26c8520abeb017c7864e498b2e392291ed23d0ab136e61408db8abe703dc24f472f80ca1cbaaf8d255046957be3089264abdb11b48815373820a01b40e89372abd7026c14d80e0abd311cc1b883c883fb09a413281fd0c99404608f9010a78b06ec0a351a182c6055c79f50218b9e193a4ffc66b0c9d27e60ab902093e30cdc9e249ed81de01fa4cec649087525d6360807300de13542cb8524929f1a9434e830a924f0b0434d48ff93c217fa46ac8d511fe27e48d080270c66267247fc6cb11fe253c4ff48ff924e27c4013899d0c5e27b447f906b10561e944ba55e58cd6427a493d5e50642249a8d0c31f124d25d64ba89272abe23fa4a7c311063646844a755e785ba17caaf2c0270c522672797d44d1e5d187630e95448787010c1e150e5850a43921a1c1b506854a9632492a486eb03a41ba414380ce050a9e3c095278d501e11f9406a56b17e490a92b50451578e3a4958f04320a7c84f55e18bf24ab402455d7923e4bc23f4c7e92bae577e2c685baabbb0174aedd225026d576609692f0abaf1a1495d46818d7e1a0437855d582664bc2ae8d2310d194b7e2c985ba92bb042496f495ba4a648cc97847e9aba225744ad87e90de64f0cae947e98b2257444ae895b0fd21bc4ae9c1df2b8d1fa62c9895d12b61fa2ae8c35903ba077c4ae895b2ba216442d986e701c20ae434655d183ba077c4ae895b0dea281633a8a04ab9f19dc37a55cd885a159aae5c59127854906263812f09ca490492955c98532471aae3c34d06960382ae2c5870b75570e06c8fd11cc6054482055c186460c9457b55bf8c9e1cb431055bd812e027423255bb829256e629095b7aaae147aadac149061556ce34f86a1025156c60b1814f1bc156be29c853b134156b630d86a8ab57131c273549f8ae216e2a4dd49b293d56a60df925aab4f017409d55a58ba63d32ad1c4d7071152ee36494baab4314ec65855978cde565c346427584ae09d2ac2c5830fe54cce9c89332a2ef095caaf89b5936a18f28adc3ab08cd455625b8466a2a30e8c26884f6a1eb19a432750efa2a243bc1398f069e2b456c8bb826f1e3d3c3604e95849dff3bfc8aa8f1504e2440277fceff04da09cc7864eff9dfe09bc87a559faa92259aacec29304d1259e26a8966ab3750642205599a83210eaacbc2930532193aacac29304c9564e12b832eab23014c93354c78192531a828c04720a1563e0f7826aab1b1be4ac0558b86320c7c5f540d981b205a40a98deeab13032c06f84c30d19561e2e786870c9d3ede0188fb6ab0b0de401b558386f248ac21c558186460c945825561aac2329c2978cb8aac314acab0557f887e17441bc85f29e9b008401a941681af035c7be8dd102ae3d32abecb430442352a06bd57b01ae37baabdc14f02a23862abcc0fd2aa155deaac8b7eaadb0e1421c549ba93614d4ab645538f5e213c2a98330aaeb0a841195573854a1a0aaabc48d07b14606aab8bd89cab39548c083e1230955c6a59856caadf1bec596556d98ba31842958c68aad72cd45a5852916bd55a659a8b5f09322cfaa9dd53b1fb1559e36395490d515596101921aa0c709acaa9909e9b1b3634712906321c1558e101824eaac314d4651555f84064ba2aaecb4d0dfe2d5aaadd177221a09b48ad555997ea095c62355579b36095c66c555589f6140c0f955538ca619bc1325549858a5522aa8d5390d194cfe02c933eaa9f0bac354554d81ba0f62aa5c50b09fe1aa2a9cc0cb019a1a0aa93d527294136366c69538aa930b1c01b55478906130a462c027118955161518232aa8714cc29c8ceca9931a4427154a1a94253246a7554199ae19646694d8d849208ec71b4d518d92136416386a89a1b) (ReplayFast.packedGroup 6 0x3eb2b43c23b04863a646ce9685ad060f1c75556838bf211ec07b967d1b3a4b5c9be8ead1d2e59bc1f187f90fa20f3ab40c5f908f61f4496783cb002e0122b3fc3db24cd59f607b828f048659ee1f28ddeac4f1154b13537388e611b47548eab013a4dcab11c4551d49550e1409279041a07a474c8a131d39528633084430c6e10ea9b7c1bd036a3abc2b18e94a5df1f1c3fe5011835a06ac80852ad86b23a8c0da81b920233a548088e929ff707340a68505003e3ab41f183e71d564dbc6ce485b90b63a5c9e5811f1d2a06d45f2c35d1d45216e0d585f71d29002ea3683db1c063a9420384191d4e588c2fc836d255a380c752810301260a3c03485f910b611ec1b682d524ba3a5c0058ea11ff63a8c04483db08320f2c5f28eaa80170b5492e8e971c063a941b6810300d208f474c8719078e002c1ed8eab1d5a0f2c07a87d10ff24adc79881b103563fbc75790111d294716148847107b2145428485f51d5e3ab437181bd0cca433c3b28842a14717e41b6847b07a1181e85192ee8c03181c30050cb87f220ea745c0e1140a4e149e14e799d1639e41f291c49d170f741f08e8aa027528429d9542a01314cc29c8d489f7b45ac47cd40902662b22276c4ed11f13ece7c68fb304da3ef270cc50709fa1aa2289c50d0a264952706ce0d1c32432c0ae90129c1b38340af8175201159e62e185feacef2f645e5852b17713cde0af816b02e23cdaa15d42b0df2406637e8bca9d6f3adc138826d1d753ade75b826f203109861308faf1d3a09cc7c242619b52243c74f80ef04c159d628c86a8ace75524864567182961b2428f4a43ace229240988a42ace304b40978b76ac0746d47ef4fefac063fbc2248eaaac07112c2228ea89e9b36242968d5a940703c45019602877700d40fc8f4d077559be23685ab07c6128ab36c02307b159ae37e8b58acd3127cb33c7f70fbe1092b01c4452c055996984849ea29b0a2c8a64015802a0f22b31caaf02622992a6ac131025e29aa9c8c125031d37669c89333279a36ec0a98dd8a8db040c0445361899a51b2963c2c10b9206149dd4ecb8d624b1a43cc87911663b2c9b053cf898e04bc2724a4d84ae027404b809b0132029c7858ec9084206144c2475f949a1d7a9b0c8e32cb62372833c54921753d561d48e44842f007401682169dbf152427948af8df222ba76ec42129aa155a6d4c27104de3e1a229c0a708a5369e9b08f54942f3b74833819d1ed122fe23988be93d7557c4e0d3cf04e9263e0ce8ede8eb3285c3ac496d9b4e243e4878da504da36a2487c26f04e2388a457c98f13d62704487896d115d390e27783b89c431f441e54be58fae2f926d3cda71c4209cc7215661806a00cc16442dd87560b74852565f8066136cb2ec56d2b62159ab2dc09b013a0bc2b2cc59726d5595e97383730c9d595637c8c08aca704049c456518a86160c2db564f8a86423ab26c6fd17c5592e37c8d54ac932bec618820516f550a6a148bc304062d62b23c69705991e763ce87a8a5071be455a45e1a5061782b22d3872576423c99a834b069a2572b21c017044d58fe0998a9aac73281495d55e38b364f0aaf0c5391a955726559813114d154f637d8d98a4e303dc93852a78d8e0c3a8edd5070842476c34a92a6aa0f1084a83539785824e4e12b8334896b1adc25a4621840e0c4c15f87aa85ef18849c982f70d514e4e1508f08870b0e142af8440a66f15b44408566a6574aa413350f580aa02e2838c349113d41b61d584f0a08f1244ae450418d8216743794ed58922122476a502d89aa55b27bbc22105860b8a7bac06500ce01ac6f441db8b52076a7b0c6c51ebf13fc7844f3d899a42dcb1b84f08e27131c2e283950bc210843894ee9a7d214f4772c05d09e138162ea90f489db3814276819d20d93a1e08c811d0ad139162668e869c5719a476a4e05833e13b26f7c19f03323b1a6f0c69f2a79377e23d8f3c9baf039403f4be5835e03d439a49f9853e099a43fc5b7021216e243dc87b033a0664774487b9da2067c83847598eb23a9a392c7251d351db601180848ebf3ab47b3819b1ef91d6e7af819b1ee91d667bb819b1ec11c967ab819b1ed517be7528e9b1d4e11ec0f2836d07be5782276cee503323b32208cb651606082457642af8406081461e40c181822f941018b8a8183081c1028b70800310449f484ef2c72000406082ae831341040c4815b02b2398a0c4d0411bc605cc6f74001800258e40ea93e909de16e42df8e0508221684022818904e201741b0813500625654820875e8313039c43d887f015240cc392875d03b606bc0d68de502e2411a000c0012c7207549f484ef0b7e3814208876d01820abc139840b148d030671593e880030754073841127d213bcb1c85bf0b72120c2768e050b420f6c3ac818900020ddc906876d018206b40ed875b0bde1c849c982ae818316841ed8377241a03042f782af266e57bc6ee40c180fa03042f782ae8edb1db40b88157206d1db69cb8de08bdf1db40f985ef0d51062602e80e706c20d5c09a88810062043c6eb81ab03b61d6c3a38189208256543af832b1cb237940b08e708ebf39140ac8dde8eb30754073841127d213bcb1c85b90b7e017470285a123c215442b18dd70356076c09a875b021e1d1c0c54001abc607542dc85a100010abeb21817113f1030607393932656))) (q (ReplayFast.packedGroup 6 0x5c1e1ee8f12ae0b5bfc75597031d26071c74a80910352186c74d806903823a5c07a81cd1d460a340e78eaf07b647aab81d7031d2e055c6ce97051d5a03248ab5703adfe3aac236861b2e063a6ab82d6ff1d5611b430d8e9b02b63a5cb81c5ef037e070c6ce8e951d4603c443156ffadfe367420c970181920222b79d6f31d455bfe1a196fd8d0a3ac2b7dc0ef2deb1a2c74f56f383860734b218e96a23303cc0778f5f9d2e17bc6ce461d8e5a3a7230dc61d03823a5c30d8d9d22320bcc75080c9011205ccb79461b8c3a070474b80db06863d840b78eb11d420bcc11b861b1ebd187630e96f51d255bbe30882328c3b187475883431b391876b7780c9004247ec30e8d9d2c87055c749461d83da07d474e861d1d2e06fc0e18e951d460cac34391399d3a3a6474f826d15bd446606480db2231187630e8e9303823a5c06480db227236748fd802100a208c474c82f31d4205cc1238ead00c63a7a89cc61d1d26070474b80db068605bc7588ea12c860bcc747461d81b65bec16a96f51b3a0d0c0ab807d1d623a5cb2181bf038a07b493e91391d5e18742fa8ea7278a11e439f87d7079d5bee06480db046200840f691fb1b3a0d0cb218eb0adf3072c37956f78dc63abab7ac5ef1d2e03240ad80892de7106c75656ef81b64da2b21ce9904924df21a1c3431ec33ab48c6817103823a5a1a1cf6106863a5a7b0c0db02ae05bc7498ea12c863a6c1798f61046d590eb7981571d26142475380ed035201940e68ea30522071c74a8091256e4b3c3e896ef20c20f4403e9642addf17e42848ea686875bcc0e081bf03863a4c74a8ea306863a6cb778862ade711f4b788eaf039e4632b78c47b08fa3a9c2808eae8687055c74b806706865bbe07780f12dca3a7a1a1c1c31d460a440e28eaf0dc611f40df8e95012206a406d87310e6a1efc3e186650bea08dc97382d506863a72b76c0111d3a0f442fa92e6add70b5411856e981e21cbab73d1fb1b395b963458eaaadc700e401f80411d323a94700c1ed1c015b860c88e94adbf0a5495882372d523a628c5c107231557b6235836f08494dc62f78e9701ea106c2098ead1d4a59bc881c46d0ff21f44881525d804208ca2f7d6df1d4e17bc758937d0bde3ac43b88ead24ba11b4945c6851d55497608087bb1d4a4dc474d85ef1d6258b488195ed0faa3a4c93f925d05aa4a2ab6fc4071e214a2e94581e5044a08ec9bec6871d3d4a2e9be8e98a38b3a5c3b7c15b1d590f56758847101ee17d413e80df07aa471474980670372004c74d829b0c2e3a7494587c70cc2199431c86e31d523abc8a185012dbd004e0dc806705be003495b92a1259e004c115400d801a003c3b7521181ee09f4150829d1d363a74b4196871d323d449088840a38b0f5c8e25113812607a410691131d32090c9c48d9cadbf160c88f8ead0c4e404ab6ec27d052a0a5c74d8ea303d20b7c760c22b0e763b02b6dc0851b395b66136824915c15b5e74982fd1d455b560f38287047e089ab69c1571b395b466ce81071cf95b3e1ad8ea2ad9b055cb65c14d1d2539fe0dd81b703623a4c74a8e7f1d2d5b26749815d1d415b1e28a8eaead8b0ffc75556c386b63a82b60c15b2d7f140475656bd80a23a6411d946d1d3d5aee2038088943b101c3088a1d07b15ae600e809d018a3aa404284191d56101cb4e8ea6ad6f01b408180e0ad6b588474956b387ca0f9c75585af1d595ac60d782830fb95abe0c78e94ad5b0a8c0fa8874ad571a14086428981260a2495b56a9849608fc75082f31d355a9e12683731d3d44961bd9124ad4b05d4b4f569dacfe5a72b51c1ad2d431414749569d81ea01ac23580952d3a3a7cb16969b0ff24adc0d881ad1d5e3a4cb37969f8a0a3ab2b4ece03236a03d423580631d5a3cc43fc969b8fa257a2b4cc4132b2158b613e827f05020a1474e8e9b2c5a3ac2b3fc3dd1d4a014cb3f569784760794140846d00d603dc066849109163abc75480952d2e3a5c0d885a90fba1fd4b4c83dd0f763a92b4cc46d093a1eec8da5697812a11b403580c32bd21f543e8927f256e08940dd81b705aa3a4c73f8e94ad23030c74f80f7049200fc03f87150f9a5a4474d967d2d2d5a460618e9f01ee092401f807f0e361e5c38a87cd2d2217d4b4a96979d62122caf48ea8ad2b3a7c12480f7050a4b9c158826d1d395a4699e8ea909165a3c758537388f24dcc75755eda6e23a6c14081010ee21eec7568ea502c23a849be80891d3210640f2823b1d5657b43ea927f044a4dee16f8be4a6e317bc75881010546182c9b882328bdf17bcb488e9e8bdf380c3b88ead02024dec04491fb1d3200842f782950c5208ca2f7c3bf1d3617bc11e969386ce3a82b48c10123f604043dd8ea508f601b401180511d325a4474d877101123ab41ed841922063aac3e787d101ee4afc3fc849f0946110c7f785a31d5e071424494b32bd618dc82f8e9cad2308ec85185f90faa49fc87c53bd80da4d2c9ab8e9b0bde002c74e526181e201fa061c3e507c60f746ce8ead01863a92420c26d27791e66b418e9b03da03dc3e1879910821f443e3847b00d65a3c2fa92e724fa3a74150928b1d4606e47499261046a0bcc7505261849a4982b47c3e52d1b11ec1e753b58c7209fc82f826d27695a2e2448384ad130d7c0ac8e9681170dc41b78ea71d4a0fec0454fad8126) (q (ReplayFast.packedGroup 6 0x185625d89d90a2e1aa2253c0bd04ba047c74a81b506063a6c0348091024604849b480330e62129c757861508da186628a8ea68c2b00cc0908123017a047c74a81b501224da41818e9b00d20974398802b004a02fc23480e1094e3abc3ca8eab26ea041474f93d31b39129e23784791d4e1864b62906e84bb009401580bf01c63d8407084851d5502f608f8e95036a0c0c74d9369021e00940158031017e3ac412e80e31ec203847558481090611fc7538eaf1d5217e43718555017a210c3f1960b10ce076631b82671d3902f67b08eab09063abc23f8ea90aaa02f494b8765031615f42d081d9241e3a5a12eceb1023e3a540da83031d3601a4048936904ba185c39892b70eca1f442538ea70bf2428c83083d11d4a0f6c00b92792b2201f46ce44a7823e3a540da8033004a00ac05f85150a123abc75686e310ca433c2a885551d563aa49f184a723d1097636285f51d62047c74a81b5066e0c0c74d80690122048c0909369021e00cc00f80310d5217542e682671d3a07a4195861504ba098c31c8ea90c2e1cc47d69297031a08542a88e99240a081475786f70dc6334230bc121023e11f423d8eaf24423a9a30ac09126d2043c3c092bf252e4c640c6847b08ee154475392191d510c0e08f8e950122048c09093692c820b5418182fd05e61aa47518ea1036a185c753806b2cce18542ea8eb10f0611ec74e832b1642478e97987c123c52c863c18e9d003e009401580bf01c63d8407091fb1d5611fc6ce8ea92d4e18e45904617ac82048409183030d5200c430b82328c3f185c30f86a8abdf474c21450018d8a40029b4d5ef26d23ac2b33c031046557beaf7827d006208c41428e9f05223a8caf782fd05da3a4cb448ea0ac8300c411855ad87ca59fc6ce5369abde09f401893688c2b1854ad655ef9d360a3475182872c823a72a3ac6d906a54df61ad8e9ea287122c32291fc8e1306f442d82ef1d45144e0dd81b7037a3a4c74a8ea302ea1c3475043d380ca168c2378f610fba1fd48fc937d088647a42a894ee83ef144c75781f703f2386475685a31d6207d474e803500420f4c1ec95ef07b6101c7528d9d0af2450c26a92550a3246322bcc47109263aa47f7937d0c720dbcb3343d39d623a7414580931ec2033424383d31d52195431c96db0b4611c403283ef1a124aec20b8d1f19fe128c2bc8708a3d706c48f545d7858a51d42eb53c7812a4f1c97985f50f8e4b9c8a68e9c909311c423d84771d563a9c754809d10915a8674d860b25cd5a4e2388291256d438e03480931ec2091416b91dd259e438c1448eaf03725a94749561d9d4606bc90549ed848627b2a7bcea707b6106c7569103203d38867528ea706da11b4035809d07b63d8405f84890d0e3ac4a7b8e972c3a01b408196b726964d5c14b8e9b1d3a3a8c2fc81af1c420a22b0ec09d09121a1c75894f71d2e124c6ce841d02ae5a82a7bcea708da0f6c7b080bf0bde041c6ce934b1d3617e41478da3048a5a4a9becf6109263aa47f7846b093915ee2a8857a86873d8403485ef1d2e106c8488ea506860f7475788c723d5497692e8e9b0d165a1c74f525d86da11ec1ef85f507961f44035852724ba3a7c07782491d32463494c82f31d46586442d82891d3949760b8920b86ce3a5a00ac015037a1db61c28ea2802b0f947b0847b00d60a2c04987310fba1cd490587150fae1db492e85f91d364ac470b8e9905aa00fc03f96df1d2600549e2525d81260a2c23d806b1ec21cd43eb83e5079d1db60358f610e6a1f5c1f285f5079d0e161af835b1d2e05bc75043438bde3a5cb4e8ea90912027405f83431d3e040c9a586871d3617e475843438bea0d0c96b8e9904763a6c0449267019649721a1c5ef1d2e5a8c1a1962d0bea17bc74b969d1d5211b47b0806b00da4df43b68e9d070a3ac42fc92e71d350e1606584890c9254e41c286e726554df6244809d08da3d8403580bf01c24df474d85f91d620a7cb0f8e9ca6fb02fcaf582a31d3a3ac4049826d29ed1db6049961c8c3704140444343a5ae3a620e6d27f155902fe0e68d9d017e0f6cb8041cd817e5bfc75597031d4e03741f58ea524ca18241a18eb0817f5bfc75580bf08de3abcb818ea72d7e5bfc75580bf08de3abc0e78e93038a06fe0ad8e96817f5bfc7558f610eda06fc74b937d1b3a5bcc75181cd1d2602fcb7f8eab1ec25c0c753861b1d3606a4064815b1d5a10149c4946d1d32083474f56f3adfe3aac7b0876d017e06fc74b861b1d3601a40d4828d2de63a4c0e791eb1d5d5bce30d8e9b2dfe3aac7b0828d002502feb7f8eab1ec2186c74d8091017e3a540e381c91d26004c751537d837e3a5c9be80911d2a071cb21537d8c363a6c1a18eb12de60a049be56f386863ac4b7f8eab1ec21db430d8e9b03524d54121937c837f5bfc7558f610eda186c74d81a90bde06fc0e18d9d1d2a3a8c048828d26aa090c1a18e9f25231a1c7584f6181e203d47af476d8bea5c0c7538f611b3a101cb818ea701ba03243b683d89ec317d4b818ea72dfe3aac30d8e9b00d206a406e96f31ec20f6446f83771d5202548da9290ade7186c74d828d2de53d86b828f60ae1749947525705ae06100c7535703adfe3aac30d8e9b00d206a4b818e93039a071c0e781c11d463a547578e97051a024407a97051b3a0f948f5570980823a92b82d7052e01) (ReplayFast.packedGroup 6 0x1cc494b818d0aa21efc0188121024611dc154820d067e49c436c86e31d560da48f28eae841b04840918031041911de1268ea1041b0bcc800823483b3021c065928e8117021c065801f0116090cb438d9d10963a9a045d119017a021c06f811f1d2a0244019808b1d5e11f40ec8d9d06063a9c10685f5080e0f62106c3031d4e4464065820d235e3a62181d1190bf20834b428e9883b302f4034811f1d2a02449b492b70fa24bcc93f81d91d4e17e4180c049002e0f420ecc0bd023e3a540489369010e037c0918121006607641ed920883b34d5439785f500825c2a045c08b08f61862045c069223202f4043811f1d2a02449b492f30f2e49fc0ec8ea3011636742f7901d1d2d022e05e8069023e3a540489369256e1454753808b2d01076614e8e9d03d2012430c40bd810e037c065811f1d2a4da4012802b017606dc0d581b51d5e3a5c75187050bde41241508eb11b3a3a7c74d82430a2a3a9c6ef808b87ce5a7a043c11f1d2a11dc7538087036e5b1a043c02b004a02fc04380e106023a5c8b681d91d62462c74f84710116038c05e8ea306063a6c08f8e950122129caa1430188ee3a9c0ec8eb1060211f4b634301823e3a540d584a703b23ac4045802b004a02fc04380e101c60c0c74d806901224da401892f30f8e0c047d68580894f11dc7538087023e3a54048812126d200cc2fa83d90a1248841ed926507fe101c7568eaf1d4a3aac1e98d9c8603047c74a81ab01224da40158025017e021c07080e306063a6c03487350ffe11dc753812100661b6418085f507b248841ed83ff1d5e407c755430186063a6c08f8e9501224da40158025017e021c07080e3011602f41808ea288ef11dc75481d91d62022c0158025017e021c07080e3017a3a8c1818e9b00d2047c74a809102464da401985f908f615f474b81ab25e6129c92b87c70fc60b5431b94750ccd11de0ec8eb1011600ac01280bf010e038407183031d3601a408f8e9501224da401884770a321b642b78ea70bf215f474b81ab25e63eb43e385819d3a474c333457d81c617bc8b680c31bbe36722b7c5190db2076475884770056009405f808701c2038c1818e9b00d2047c74a809102424da49108eaf036e155439887650b01146605f80bd0a323a8a0ecc0bf017a3a8c0ec851982920d4a253c09124ae584c16a8ffa8603495c16a835283b3022c0158025017e021c07080e3017a3a8c1818e9b00d2047c74a812302424da401986e90dda1aa475781b7084e3aa48fa878f24620ad474f408b810e02f475183031d36048c090803301163a9c9048407094d022e01580bf010e02f475183031d36022c75896871d3e5adc28c408b8066047c0908123010e00ac01280bf01c20c0c74d86010c2a038c05e8ea300d23a54048936903b21aa418086ed1d5e06dc39887350eca1f9c0458ea9084f19143f14301817e0d4c34382ef1d3e090475041d98dd20c041a9408b836e0dc42aa84290c6e55cc36c86850afa169c7554087817a3a8c1818e9b00d2047c74a936900560334234830d03b2109c0458ea70ade3ac4043849109163aac7578ea9036e56b48fa935e8adf3a74b438e9f001614666ce82452d85022e21383031d360c340ec8e9d08d2033405e8ea300d2047c74a809126d21234243848f1d5e3aa475881b70aaa1cd43f388690116129e6ce824504864df4750442786063a6c18681d91d3a047c74a8123094e3a9c2468487091e3abc2b78ea91d6206dc2aa8639084e2d4a253c5191d560c0c74d830d03b23a7423480bd1d4601a408f8e9501224da405f84a71d6212442458eaf1d5206dc2aa873125e61d9493f91dd05aa0d4c36c9350894f07a4234811f1d2a4da400f80490bf21dcc7d687d7036e129c757837109123aa228cc30d03b23a7423480cd017a3a8c1818e9b023e3a549b4802b0902021c2418ea71d623abc2fc81b71f590c367b08eab061a5bec6ce430d9ec23aac2f78e9701e60c3474f41d988d202f475183031d36047c74a936903b206dc0d58eaf1d2e124424684830bde3ac47538eab1b3a17e40618da3048a3a84177885a83b311a41818e9b00d2047c74a809126d24bcc39a87c70fce07647588519090e3a9c2fc87810f2b18dc33047818062099a253c469019a0f2c42384a68a33047c74a809126d211a41818e9b00d21cd43f381d90062109c13344a79b3a0f6c04244279d523ac4234809126d201a439a87e725e61f1c31b909f084e1554757848d1d4e17e4330442788d200cc00f8429084e0dc41b784431d4e3a941fc83b683b311a4018848f0922122c7538eaf1d5215541b895ee817b0c0c74d8069023e3a540489369021e00c40da80bd04ba129c94b851908d2123c248848b0e6a3a9c7578ea90fce15547678371065607642144519817a048c0908601006602f428c825d023e3a549b481b506063a6c09081230056009405f80e10c2a129c3df80310f02099c3418e9d0db20cac19f478180d218dc28b86a90c8e1e0228cc0bd04ba047c74a809126d206d41818e9b00d200cc09081230056009405f80e10c2a1cd43f384a7252e043c0188eaf0f2a3aa42aa8ecf06563a7413386470c6e1aa421483710a323a9a3cace950f2a1f8e2b484408f2b01a431b86490f0343dc74e46158c2a3abc23c84751d4e3aa437bd1432ce9185628a8ea708da3aac30a84731d51)))) (q (q (ReplayFast.packedGroup 6 0x4f12115c0bd1d3e002c74981bb26d2043c14c825d06024a8411582df1d2e0c0e1af8ea2860300c404980951d3a21d4754422b817a3a7c14c825d00163a4c0dd9369021e4a841159620817b002c749801f017a36742f78e9705db056c90e8eac844717e4b438078817b44640058e930376021475393690062090c03c85f91d6202f404980951d3a3aa4091c29f10e902f60058e9326d206ec0ae8ea1021e4a840ab82df17ca3a5a03ccff12c220f42034c06904463ac40058e93004a00ac05f829904ba048c1118eb100163a4c0d98091010a3a9c033936908d2122c24287351d523aac3eb83712b5a0f22034c00b1d2601a403c8e9b05be3a8c16d83551d4101a674f8069010a3a9c0058e93004a00ac05f82ed1d460c04234846d26e602f407043019d3e446400584771d250bb6034911900f23a6c0058e9310c60214753800b1d26009401580bf08d211b4070818d9d56041405ed16d017901a688c82231d6201e474d800b02fe56cc74981b3010a3a9c0878033017e037c152829f1d463a7416f832b00d210140c6847908e611b42a88eaf1d523aac220867d25ba1364969422380f23a6c0058e93036602440428ea726d217e423d82ed06023a7c88c83030446367416f85811d450c0617680851d4e01e474d85f900163a4c14996dd1d390bb60428ea700f23a6c2fc800b1d260c0488c808b05da3a7a180c0851d4e11ec03c8e9b0bf2002c74981b30122019c9b492f30e6a49fc3eb830d1d3e5a1c180430d80163a4c03c8e9b04460bb616d8ea104570b7cb674223810a3a9c23d800b1d2606cc9b4809100ce1cd43eb92f324fe01e474d85f924ae08acb43801703ca3a7c1e58e9907b601f438c8d9c81170214753800b1d26043c012802b017e038c7b080e11d56120c23f8eaf0fa63aa203cc031011601e488c82231d3d01e604582ed00620c3414d82a11d3a3a8c03c8404861b022cb3342ed810a3a9c0058e93004a00ac05f846908f611b47588eab0546257407081050179022e018808b054208c41768ea100163a4c0ae96211ebd022e186800b1d2617d4751860b1d62181404580851d4e11ec23bc1b326d2024408792a0880b002c749809103664da403391e2811702147538eb108f6002c74981b30122019c9b4810f006600c416a808b1d3e4464118961926321cd406f8e9d0e8e1f5c195818d0aa2193c2208ea906e20f42106c4811d55021623b800b1d26146474d82df05b63a8c7508085035a0d7474b408580163a4c23b85191d360b6c75082df1d464df49b4820d010a17d42028d9d0486002c749847705be3a8c88c9543056a003c74287928b030a5c14e8e9f1d3a44641218fac8a3318440424405880e007c933420d80163a4c00f84051b3a0834933440588ee0b540058e93006246340ae81572de23a8474b8eb1200a4dec74d43c580163a4c012802b017e40cc0858ea326960b7c74d4085806602141ec83c5080e36721e2c033010a0f141ec408588ee0b540058e93003e00c406f80cd04723a6c16f82db1d463a84202808506ba02f223bc00b1d264da4087847708d2123424384811d5e3aa475581bb012a3d849504477803e11dc28c8eab0b024d246ce458180163a4c2bec15d02ae3a841b18e968a33002c749857d1d5e140475681bf0a3236720dfc5ef037d15f67b0803308ee0f642fa84d900163a4c9b4810f037611bc9508091001a3a5474d81250c3d0f1600583c4800f001c03f456f848627b4003c0070449146600584a78a02463223bc00b080b3a4c1068d9d078b100c8c6420d8bde10148e241d98e762ab2091c0e12d6e5b4205ece7d1b39022e14a80312dd5021e950807985aa08d2034c74b0f823cb2005d369021e00cc08f812102463a540488087017a002c7588299054a0a7c1518e9f1d463a7474d9119065601a403c8ea70a2a3abc37b8ea91d9e11d49464079810e002c75882a31d360a7c74e9369003e032c14c8e9f011601a408f8e95054a3a8c1959119024202f40488123021e00c489c8079031a4a5c39884791d5e085428b93a480f3007c04380cb00163ac41518e9b05323a7c045829f1d3a01e40f49369044e47ec6ce8069223202f408f8e95012215440ec8717263211cc23683c51d523aac4f691e12e1107662a8808700163ac414c82a5023e0a7c74a8ea31d3a0cac00f80cb1d3e0a8c74d808b227207a49b491fb1b3a037c0198031257e1d841318637042a11042ef85f11d523a941b8842107c201041cd408b84865b9a03cc08700163ac41518e9b00d2047c74a82a51d460a7c74e832b03d20a6474f9119017a037c0489369021e00cc3b592cf257e1d1c95b8263031a11cc31b81d8801702f4043811f1d2a0244091812126d2022c74f8295041a002c03c92071d4d01e674d806908f64c647b096e4801708343b5808701163a7c14a8e9b00d2047c74a82931d3a07a405e809126d2185c98c84771d4e012400580791b3911de043808b1d3e0a5474d8069017a047c74a809126d2083430b93191ec23aac06f803327e1083608f8e95010e022c74f82971d460a4c74e832b052a3a6c0f480bd01be4da40878033257e1d1c131818d0c6e18e40ecc55108823aa2045c123024200c40458e9b03b23a9c30f814904690766087811f1d2a021c0458e9b05423a8c14d8e9d065602f488c809126d207646ce806508f6) (q (ReplayFast.packedGroup 6 0x3aac28c8e9b2d0e11da006d2d51d5611c432b86171d3e58b47b085ef1d2e185474981ad080e18640fb8e9b037e024c04a80911d3a3aa474a88df0bea00340098ea32d820b5411541bf8c2a3a4c2bd8eaf037e5afa2bdd2d51d563d8423886151d26019c30b8e9f2c5a17bc74b81ad0e6a206420385a926ee110c3258ea90af647a2325d2d51d5656448da41f7a5aa3aac3088a1d1be607dc1c194bb046918662f78e970c2a5ad230bc1030112380c75292d51d5617bc74b84071d4e53dcb4e8eaf1c423aa230ac61525aa3aaa30ac5ef1d2e18540d88eaf0a2a3a9cb4e90111d5118562f78e97017e185474f8e0302065ae430c864b0c2e3ac47578505091214547568e21277a1c6474c46198bde3a5c754969d0c323a9a30bc5710c2a3a7c7018ea50bde185c2498667080e14247fc837f1d5a16f450e83e9165a5af474d46678c2a3a7c7018ea5020617bc74b94f70111192e24582992d6d186630a8e9f02065aea30ac5ef001602fc30a8ea70c323a8474b850902e63ab230cc4070112053493380cd0a220bac01192088c2b1854b4c8ea48c2f17bc74b85a90b565a7c757461586da0f74236962d1ec201ac00580bf07921f4495b80912d5d180602892668b0311b41ee936c8a33106c2f78e972d3a3aa4236806301124244933845b1d3e032c0668ea50042008c3ea87d1050a0f7411987c70ff257cc2fa94a088ef3a9c14285ef1d2e11b47b084771d365a0c2fc8e9921f21dcc96787c30f26198480e88410c6e3a8c10d8e9c88ef106c87287930fa2116e23680892122499c0658ea500420f741b682330bea0f2a003cea7019a3a6c0038e9908b63ac4b3e8d9d26e20222003c28100d63d8423496831d62122c2488ea91d5e02541b895ad0e0e002c05f81b103763a5c74985ef1b3a57a43ea87d724fe1c7412e800688b70a04154848b1d52124475795ad012a3d8423496971b3a00fcb48872f078b06c474b41f59d62122c75484911d5e56b41b8809500d63d8423481f51d3a09fc1e28706880b1f441e443c59cfe0c360dd81bd2dad0c06180848f060707dcb774301860202fc4d94301801602fc0838e972d9a0bfe0b78ea105e6590a176c03f01c605c403f8e970492041c74f42938502002c05f92cd259e15bc8c6825d85aa05320ecd11909450736756828522320f9c0e68e9b2d0e377a0e6cdf105e646320c6c5cf0be502f60a684ff0a16553a05dc3772195022e151860b1365021e3e695e8810b496c74a4069836247d2005c03300163a4c0428ea700d23a540928127010e11a423d847908e611b47588eaf1d523aac2b184410872191435486e723ca1d8c74b84b10c365b4a043c00b1d26009401580bf01163abc05d81cd1d621244070818d010e076474b408784ba02ec0e68eb10602022c75780bd010e3a6c0428ea700163a4c0339369004a00ac2f790470186367474f92c105261f543eb927f0e3a05142b74293810a3a9c06181cd1d62022c757825d0bde36740058e9326d2019c05d80bd06024b04af492ad1d5109760e68eb1010e3a6c0458eaf004a00ac0ec8e970bde411c6ce82431d3d07660058e93003e055c1768d9c839b002c749801f039a3a7c0ec8e9702ae487c6ce41d98176022c75781cd1d3e002c74980871d3602f49b480851d4e17e40098302839b021475380871d3617e40458eaf017602f40058e9326d20094015968700f206b474b85ef10a63674b3e8eaa8177021c74d80851d4e002c749936903b202ec12e8eb10bf2004c7518297053a3a7c74e968724223d4475587730fae48548518ea923c23a9205dc0df010e3a6c0458eaf010a3a9c0058e93021e02ec7b091191d563a7c1e282990526051c7588e9d0e7a17e40e6425d810e3a6c0058e9326d2043c152829f1d463a740dc82df26cd07660438e9b01163abc0348e9500163a4c9b4810f0ac63aa404a81d904ba3ac41528ea303724d1212ec1d900d23a540458eaf0ac63aa42a880871d360214753800b1d264da42fc801324ea3a8c31c829d1d39076606f808b1d5e002c749810f01763d8488c8eab1d3e0f1414c8293028e3ac474e87370fbe0972043c08700d23a5409381252001021e0ec829b1d3a024c9b482951d3e44640058e9305423a8c0dc810f0062021a12ec0691d2a021475385510ac6219c75441d980d23a540938033003e00940158031046208cc3029566817b009401580bf01c63d8407084831d55022e01880bd1d36076415096eb011508ae4b88ff2811702f474d81d90542002c74981bb010a3a9c0348e95024e04949b4810f00624f1439f87d701164a84049809500223a7475483d10bea1e0c11c864b05fe1aa2045c0310115076605e8e9b0062076411591191d3e0a54045c08b0bea08ca115cea304560214753810f00163a4c0ec93c50e7e1f5c39c80bd1d3606ec0348e95024a019c9b4803125420a240088e9d07a20a6c2fa90c9047108ae0428ea7021e002c74981d9278a1cfc3eb8739017a3a6c0dd806726d208ac95082892dd908ae0348e95024e446474f829505ea17d404541d9817a3a6c16a800b010a15c40348e95024e00c422d8234817b002c74980bd05be097475140bd817a3a7c0428ea704563ac42fc81d900163a4c0dd9369021e022c00692a084bb02f474f800b1d260b6cb6141d980163a4c0878293052e3a7475182df03b2) (ReplayFast.packedGroup 6 0x3a7400a820d1be25b6474c420d801a367475283e1008202f402482a31d6211ec14d8e9d01260a84751827d002a0bfc74b820d0492093474c8ea1039a1b542da8888841b44640068d9d0e5e0c349b78eaf1c66479205ec04905463ac423d829b1d3a024c1508ea304fa005488c800d1b3a17d4302822d041a3aa41368ea500820db41f080bd1dd909b67029626841b3ac474e8093001a367420f863906e2195405e8b3307c23a9410c8e9903eb09b457540bd8bea11ec88c800d1b3a019400580bf0492093474c8ea104323a941f0925d07963ab43e880bd256e06e4749408b8b5e2222024c071002a44640068d9d00ca02fc0248eab25463aa404a81f51d4e022c2398371049209343428e991d423ac493e92991d1e0bcc14285f51d463a4c0dc92b70fa20f420fac0491d5601c405f848101c200bc30883ff27c5022e0248eab00e202fc20f808b1d5e120caf580e11d3a1a1475886390d0a1944471408b80923aac00a800b017e1a14758808b050a44640068d9d00ca3f5c3c781bf850a0ad2045c30d03765b2a024c015001a367405f80491d4e11b404585f50c16183c3028eb1050a06fc0fa8249049a3a64750879925323a3c17986650cc23a8c1748e930c6e1b8c35481b91d5e41e475484890abe4cea0fac00d1b3a5b8c11541bf801a367438a87cd2d1d022e0248ea7002a0aa40068d9d017e49f474c803f049208ac38d87972d2a08cc0fa89b280ef09fc0df40498c220c0c30880bf091e26ca00ac00d1b3a3a7c00a96f51d56012474d82950c220c02024d6f51d563a7c00a8073017e0a24024847108d63ac47548299013a0382024ce9f25223a7c03b808b1d3a0a1cb7a8eab1ec200346ce80650092024c95b92cf155a0b54144801500e6002c05f820d1d5202740708297051f3a8c16f96ca841b3a7c03b808b1d3a0a1cb7a8eab1ec200346ce8065041a01260068d9d009209147508e9f06b65872144c08b1d3a0a1c0068d9d0092091475096f51d563d8474f801500ee0194234848d090e123c7578ea91d62083438481bb1d25083631c809313ed022e0068d9d00920914750823f1d325bd47558f611d3e00540398065017e4d5c80a848d090e123c1b3835b1d4a3abc7548eb11d2e3a8c1f58095051e4c8a024d6f51d563d8474f801500e601dc05f80491d4208349ab808b08d21234243848f1d323abc7548eb103ca025487c828f24fe0ac493c420d80923a84b7a8eab1ec23a7c00a807300ee00346ce8065017e3a7404982871ea24b3c93f820d05120384234848d25e63abc158c7091d7a3a4a144ce9d013a23841448ea8841b3a740498f61001a36740328299052e3ac4751961d2d250126b7a8eab1d3e0054039800d1b3a02fc0248e9901163a7410682b11d5202740708299052e3ac4751847121c50ac60248e9901163a7474f8077041a5bd4755801500e600346ce80bf083e11ac8718ea3052e038447082898c06182432a8eb10c72238a106d6f51d563a7c0068d9d08d2438c3b6408badea3aac74f801500e600346ce80bf26ae40542438ea51d5201041f58a0280935bd47558e9f002a01cc03b800d1b3a02fc024871525265b5487c8e9d1d62123c9ab4049801a367401f926107de05741068eac802b1a2c00a8ea700ee00346ce80bf1d563d841f2846d05623aa499e87d10ff2022c74e809b26963a6c343849f1d6246d41478049202a08fc74c408b9d4e01dc0068d9d1d560ac4754933d0faa49fc0458e9b050e2ab47a8828920f20b541228e930517216c750408b84aa3a9c03b800d1b3a3aac1588ea9267a1f3c3ef8015017e0dcc045934b0caa3ac404c828b0c72219c74a9079030e2612144c46d001a36741f28f6100ca0a1c6d182451d420d6c751961d05be0a249678aac8563005405f809d26963a6c7558ea7001a36743438eb1051e012411f8e99120a48c2024c00d1b3a3d84b3d4015801a367400a83611d42092c1228e991d36084c31192b0802b1a1c2348ea7001a367403b868b1d563d841f28701275a3ac40248e9b05623aa42448eaf002a1872158c4691d4e01dc0068d9d0d163aac1f28f61275a1c0475880491d364cf43e887d70ff21c74115849f007200fc8da8e011d3108ae1f29260841b1424749407780ee3a6c2fa80bf0d0e1a2c15c8eb11d560a3c2fc8ea700e608341ed840307f23ab4752822b26ae038474e82b1013a15e41af85ab1d2d08ae24684871d5e3aa404a822a841b3d8405f8849001a3674032820d11be12347548eaf012a0e1475186e3037a1cd43e18663229a18dcace8e9c85633a74751800d1b3a0ffc2018eab1d5a11c4871817124163a82115c3f91d4a100c75683db001a367428983d2841b01cc070802f07b101deb7285f525ce3a7405f86871d620a2c14a89b3041a3a9c0068d9d08d20dcc7b083e5002a3abc24486531d520dc431c800d1b3a4ac474c803f052a08cc0f18e1700ca08acb54824b1d263a8403b96e105e908ae5998b0115d618bc5b1420d852a00346ce8301041907de92a8232837f09b4158400d801a3ac40df8ea7080e20ec0119266837f003475886171d3e58b496a8eab1ec217bc74b86151d2606b4033846d02b63ab420d959125ae3a9474c83dd037e4adc3e8845b0b023a6c11d8342837f024c4638e9d04765a82006c6171d3e17bc74b86151d2600343b78ea725aa))) (q (ReplayFast.packedGroup 6 0x367412180030e2a1f349498009001e061c11380170799003e00187150f9a002474f80111d360a040068d9d04864a4c00580bf1d5611b41e4801704ba0892004c0030e2a3a7c0088e9b050200346ce83e507ce3aac75681870a0a003c7574003801602fc0a6800d1b3a3a7c0088e9b0486001c07180c7018a002c16a86c900063abc28785051d5a0f9c176807f1d3201040e681f3224a3a92001c281001a3674121800708f2000c0d88e9722da030c115856f00124f9c3b94003800e038c0068d9d00ca01e40c38eab07ca000a008ce9f000e038c0068d9d00ca002c05f814d05fa0bcc7518ea1050609340088ea700261c54b5282ff1d5e3a5c23c830d22da030c001d2c1000608aa009c0111d4e3a7c05f800b029a0bf4751828305f61b2400985f50c0a003c354850f1d5d004e3dc800d1b3a02fc005814d05e63a8412682fd1d460a0c16a800701c6032c032927d1d32004c75685051d5e11e4186961f23ea0d0474e8ea90dc65ab47584013801a05d46ce4011801a367405f800b029a0bcc750850902ea3ab2007c4790f9a001c071800d1b3a01941e783d107ca00448b683c50fb9001e00780071d4e00346ce80131d2606ec2538eae8027004c7558077000e3a9c0248e9b002a00346ce85090a2a3ab475783ef0b460a4c3fc81d8801f004c7558077000e3a9c039801500923a6c140800d1b3a090c88c800b017e022c74e80871d4a01041f580850e5e1c5404a800f25263aa4112848705aa452c147408781163a7404d80131d5601dc0038ea700e600540248e9b050200346ce911900ca02fc1bb8087256e0254754848722960384751829f07aa001c75380951d52121c932408781163a7404d80131d56001c7538073002a02fc04380bd07b2452c0708ea3053e0f5205ec00d1b3a019400a911900923a6c14080071d4e121c7548243091a3abc8fa93268117004c7558077000e3a9c00a80491d360a040068d9d0486446403280931f5a4adc2fa92cd010a3a941bb808720de49c47584087801a367400a80491d36090c0098eab259a021475280071d4e0f6c1fb8292810b01041f5926080271a140038ea7090201cc0068d9d002a012474d8243017e02f4045914b1d3a004c3f092cf028a4772009c087000e3a9c24081bf0bea0f641b580131d523ac405f8073017a022c8a58e9d0c7201dc0058869084a1544221934f03d23abc0db808483d314542d98f48837f004c7548eb1000e3a9c24080bf00e602f4045914b1d3a18e40248e9b00ee0054140800d1b3a090c8b240bd802a012474d82812232004c754800d1b3a01947588fd70f1e090c0df408b9d4606e40de96c71d25021e003808a8027001c7538087000e3a9c2fa83ff017a3a8c0038ea700ee005488c80491d360a040098e930a123ab4288837f090248240e6c00d1b3a002c05f8175029a0bac75040bd800e3a9c240807700e600346ce801500923a6c1219119017e452c74e83ff11be17d41368f5122263a9494980410e2a27b41f68ead0a12140474981bb1d5d021e1ff88de80ef00346ce8077231a001c7538073017e5bc475880871d5e11bc23a8eab1d520ff4951867311bd021e00385011d4d01de0038ea70a2a3abc237847d2dfa3aaa003c0bd001602fc00382d52d96021c00380771d46012474d81ad05b63a5c1ae8ea0828b0b5400580bf028a5b2a003c0071d5600346ce80152232012474d82810486061c3428eb11b460f8475282290ee61f0c95a8ea90f2a589a0c3c5f92df902f623984791d523abc0038eab090600346ce80bd07b60f84b599623098502f60038eab002a012474d8281001a367412191191bbe5bf2043c01500923a6c1409119010e3ac423d8222810f4a2c003c3bf002a012474d8281001a36741219119017e59f400383e508da3ac40438e9d01360a7c070806f1d26061c43780bc830f06e40fa8ea2810f012474d800d1b3a0054121828108da44641f28da30bea59f475883bf000e07a40438ea3054a07340fa8e93274e026404e8e951d5206dc1b88eaf0dda1414ab982930c6e1dfc3f08263030e10a20fac2a5017e06cc74a809911a203820e6c0491d36024c236800d1b3a0f9400a82810486446405ec0652581021e0248e9b03d2024c236800d1b3a0f9400a82810486446403292c108da00346ce83e5002a012474d8281048601dc112877325261c544f6800927cd01de0dc8e9300923a6c16a82d70515012600a804905465174024829b1d3a0a8c7588015223200346ce808707b601dc74c80bd049a3a841ff841508163a9c7568ea524ba073205ec3db05463ac488c800d1b3a0ffc2058ea71d4a11ec1b68041119a01fa045c3ff1d4d01de01f824900fe1c6c3cb8076810f012414d8e9d05463ac400a800d1b3a021c753861127c6237c1c18ea90caa18e40458df1297637cc17d96c881173a740068d9d1d3209240fa408780920a6c74e809305423a8c1518eb104fa005488c800d1b3a019423d808701163aa4b13837908aa478431b9021076e4dbc02f92f31d324c9482f408b80920a6c74e82a31d62021c00a911901164ed474c408b83da0862043c0bd00920a8c758847b05423a8c13e8015223200346ce80651d4a01041f0820d1d52021c38a807f0492093474c8ea11be20bcc0e686d51d26022c0dc96f7278d08360068d9d1d4a0f8405e80490536) (q (ReplayFast.packedGroup 6 0x1b0437993810fcf07249c847d58f9a250a3e9d5850b060f042dd47cd8a0a15843f947cbab0a160c9bc47c38cd659623e0c6a10d4e4caa3dcc59b22e51e66092819480230424008460f8d66183a3cac0f52cdd1e0618893cc886310c4b2f477588e257ca239c47310e51dce22295ec8edf11b4b83476d8076375a3b5c6c12bc51d962668ee88ec30d2ca61474b82aa55ea3a3c6c92a551cfe18b949c8e7b016c9254733853e192482d46e3837a1b8c39940c3818639e41f383e307be39da061c0c30e7a0fb41f48e808e7b47041f78e728187030c8e1473ba77e4672150c2a1046d1c362cb8b272782420a385c54106fa4762384c6bb0b2e298c8c7870d128519f635b8f768c97192c61d87090c5a311a325c64b186a1c2c3258c350cfa505239bc403107519f63138c410e6e2fa439c867d183d1ce62a0924c8cfb299c3198c0516020e4c09784e9100e209c33e4737988218cc6028b0100fa0c641108e1516f90fce24c83f28e171c2c60286330a72311a38ac59927850fce49f839107e51c2e325853718691c2632594868e0f05fc2b6470183221482117c22f03fd146e266851a8def14bc99446e78b8612d2008c485002119be2988fe08c97192c33786f70dce311ca1786850b6d1bde3738545188d15fe2bf84f08cdf31243738c4717e61bdc608866f180a192c498893314ce1c042a585b710fe16e4313924d16fa12bc6da8089123a07746208b0117d2029c21e8c2b01c20204110807d067636b40c282a11d8d1c0653386e7188e1bdc608866f180a307c09c812f071e14c42a2862d07663f8237bc6f70dce311a37bc64b0a8a50c2374c059276d1b9e97e893312621b9c0ef81dd2c711b9e3258931126616ec25784c12b8e1a1437a468186ca1a32337c5430cdd19f68358b7c8cdf12f432585b68ccf0d2c340464b8c96311c2c692fc8cc7077c2df464b8b161aec2a286270c96307c266948f24ca195679e85208c9718cc6028627188218b461d85831856131c1c985c30c9614c4271464ba762201a061c0c3239d187609984e88c3304cc0d0461787660ee402c84628c2b08244f946118bc64fcc2b7460f8b9219642fe4605810215aa2f7c5b5260d179602e8e42870b0e1475b8eb88a3b133c29e85832b0a105c1bc85610a3916067db91608aff16dc8f385b88afb59841c0457b8a42045ca91457980ba13bcaed456f85820b4228cc6bd249a0c9c4a28e330692189c2828309060a0b14aa2451386120c2c15081f6892f42d481181571c6d08e6150823886fb133485b84f100ba0edc019837d06ee146c29081cf029a125c4b444a78eea094223bce3d0c9e0cdc11444758586213a234c3bf0a41117e02383990f9602aa22dd4810bc510a61048823249e591c2f143ff80ee1a8cb0443fd871604ac8dd43f7a30e445c11d914887ab0b0482543d3899e10d499b84f687a3571c8208a04879b182cb0343cb8d7e164433f86ee878b39dc2238e748687232c8264307860e0d0c59e4385813e3adc80b827320510dce04f826f21dd0d0e9578307071e2cba186c27304de43c2183c953255d0c0eb31812f025a3072180c0fb016d0bfe09990d285fb016490142fb8cd638ca177c0f3065642b2176c47f08710b5e23a9166859708ac23688cc8563025445f42a5823a4ce214dc63d27660cba14cc1192b510a56103946a85271bf4699428fa07a1b3a146c66b1c790a2e01a826504d60a7c3854225840e08941694289886a47ca143c5db00ed09f613e82871c1608fc8594287849208ec704427da152381c12190a681cf011c073819b22a6062a136d4e10bc5098e0e8889e83d31bf40f486ce84bb309c57c8b7920d630a2116c66b0de1089e33782ca83eb0eb427b41e98d6207a40fa82271c6631fa114c255065d089e0fa81e9257507d635686930d1e07d46b68c2f16ae081c190845e844b4fcc2f242239c224e0a0fac6ad0d5e188c6b941e983d21ab43578d730cd235dc31186ad185e35b40fa820d86422d5a0fac6ad16ae1a4c10387aa83d319c435786b11902358c0ecc58d12890736097813114c106fe0c48aa9025a305a0c4c12f0262297a0c3c5332bc105b604e8489237d05860b08f4b207e05a46f6416182c2373c0ae8fce82c3054c0a88e60802b570c00a81611e8205ac6f1416182be05546e241458d3e1a9c18440d984ae43ba063d4250b9251a2061ce7907d63a0a05fc08f04fe09bc93940bda13e58ac326408b83123832043c2c104124e5c12b8ec3033a0b4203fc4cd20d901e6099934d09d101de21a865280931a9434e8306802b03640b0817502d9004e23781bd0fb9004615291c8801b04e4999400b8232496a004c0f5275d001e27f850b24a9000e0018e93001a15f46ce4003800e038c0068d9d00ca002c05f80030216041c7558e9700121f3400896cd02de05c417f8ea11d5a3a6c17785091d463a9c0d7828d07ca37aa008c0070006042c755846d08de5b1c753400f8b5215fa004c7f5000e000c0838e97001a367400481711d5900260038003020e3a5c0858eab001a367428485051d4e3abc1f2901e8007000c75385091d5a00346ce800f07de0024755400f80063a9c28a8eaf0a123ab40068d9d1d3e004474d800701c60a4c3fc80091d5611bc2d184a28013000c75385091d5a00346ce8007021205c474b40039d3e004474d8281001a) (ReplayFast.packedGroup 6 0x126c67c438d871a33d424d85e0871b1a6c35f89950dfa126c68441e58baa38ac76a91e9135e10e200cccf30b8a10844c989970cae2294a8d838d072e20e440f882513e617ec2fe81e50d56132c00c87d7079211e4a838185151d1aae4d28edc8d3734742e284c7072a25344ca88210d561b0c34d82c318d1178637e8cec8aaf170c16186b70bc111d667d8cef1a26131c4dd8d11084211d4687867112fa38cc4d5857118c6155c40788590d62273a23ac4c71a26172435789c90cae38cc4d58c6308ea215c4e7c31d0d9d27262108edd0c7615c441c894510620b0c63149bb8cd60bec31a86bf0baa25f4715889f2bfa47a41a589af806a516a452c42111490bde8f4898705ed26ae8ea92bb1a0926a66548ca3194a32bc4d48cad0d8226524d4c66b0dfa4aec65349a5906215c4161894518b91c4e1ca84210e265314452499588420e5438994b11149261e34f956d0abe4aca4bacbf9151a0824099861092cb33e437e8d0092bf1bf468249438dfa329a4a0c1331b52000a49ac3b113c613da48dc0b91122244602a84f691eb02e444880570319239667a950f1a2523562f586a8918b1aa42bbc01b0aed1ef6b1f8cf48c631764afe440b8d821fcc2fb894286831b042cb965910921f3433c894286732d941918afc859f0f146d7421f87c244fa09dc36d073101ce160817680e3092c12290ec80df1ef41a0406d8586087c19c82e2805314cc0978880804f3e746e1823f1f0d006e00d927700de006c1888071060a0d64a018910804b029c13d401b803600a437e88d50df2009c039806d004a150c73a84bd0c5e107450d8a0f07161abc8e8882710ba1b3c37e88d50a8639d437c85331cf62752012c01b00521bf446a86f9004e26bc24d9387257626944b283370692195c335894113520b0c2e4829b04ae23d200dc01b081a18c200dc63300de1aec0398fc30c62151429084c50036009409d8327004e26544a0891b118a0afc09882cf0f46202431384e5134a08849fe4029935600a429f840b11aa1bec51289cf0052149c4ba89e5126a04c44338986881700a42a189aa805326ac3178a091d0628544d5802911aa27244e7807300da102c20e838b23a220a441588090f4a27244e78e791269102e47286fb144a01c4259840b0d0a26ec719839512be08842969140939300a446a86fb144a27244d540299d0628544d5807300da18bc25e8a09083a0e2c8e88821247600a473dd4031cf500a625e91830b0627942b8801b139e00a426395150aae4edc20f84629d0718a44d54e81a9d63f126eecddd0476376a73fc16b02be3cfa4e4c53f139139f62c18942943726bc3148a1a9cf304c4a0882ce805318bc0144e779cee441a711c2411c4539de2fc910e9ceb16348c14e7384923902043c82110561eb43c687a5010d396624586ee9c871abc3588b109c431934329829f2c651f0614e87c09c230b0c1608be29c1b0d4482043d187a2571c71e4e09888e2112701c6fd1659380637c94589be735f412b8cc49b4f50a4b244a17942e369a0ccc199033a066c7bd4199800606647774a17942e067c0cc8ec49bdb11c49384deb9bd63c7407b8f0e9bd703a4075917484eb1e3413a43538dde0d4a6f1cd630dfe352a6efc61d026621022afc55f091255b2034c5a900d119966e392ef08e20a143324dd788d6111c24e93090159232e37c8aa68687232c1a18ebf089641626e3c471094536e62df81c50b6d36b685d84bd2a41004637985b9002216da6d4d1612b4e17ca6d1c1d715113676260868c9aef13bc09c41539aee39640a98dc69aef05440ae8fc699033d0c81c81691bc92676245899c98931dbc793832c988f0244998406988d603d4034930298830f946dc4c3ba4a21b3a471c8e3240130d6a248b05185708141038b8098531a3437781050832551a60fc471249130466d48002980b024c13f92b697e708240bb4be988e64d64af44881872a5034a22419183222204279420b88c6082c22e4be5a8fa3d3a5bec6c30b0e1bca5b1d06d0d464292590c613123923460eb831f164116960c288d12baa1694a54879a967b4f54923465583ae14b4920437d8c6618b41be4127832a064c0cb8127006603741ec852486fb1aec2668541291e19548ec8f3d06fa0e7cadb4b2780fe44220e5c1cb03252c8609692f129b22c0629b947a8f731b041bb87b907b12ab61bb955694cf070c8204613832a049c01986c90f32064c0cb80dd039654dc0e4861307b12876aa480370bb625a2501c5c9096927de245843893db163cb3849859b8e057c7a14953956a14bc54e493fa9aa2ad40968c22926700ac09a493182721d9409a491d8d4a1a8c482c1490251238eaab8e9091c3180cb1d48d1830a1866aea92330c3123366f882a682e705cc92948c7830a131c45fd23d066121ce068954910e521fe5fb8a8b026632f243ac05f0be24d1a439c6c9252a59ca437c60324c921a60ea949e90cf4d349234865ab9204bc0968c208f9714f43e593e890c71a94289485ba72248dc0c74853872601e240cc04d2b22187e73684668c27187c18745dd8d9213542cb965914c61bcc40c83511092159c2458561070e19140c790cd006243f4309862f0bb9212e2c19430909313542cb8a630d82158428f46558d761952423cb6f0df62d7a421c4e927aa15ba420d3d505a1206626a859714c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x692595c01919ee14cc54e8cf70d62545c927960518112ca60bf81852b0a340a58cc41f082d2a3637d8d04939f006437c8c6a92bf006437c8d1484532f94a594019845200641bec62706f92536116834b069a19ac1a08357135517ee954826a87030e0490442298bf6344c00c8caf174e2a6c60389d50452253468e88a18b8a22824a6c9ad128719ac3c2c3d106830aec9214229995e2a6c5d38ce70f0a347411483411a0108a62a882288f0b0b0405385c504ae09e44a18785066a20740bf81850c82340420f93c8928717143d887b3103e1e2c41985e71d86112432045fb939e17ea450c0870bc517ee2fd8a8d12be250c37e88a08e0f107c38348a199f23184450817f14c517ee4e78b19151a257c4a681850bf61bf4450c2c317422ffc18b820916522284964494d951a2532594cba11a0e2fcc5ff42298cd61b04266828d0dde58a41144b19951a250a54cc20928952a5615f8176939f0d244e7495f92be2a3644c8018950304b4aeb4a678d82165c3794475845a11d43774a47830a52e2512c821103a539a008c0110ddd07d612b9024825304a40fa8036865f165c1974a1d8582537a50dc343059e057450aca151213242422384451e2d24268c8844b1e350b3e1678909088a112c6d94a159e3a468c2249192941f0c7ca6e4a09869204f44d14a058b261bca4f2c9e515e527e610483d493cb082457049d5980e08245d344b9857612e24e7c89f0c690f463b583d0897321044cb84b8803703f405b4011803600424e4c01b14391cf600d873c90e7006c439416d803605b2152c01b0549089e00d822687a3006c1e849bb803657d24d7c01b2ce526ae00d8e8a9353006cab349a58036421a4d1c01b2b8d268600d95d292bb006c4ae4999803657424cbc01b1409265600d8f0c9327006cacf44a9803612a24c0c01b2a9125fe00d91c692eb006c8a5496580363f324acc01b20551c1600d87049083006c91840e180360382256c01b095900de00d803689a7006c26947138cae0cdc71e45a584521bba14ec5d9297d0a263358435051216b40fe869d053a08b200cc019072f165c1cb445b9b6a02dc07e868c8817502ca8b439792fa0cbe4a2840a8033006c00c832f0aae04f422d8cef165231743b583d109760aec346866b072e33ca22dc5a500320cbc2ab845b12b116964208ca28aaf006c389445b8c4e116c5488bfd165633f410381330b86184222dc45b12ea25fc26389650aae300c683831302661694433497f95e64f84596497598c21954537445b9ee6116a4b2ca5927f62a5a4acccfb18022cbc54a8959063e259443385a51a0925964d1845a9083006c19780191952329458c8627098e32ac5f793fb189a1c4e17d8327069238cc40686770d0a1a1c4db836914ce3f322abc5c305861adc1108981298a3e421e4c4c702622104a2b432f865e33ac6518cef19ea2e745478bfb030a08241e4832116510f26160817725922284678432f80360064197876b079214ac4d685568793006c1e4876b1342155e1e884bb05761c4c34643c98036149c7b99644865f0f244b289750aae25d41e4897f129a1bf45d0832f17fd17ee37e8c60879300644ba84b7079233ec5cf8a9117fa082409982c11bbe15bc1c587a308ce1d5404f81a703aa1634a1a43c992ea0f242abcd13174e301c3de82090aad0f26263801912ea25fc1e485fb13263db418b85c310ce04cc24d8a968bf712dc17d89450bf62a642158a4704ae027ca714993970a0cbc53743c994b217ec5ed83c9066e4e1a2fdc185096e0bec4a2842b013e17ea4bfcc0112b2219c1908b2e92eb32a46528b9115022fbc197c20902660cbc923494d8dfa2a4a389c6710c691aae20f8e2a8d371bf467c463984ce27e414e86f08c6312dca1885bf085603ec9db820b004648122fdd3cf025e25fa2f0c5d52b7d155e59e856e88f304c418a886688b7006c2a29644879306149e790a106610cbe403880b104e1e9422d427584aa193a0f2c275270500660f28479003233946508cdb19c217144ba8b9a8033079423c832f19d6328c6778cf30b8a0f244a28e330c4e15c432b8cf11dba1a4400c43c9965231741cbc62117f50cbe0f2847929320ecc1e4832f072e33fc2e28557249a149c0df88808aaf006c197839719fe171435c8b2b13320e5462f862719fa155c11091d1098a2084af8881b227a1dac1e884b5019618e4995911c872f0e543898b33072e319c926852729a208145d24397898e155c1cb43c999f632a468884c7084217842b894270b920f2476e8e5f18c517864be89451a1e318c1e4c5c9079111e635c866b045a50bc23ac475045109d613a882a88eb0a740fe89872c510f2616186b710624f6c41c94b6872f189c68b432f994a1c4c6564229a3e618c44ff41e583ca33746738ca119b6338426383c9045219c44be889f05ee38cc2b8833719ca316c2e286b127b6171441887b1065e0e5a114c3c9098e33846738ce30b861abc1148ce510620e5c3d886570d821bbc3788571066e4f6c197c639065d0f261608bf8872f20c441c94e704ae2e6a114cce719c61abc67085c3098e0bec62d82c310621ec4114857113022a321c6c6fd19bd08a617d8c5b058619ac9cf86ef066e1a7411489fe85ef227c33886bf0baa0bdc71541e5935211d431a86bf0ce225f444f8e33069607941c68d010dfa) (ReplayFast.packedGroup 6 0x32ea698c5d905170a2c69850398bb22652819d0332072354a81ecd45030a2aca65bca8b196e029c5cc5039871e0e4c69a503387220e4c692502b87b241bc46f80df03f92656aa9864c817b2654aa980bc9ce339c41f091b8a0531b0433d94f89a6310cc32942939a621be414946b58a3e100c29240c78d6a088406350278df61bf46a04655969a2c945b08b570caa290280ecb430ae62d0280bccf1108d3dee2f886349c5b38b4125824521d138fe7bd851e9c5b38b411e8e3e9f873f0c98a8d209f87273ca284e419f863902808c6fd178d40062c7858b108139be7378df49e631adc11090009c333cc45b646038c06386272dd0111cb60f841f591b6a02346c473483e523591c16382868ca00b1a0c34650018842031a7fdc8df20de427a7f4d0571fbe0f847f44fef87d60f948be4947928e373a7eecfef2c063f727fcc5d526c13fc66de823b1b7d3dee06e92849a2714ec29b8b5e92bf257c68945e18cd21782790c5d30be539be50b823f0e49396e73583dd1cdd379e7bd8e36934f379c72d89a69bd317c49ad49a7934e37a2672c05f076d226e44d8f2119c93f5e37d8b369f9b3d041b4417582ea44cc0af902282eb05d40ae90269c7338ec1ef8e389f8f5ba439780e51e393f0e7e18e3f07da44fa7e1c3ef07d238e27d6ce05204218d27bdd12d07ca44c2739c64f0ca202742bb4e2f9ce6503c7178243220139ce8938e7321d53dde02e83b89edb2ba45758a2b12ae2b8a7a5c1df132d3a067a582431d013d2e7d48151204d3cfe00c89cf1e7d39067a58e409ec31bf45734f5fa20e0f948854f51966e3d3e37c8b349e9745041f5914e9e8743847818271223526ae1a589aa9dd73d0c7204e4da2e245bc1f08e4c843f087c7754f49840a389a7a1d14107c2451a7a0c0cb01b60782674c6f919d13cfe00c94529e7b0934125824521bd3bae7758e3e9147228c9c14eeb9c720f7471d421f843e0fac1f2913a843f087c8a2403d807a00ec0014e4f9c9e0f747284e5b87d60f8482a473b8e76396c7758e609e632cfc2108b549cc7398c8ca4957825e0e4ca0689569e5b095c5db4e5ba3120f7472d4e639cc60f848cf4f27934a36b64c089688a1b0b741d59151234e015c05880cd01fe110491444f989f213c4b00850d1b593c6e00c8c089e1f080413c4f0d8d2a139a28ecfc10a3a1d4a777c5c90cb212d2776cbb928aa2d32774c3ab21b13b962679571114d3a961d28ea49dab081ca1d4ecf8d5e1b3a75fc2cd0d261b3a75bc02124cd3ac670b96070d193abe70b82372c0e5622756c12d05a533fe0ea94348d8b1b14266853d19fd3aae097813114b13aa600c8cf69d4f0afca764ea589624fdc22e968b1d69371e37e8c30994b173465240118d8200426bfc0f71b8d003e237800e877707b41dd44278d46109a626c0f51899076e07a81da9a1338046bf49ed93da3422751c31527dd3a860e481929a2b006468a44d189a25412385c6bb0e150ac603582b0817f03a405f429586420a52063c659018d307e1428c1e85970f94165437385520dca74fc0f32d6100260d88008801f06c400743bb80420eea213c387084d31362368f3083b706c40ed4bfd97fa10ec06e813f1899166e71e859b13453a7616193929d3754bc3544e998f4a515274bcafb0a562bda2cec59d26d5324635886af192137be096895a931f17249dd47258e4a37bc4c790689d2b1ac4a1e4e938a663552748c5331ab13a3e6ac852b1b0d0c76191831d15e13a2e647852b18f916260ee85888ccb03dc33246e388fa1b8a742c05b006d3a0e2998aaa9cf71a542f34e798dfa29da73ac1391f11377e2c1857e9b671be45694d3782664f6268bc6fd186534465fe911e973b4fa4a3e8b9c9a13163c2bf4d058842095c0538f0a99ff4fa45ce83d70af533f612b8f0699f704e400149dda70e16344ee89a299f355bc59b4cf38df21bf46474cf18df233be37e8b60869f0d3c33b8f5289a70e8c26949c784ae4e5c4e3863e99d7105c9e088ee99c71abc5e944d38b9a0ec426945898b1216ea4f6c4cd0a7a27b2670c5cf1aa1337e97395450c9d33763368f5a99571b24add4ca58ba2238a502c4bb095603821a8c6c306a22812650c0352685319e37e8d8698bf05140fb4c5d899a1492626c8a709122ff20fec1fd0ca12ff6267933697e72b3c5e780a71a6d2fbea3b8af897cb0324066859e86731b2c19283388ad7133c35444d389a626a226dc4db09ba10ec1e0856a85fb117417e8462973b1d945ce4ba59dca13ca5cec3b727bd2e6e0e880e0895b12b4331c66301c12e1608c8194967b25142488e328023163400848ef8b0623ba523ca4725e1275637c8ace90630cdc14d481393021aa2355c019034234846349451153632bc00c8d211a261aac40987cb1a01204e0c292e30f6a1ef63aa8001a7d214f49ef812b00011aae54d82c319ea1aac6808c070f7a2754168879b0f5a4b8c0bf95848d570b0c35a8185098e4b8c3d887b51062204c2e185c50d563ffa599d21327451aae68c86ab1a392cae3d693a29653131ca7a92f0939f1be498a41a18342273c00c831b0df22cda0d0c6f9034115fe266857e8ea714f49ef457fa7d214f42bf41a1939e00645959315003232c454e81a10a4e4fa459493df025600043a9879f23ae30220d0c019153a1ac4a8b924f27de3022000c1a10002)) (q (ReplayFast.packedGroup 6 0xe3c18184e89c87280c32b8d2f071617cc34e917a9a5f04bc2744d1392a208a4ad28623046a1b2c8a786f9191330545c08c4518db029c11083291e053186293852f0c5e240cb2a4bf9961a56548b849518d6214cc3678857249e3a9a481c58d270e4aec3b5813d1e96282426085bc91b3172476547ed898e113a366c65714d6596452f444f826653d4b0242778442080c0538ef2845318bc11486cd089e0aa411482770dfa1be431182bb0fda254446c890307a22f2a4a8c6fd12a20f4467948d9840651543d087770f16558c13d82212c36029c69647ed8dfa1b2c49483d1281109de1148277089e0aec37e8f5111b20f4213bc22904ee1fb45d0c6fd17111fb613b87ed04521ac43678857249e1bf47518a4a84ef09dc3f6844f055208a41018b3b0dfa31b453b8623014e3224871827a96771ac448f945484ef08a47b086231c861b3c42b8787089e08a415486fd19e228dc59d80a704ee09545868b5d04ae2c72586c66b20411fb622782290dfa24a437c8c390e1b0aec1e8444f8452113c366c6cd06420c5c77446cd9bde0c6cb26444f8452113c37e86cd0a762e82366c44f04522c3431187ed0d9a1bf4101870d1a0e31841109455057e1e843ce877705ce057c128470d8fda2c3410182290c461be437e870d18da34b46999455057e08848b387a10f3a1cfc697882d066e433c501470d889e1fb458682030452188c37c86fd0a4e1b2c5fc8a7719e61334053876b0d82459caf88c8b2b321c3463f84211dfa439c3b48e5297f3080c293862328aa1e843bb878b0fde2fe4564961b22ce0944563870d07da0fbca698ab697f3188c053827908a609441108d8722ce360c12b8cc688a70fb41f784528fdb08a422785270c462c34365916517f2344c26686fd28122f8c5308bff0ed61b0411080a72be23c7c3f6882522ce192cacc870d1406309432b842108b63c128b3c18d0cd6427c3e195829e3f029c29391670c961c3461284211e3d113e3118229089e45b437e8a4b1712322485d516d8dfa2dea227c623161a08a422782030dfa322461d86cf10ae493ca2a8c5299131abc3588c88889f08a43118b0d0d961bf4a048be314c2303461986b1014e1b3c42b885d0fd620b48b3864b1406195c3468493089e59642108c24a2cf0634982838b22d93c7e8b384509a272dd429a8b7a961b188c72182290d9637bc37e8ae7165a28dc5868b3b014e45f41948d131e3e556c47a91df08b545f629390bb8d9e215c9278ea29bdf1bf457d42298c5e08a4688c325063908a611483650d16121629e85be879b080c9f542298ea61b2c194916f22fa14f444c90bb04524fa42bf89ed250a16cc04542298d960ca434685b70b7e12141e6822903aa363437c8d1116ae2c946f78a40a17745bc44888990df22c146048b810a7642ea8c3cd8d23071be45824f4b83ba3d2a8bec18d2cb614f48ba8ddf229145d634685bf1b7245ce0ef8226a2e3173cafd965b0cd64c146ce91491346161c9cf516fab22258caf34bfda8fa2ff28b6c49308a5459e1f4844e97f3303429a8bf8a2cb300c29a8c32a2c31bfc56048b594d622d455a504ba55258a4aca8368890b1214825515394ba2924a2a8a729ea31b2c7a886f90a6a2d8209fc561262204fa05ed4a70179454637c914aa29f02dca9c845aa29b173ca5389952282259cac1514b8a7614cc67b51498d0a478484f51478a5e1bfa014ca7f18fa00a4299868f081545162e1914500522ee28a2c2210b86081405388ff1c2a3bcc1df8075112210728a1c24704ed4506aca9586a27f1bec5ac51259ab235548928b4c917f061445f5139a042427c13280df1eb5449e2f08e2ba3d238aa892d06b1771447ead2826aa2331a140615117812e38bc88b487990f2230a88bceff1165444e3b492d508c1441e2a18634a20318bc809461fa122187a87eccb508423302875c68721d543e6986906712c5187e3b4861ea1ef152431a5079817202dc00f9078a1db0c046da85be9ca328fc59f80a715d938ee3f28e3b04763942875c685021a265a872cd351ad610846c84a25944a4e0a871d4890d9d437e2998cb88e2719f438986e6a19f195c71e50cb830a476a47fc6b7044223fc8354e838a723a0a774c6fd16191436774850ca17738bcb0c8efea1671bf45ac8b3b08162d0a7f7c7492b4a099272ac0dd031d393e72a8fef1c9d12a62548462a15b13549c048e5a0662392823c0a7196929368238d9093172884455898b121a26fc52689e890f72edc69280a715651d6e43d875b0005428e9d485baa143477c10d86f0a10f153c80980d6a107070c37950798192063a2ecc64f0ca2176421c500783260724b7c42a5806e0a9408b851e9c1746847b78e0b02a2401a115d1a700aa4b44058845d019a4b6201fc03f045541b66088f84a0d30d444cb5061897a593a82cc2270c9d0a2e2bb828b006d2c866a89503164115ae442856a8bfb170c2fe5057830a1572197c8490a7e0cba23ac66b0d821f0c23a50558cd611d2826d5391b39412e24885b68ad715dc2b550499a3a339c2108d0086873f741678151068540e646f932d0c9940ae1c2815112d939c646f902b006a40e2735c52727bd39a67348e6b1ce139a68d68e6907ce46ca735c3ed07be39aa823cccf04ae2f32820c4c71ab5320608680e082a7054c640503faa823362796cd5b1e5a) (q (ReplayFast.packedGroup 6 0x8cc1ab83050d1616ec28285be85670d84022421b8d0e38ca022c6230089083e2e684d3041e086a117c5bb09f616fa10dc2c5045d083e363821b0f0609ac8ef85fb03f6175c28892a6808b011405e8229041e0acc1a486c3128a0da485082e91e8202a428290c9060a0bae162823285d325141a48369038a2cf471981df0b620d3c8348f111366445a159d58d0452011410780bd05d245bc27180a90d9213341b48693229e0b544e782b321de25b417585f31e421a94aba85131e8614248328e4c85d743bc26685790bd630443bd902a841f08a402280bd041e0ba4175834f06921b0c4a283630c3a401c11485df099a02a417a8505061e1a9416385f3126a04d444895910746260443c8e6f26250bae05e82e90452083c022914f0c3a0baa349c26923be5622175c311139e0acc11484cd0d9217ec05482eb2bce258c4b686f90dfa01f45b042b385661ab467142eb899a15e41d183b1164217ac7938969019e034c93282eb0b3e4332054c4cd216e2e94054461d97fa133cb2e95e70bd63542271cf41241e4c1c80242e98452079c02242b38d9e215c92786f914aa2e64aec8b80841f48acacc41e7a7d21d94266853d015351f46558134808b1b2c11480bd05d2079cad2826b0a9e02a41a783490bba08cc1b4830503aa0c048ff80451dfe38bcae08a2b15be490457240a9817a5694135958d0151079e36582e90452153c18880bd2b4a09ac0548045069e38cc3b488911b6a02e411980231c5e20ec0618e02815302f48a780458272177c77f8a4300063e547dc8fc5008a079c13f80e905661e4c3c887670e42083c05489510d990ba627182e9045217cc09c861d0d3a24740c9858f024d187627182e9045202f40ec81390be617442e9914f209a022403088af006d138e11480bd0c390ba62f580bd0452076430e94612bba4894a53838b229e0ba483181950df25644ac086930faa1abc36788571006557445a8d8d09da551496542e9817a08a40ec914f0c3a5774364838b0622564427182e90f321be434986af0d9e215c40183630fd5138e35484c50df21a4c35786cf10ae493c401955d09c62ee461182032a7d1a4e1818d590d2631123f5d55d1cde22d23eaceff14863f146e88f95049249b230ec6c919d6160c3ea40bd8452596c0c685cf017a0e8c1d88dac817b187405e86cb220118763178623031a08a4ac886cb017a153ca5385cf19be0bec8a08e2f19e102f60c6822914921fac11485270b9e0634311862f2b4a02f481c836111de18723f5c18d0fd608a4524c5cf0762596c1d18dac8fd71fac1888229017b23d42e7818d2cb618bcad29225132a450405e922b2b06014c524834506b21df41a390212d560382524c36907825612520c40f2c791fae0c685cf0452188c17d862f2b4a489466f8a490fd6450405e80531b1a1be452089511699292631185cf2b4a337c0c6862f244a08a417d87eb228202f402991868fd708a41b0818d2b4a173c4ca95830c5e188c8a686a105d639f230ed5831329114e3b08268889b2dec74e8bf0863b1b2c972422984520c74192822884ef450c13c42298452188c30e94a304ee2f7c58586f90dfa31f463a8b39170e080c61d8c5084ef2c6430e8229089a1fac31194a32b4a08d437c827716ee114c5588aaf22a6292411085c90f42080c3bb882d0c5e09442ff83e7151d2dde29386fd12062d0a229c2290c46569411a861d089a1fac58c86f904ee149c317845319b614d44818d2288a708a431195a5046a187422687eb16321be413b86cb1672549ca2a82030f421bf43bb87ef19da55f422982509673149c4814277a29e09da58cc44d0fd6187431182292b4a08d40c6889116321be413bcb4d1a4e09dc55a4b198b9e19ac32694192bfd09de5dc82771ab11fae114861d0a4e1be461186fd12063062226c44d0c4608a430e94a30d9e215c92790bb22a628ca366c6fd17611136226862304521874a5186cf10ba20b457b8c1d0c963bbc5018c230cae1bf495d8c18889b188c114861d29461b3c42b95a5046a1b2c0c688910d9a2c641c585cf0fd6493c37c8eed0cd62c34326841f089a124cacb8fee96332ce459d8baa8d9b2bdc60e8a5d181631b45bb461d8c3a14bc11486cd0d961be431785272936240c635495182661a4a30ec9510d9a188c30e862f0d2604cc538838f14dd1a4e4a592870d9d187630e88570d9e1a4c3578d3714f1187692788030c3a138c51795091489254636689510a5e2c624a8c6cd17ba295cb268b710c462f9c35786cf10ae200c3f58951163318bc5ed4951871e1bfca118b1917c11b3611489510d622fe460186cf10ae200c366818d07161bfc36586fd28121f0c61246cd8d6208a4311895117f2300c367885d105a192c3178c0f14c2299452d8a2d14b2172477784b5295a1b32607c2290c4625445fc8c031bde192c68b915f0d621b3c42a87a710ba20b442b88030b9212d432b8d2f071617cc34e86f1066e19f437e8bf098071b2c317910897f308a44a895a51806303c0c68bf928e5303e516862314ca0884358864b18c21b3c42e882d1406183c32b92bb14d5300e11489510c46569411a86cb180606345fc88910df232245824c0392a21ac463086cf10ae200c3178c0315ea2bcc1c78d2e980725441148c610d621b3c42b880310ba20b4317864b0c46344c7218c0f1806) (ReplayFast.packedGroup 6 0x2a6452549038dfa30e247fc8bf03b2134eac68028895b105c46f84d2873b1524364875313da1d9485b839d026a00c40158117054a21cc2c584ac91df14f45ce48bf9a2200a245ac23d060d223e37a83690b661a323c9c5c311fd1b8e1898ed48d5b090c35644278916109a094c4d102510a4614886e281eb03d48f547139eba2532356c46d1881039e0d580e68d2f1be449f42f78d625932039c52f12a100a6014879305ee1ab417d907100e637bc7b082090dfa2c74160888e80e70bec83889450ae238cc32b8713040e1bf4039888f0d2e1a641608cb31992177476e8cbe911f537c0bb8d8280e72e540398bc48e27192c8b68205144a1bf41e5c25717e10bde1e5879300521c4c17b88631ec2537c37e847516b90bde10386fd2a621eac0bb82cd0f421e6c413878b0f5a178c2e08695111e22d44be859712fa15c444f833705ee35946648c8b117e2b1a45ac8951a5a2b144ff88af814e0954761488faa622e54447866b08ed1c4e1e58def079600a43c9916d040a1bf45f88be30e2630cc4be85970d7e29845f882f7184a401c32590a1030a095c83e4713a0d620843d3881b0e2522566458a951b05223e5c48621178d218e15f82c1160d1fb619483688f2700a402286ad0f260becb358dc70dfa2f0c6d38d2b158633143f6955e8f271ab4014804508ea1bf45e18da71a562b0c3c987ed9be6029c9e846ad805207641e5c029027a1ab433383cb113e25f4338834d12b22662356c0450d9600a48838902881719ac95d427b8d96081c90d86fd22d20614a674029808a00a413d86f908161ab4a2487ed0dfa34cc431882b0f4a0b4c43cc12b27d1218e9c189f31a7e34ec36387988fdb1ab413d86f928921fb480c86fd19de218c41587a525d23332431c6fd289227cca868d870c52273a3f6c04504f61be420586ad28921fb441587a525d20b4c0968a8a8fdb17a43f5c38b0ea51ab63659409008a09ec37c840b160a30ac60a8b810d961f6c3c18ef70d5a20ac3c6827904aa2fdc12b864b1c0a0d8c83386348d5b27cca868c450c523022205c40b0d5a349c55387e58a662542356d4490fca1fac3d088270bd21ab41ca8b4c8fd724fc16946ad911e1ab41ca862922491f965dc8a55072a04cc7c0440b960a308c5c08c15072a223c41488090a660e54a64840a8fab1b2c31a427b808a1b2c68487e5008a1be43ea8bf3159e2f3c61f8b6704061f6c09682d300061e843c5827b04f218a487c82a9121e01f468a47e5808a1be43ea86cb1a122fcc5678bcf187e2d9c101863520ce075409691ab034d1f6e6da830109091f565678c3f1aaa3a4c4a847998f96449a362c36522e900a63628cf1008a00a43628e010df2406437e8c391a66323ca2a86210f42362c3c58e0504aa3b0c0538aca8f27369c618943b190d1d9e74c882a8d8b1b1401480450df22bbc5b38b17160a1ac421488570d9e18a429d8b368d8b1d9c01480450c521b123b3c6f9008a1b2c19481390ece30ac3c8c93f1f111ab61ca83911d5100a601480450df23804270c6cb0dfa33cca0481911b0d00a602286f900522d9c5b58b17160a0646a248a948053011437c80290d960ca43b38c2b09c218d4293960121da3bdc25e81912216420435687830f2204ac14a8f9b0b86112c69d47919f123b7c0ce84c514fe4fec569478394d6029c60a46ad94aa06743564767987e2f3c5678bf3025a080c7c490f51ded1ab65e98b810d27170c14a44e1a1ee4432014c029008a13840148c99008a42cc01486f90d961bf4679940916762f2a270c6ad1c02138474b86f91d1e51244f944e18df23a3c61589f280531b2c02280290c6a13842a1869289c31b2c19480450df23a4c7488c35027244144f98f89105613843d28ab518fa3a8c6114693808a04e4365832919321b3c8868fd110ae224c1818a431046082483591828a57512460443bbacc23aca014c38b008a00a429587828053011434983bb076612f42a1838b008a1e4437c804519321b2c194876707660e2c74891d110561e943c99449287600a4638479397da29ac582914518290eee1dd82348f231be464a8d6d159e35543f68c3e8f07326436788571046493c70091d121e631dc60e87db17651d9e02288952b4e0ecc1c586cf10ae208c2078fd1112647441814693808a0ecc366838b0a560ecc3668c9907161a4a366c4bd2ca11a4e367885710461bf4349452b8a561ab6365882b0f4a1be4745967728121f6c684452b8d2614ac37c91248d27369c2f48d808c3b1abc61d45d781d6375a2bcd65b031a338410744e38b9e194c66e902089a71b2473e87cd11dd062627486ff03110bd64c3864c85d31f9471d8e2885671a8c43140458c5e188c1598229008a149c36580a920250ace11481d90179086e29d89ce841f0ec41d18f26817b086c0228527017a08a415995af099a02a410784f0856708a405e821b27d21d943a981e7026a00ac107421ba2a2011631180450452086c15986f92b020ba43578c6685d31b2c37c86fd281245a45408ccc856708a40f38229008a0ba415995a5057217cc119835700910ba636582e904520114a5384d30436153caee82bb0572564411982f506be07840e0830485eb006c17a44d385d2577402286cb2b22153c1b382290036086c17ad1690ebe158406b42e985d20d9402242e98566529c02282290572)))) (q (q (ReplayFast.packedGroup 6 0xe2c183845d1a6202bc9528645130207fa52ac31123b204e4525c9692c4a05160108a4a807b0c4431386331ce200f49a9835f028900f692687710bbe084c01e8a1d0622493431986271ce23d049078a6d007a29541ac87cd060929b62f78a0506b2051252ac31123b20bec32a803d0c4e18cc73884fb06b2483c92687711e820c448ec85270bbe0c140a2850512ca17f41c58467060d17f609c85df0426240c80e92ab031113ee2ef86fb1b4d00f692687710622476409c86270c6639c417d85df04261af410e92e712d229240108031006a001c27d84d5276e0ee473986570d0a00f452a89ff060624fc4f986b313c217f252ac13913520f5e123824b1b8500f609c85df0426195401e89ff07ae290a01ec1390bbe084c6d389a917de15cc01e407180e238c2525d2671bb1292692a8968943b2874524424587660c1c8788efb217243ea0b7d0a7048a381a0acc15902de376a524cf3d1c46387a520c6fb16092876123823d049638d24ffc0031f0a3e3c7c98f8d1822312245ac3b30e061d6c45a872493bb13fc3bd46ad9f0e36f47c78f930d5a3e0a4d4ca4302d225b24b8c3570c9e595c0244969846655d47e64947830a30b2493c2c72b69248e7f48946921f1bec49f49059fb63f7c6e48371059500f67fb8fed1ba63f8c1b6803d059505160a581c5028a4332481cf9702d238c2450c16f02ca374a268d47d09a11616759843e88672f240eb8a52844f0384113922b03f910b62c2842d0c090f5e4b6815d07090e262ea83d708660e221cec39d03cd0e261cf83888f0b208c4f943518412228210aca0501c248b4105409981320d442ef801d005a08547b9826c81330d442ef801d005a085406780c5012e00ac04c8785260204d40f08a17262522567e0801886a3563444a83111c660d2459e835110823d2c1b4489586461bf43f4c32515f51e16191832515b51d4621a922711e6265401092d08e0f10bc0fe467f89b22412339c04d2712166608284668b23036c06e868288f319ac982822d0dde0744502444d898e249a1e5c5992b9905b60b68e58863b166433f897085ef328439e41ff83fe00da13dc53921bd0646109802882ef34440bb819104f611e20c8c27b05ee04f437c817704f6240c0c885c51352593437e8b7b14c22fc4708831d184a06149dd86570f090c7618e86fd099e0f2c42b86cf0a4e21221e5c7af106e11343839024863b1bf41e58b7a84f7064444c831d02ee1be413d8b8f143a316218ec191113226a40bb86f9170212dc5fb8257160a30ac0f2945f144906460bb8191063a11e623c8ba10c423d8223cd4df0dfa54c218ec6f902ee064418e813d1352177c37e8b7b17e2095c1e883410cae0f4e6d38a24863b457c6799519203106464d4813d032206863b589dc832305dc37c8191034211e413dc2bf0c42537c57741a19516287452a41918bbe308c535893f0b2214cc3668957034105de4d48191027a0f4c0bb827b063a404410486fd112a166e338897d0682166a13dc9a90d96177c13d87130cd61a7c34e86bf0c9e1d84132802100624d9431a44e18bbe18d213dc6f91352138437e85d50cd238146668cef0b5a095413d417787a626a40c8813d0df2177c0bb84b91d4a1fa40d086b10a761b3c42b924f08524fb40968a5082ef06444d484b707a604f437c853d286254a46dc81df041612240b6884122ea1a343f48bd70ce60afc10481771b2d162625b8a7687a726a40c8864b07a6457c24dc6c10e250f4e4d4813d0df212dc24d84b907a6215c53f43d397ee29ac411875107a630bc0c2800087a716241e986690716474462247e594a225445da44798fca31f20c8c19108f2243c49190110bbe082437e88951a9a18a403981a0924704f437c89a9124625a44a1901892d31ac409e842910ae1b3c4a186cb09c218a46864923827a26a44a18cf2921f064409e89a90c96250c8af447992d239e415f86b10dfa2aac5258a85121e082431494391875064623c89a9096e1be4491864b25f21fa435893ed0f4a218436785272a4a423c31481911b2d1fa63f48c9c924726a425b813d0df2444425c893f0b221f945dc8c7d197a351c7cd8185071650cc91a45918936308c6178533124512e625b8591260a07741af84b88b2350d425b866b260a4b7c2c883410572038223cc5df0d9626a437c813d13fe29043258ab114f62a1c55e853308f129064d484b7027a1be45208a4910ae29b43588a7f8d9e149c53bc5b722ea16fc15c82bb02da082a536ca6d14e6291453a82c1041214cc1e44a49a49e10a452193ed148929062058a6a93ff12dc2c489b315ae3d2cae249b38b1219a44d94589896e16247b983410d1a082c216884089db13b438149b3896e10d42319227041603ec52086349353177c4a6498783ba45ca27cc54909f1228e32b88a289373a5424d912292d31bf4530494d842609b217ac6a305e923fe1ca84e6917f081413c481f8baa26a2136c26d008a00a447f881f0642371a40fc04504da23fcb35426d8052207c19088ff117e09b448ec6cb20e2502240fc8ff04da22fc8388cf089a7170c40f8825257a27ca136c02911fe011426988bf04da1bf4190891d146e2b9c58e808705f62d72136ce330cae1bf46d3891d15f630cc5bd8c0d14c2208435785c3014e206c92f826c923b369c4f98b5b064230ca487ca77158a) (q (ReplayFast.packedGroup 6 0x502417ec31f049909863a49058849b09842ee824c8247477c323812320c509860028b03000a09345768b55005e2d943118b691c660bec32b8b23147e4b1c5b6424d800a211a122c31f1825089e18f8b7e828b0c7c61e40cf83da337a002c62725ee0012031ca17047a1c9201cc061134900169268311000a0d244a2834f000f14141254005862218b4926802f0a8204e40a28005048a0d5c15c868b00c6092c00387cd019d0016017862d249a00142a08893027218cc186803902970f5c126414598620c7c5ac40cf8a0a224c06781450b4e38b20a2cb670ae62d4201cd13f16cd001618886bd0c6618b4926802f1ce2150409c889302960d641ab800509aa1f34b148a490566144c32780770fce1a141d9830906223762002c3110c5a00bc92685411126052c1ab8347068a089c066835902721af4319861317ca17f400286a30d4e13fc0a2830a800b0c44316802f249a1504449814b06ae1a3435e86331ce249641ac81390c6e58a452485250ef60be42bb842700720bf400283b304c20c263b488b513fd09861d98a1d060e24120a5d24d0a8204e431b83110c5a1af40a582450d0e0c220a5d24d0d7a00bc18883691e82483c3b8814b0496001c27f8a1d2c6609845744145828a337a1f8c3a1075e2602184d65712e237848254305876213ac1d18812819f22847bf4099896e26da017c02f0132033c47482eb863e24e213bd4130bd1091e7708257104228943d686571c364e8a120d233034d085e56a81331ab507f66ab813315a107960998b4a82e72edc0998a52819f07f40678217013200bc5818b7f040a177c1098bf502e6192caac81e5048204e44328f850e5a3e0a0b9c02f01322fd46108b0316fe177c1098a69027221940b986c70c52178403883bf0a620e4c03e88fd0fb20fc20b9cb03040a177c621863520d620a43aa85430d9a3e540b98c2c842f00bc04c80cf14d207f45bf8b03042e192caac85c51dc22084415881d0f1a190413b841f013e029c7ac8c12842f07f40ff82170d8e1e6429e8588842f00bc27041fd819e02640178b0316fe08140fe864b2ab2289472f940883fb00bc17d9408819f033c18f81fc83ff12f42a486c520cd07f604c802f03fa2d2c0988aed04122c8c2b786110f461a542e1880909ce2da41c98629166907f60178099147e04b45768209164615bc3d088270fd637fa067c02f01320c7c5af8aed147e1bec5b782fb16da0d445914071863e301a01ec31f186d00be0ff803d003a10dc12385df042e03148fd80d301a200bc016831111a60ee4313823307b22874343868b1c6607f49878e2d01a6033c2cf8071063e169c4944247807a22e4461924d0a4e177c18891d9119e04c446988c90726210c98088b2843f081c1028b74807b00f40ffc311081905be37d8b4c82cb192c103816482bb2fbca3b820516f105660ac8e0702ba400a0b2c64b04122baa01ec03d0bbe084c926831103fe018c12286270c660ae4343868b1c6610dc09c821f048e0c7c6ec81650a0a05bc48186dd1871092e35e8c5f060905be282800700e238b42d4816e800f001c119421f8272177c10985270622087c6ec85610a0a240c0b287f30dba19520b2d0b102ca3e62123c1390bbe369c38182050496075c5218dba848b1af47a0920f06be462c18483050c4e0baa0ffc03d0bbe084c926831103fe0da41a486270c660c3421b8139089a091c50e82452c4a1e02226c1390bbe084c2938311043e376428287cd13ba240c32a85c1203a178c37d86db10422d3c58e844d15f5087e2ef821f0e06082457b864b12ae2bca186c0891cda5542123c1390bbe369c3818205048e075c5218f6e83ff00f42ef8213249a0c447a08771241e09a43138633086e04e40a5830d143a07fc4b48021006a001c1dc89af07b20d1c0f0810913fe40ac521430d86223d049078627249a18cc01e8437029609a43b885df0426149c10f84fb10da0c3434185dd0aad052e9db8965004208cc0a5486d8bbe4934293803d0c6610dc10f83110c4e3d04134920f0ee2084c35e84fb061a0d0434681e114da052c27e8a48861b0ecc18390fb061a3bea27dc1391352134e0018c1104e63eba21bc31123b109367c3824d1b79087e7b68ae083ff04e410282470496290c6e141fd840a08f4103821f16e900f631983110c4e177c109924d23b204e401e82b90d0e018cb2b81fd02962104217843700360ecc03083571302511a0a5c34702960c1201ec03d0622476409c86270c6639c417d85df0426493435e95f906d20cdc1a281ff09f613543e696331492253c28990cd143a193c03b93910ae21da48488e6d0cae22d44ff8303127e1acc269886d0dc913ee0ff803d062257e41b48345044e03348ec81390c4e18cc73882fb0bbe084c92686bd0c2617f427d8a1d0c3e1da48489267116a285c010877d13fe24fc37d81cd155513ee09c831114950916703824d215107fe188803d06d20d14afc91d9027218cc31386370bbe084c92686bd14aa07fc26a87cd2c66253c2898077272237643b488b5142e09120ffc3110c4e18cc17d803d14aa57e41b48345044e03348ec81391ce218dc2ef8213249a149c35e86550c26167c92c84fb0bfa07fc30f876924ce285c010877d048917f63428a0503fa1764816904a83ff0bec32a83112bf203342cf84fb0bbe084c346810d0bfa) (ReplayFast.packedGroup 6 0x363c5e88077192e310c15f93e907fa1d4a0c0c07f1b1e547c03b8c9718860afc1348d39034e06046ef8d7083032f445688c4300ee325c0c0826999a601fc6c7951f00ee325c62182bf15a209a48888d71030a0a1c16887bd0f450a1e0968ad084d3310c03f8d8f2a3e2b4403b8c97057e07f4168879b0f5a334c50c84b9136636646b8818525c5069e2218d5703fa23ec16894130f46179c0c1c8091e19028e13f80f480ff028c6b88c4315a201dc64b812d062a3a8c3d18809030601fc6ab8cd3098e491c4ad8a470a4e21a20c1cad100ee325c62180a31ae22f440c0cd39014e48d40c28cd28147310c5688bd100ee325c0519585222234e40bf948281472f446ca8cd304ae01dc64b8c43057e2b44ac2817f066a1ec43cf8ea280ef2b4403b8d3917a2029c66980a30f461d540c083f3034e06146b8818306922df40eb8d848307334c56880771a72060405187a30eaa0fcc0c28d7102fe366437d95851b090606568812d1885028e5e88cd318860b04002949116d101de6698c430302363c0518ad1000a547c0c180a319a600141348d71050e0ffc03b843502fe1584352869d0ca24b2419b9545061d09a6669800525d21e6c91d80a315a2061496482690ca6107c2ad85710dc225146cc4269800a334c97487a1104e06046c785c10bc506060518d3117a22da45688cd3000a310c10181810307095490d817f030a35c421a93a083032da40028bd11886557c3cd923b0406173c50c82f100ee107c6b8818509c215746ab84c5126a42947db89c881472da46698d9517a2095c5688c430f3209a400285890406557c8bb82ab055a486c3d0879b0b8a172c0bf81850302060c3c588330f5a363c6b882790c7e18bc21889c7013e028c0ce841f2aae1194158856d075e3c947da47999b2a2f4432b8e331b32334c00282570f324ba43cd86df16551e661018b688f070d5c346426998862b4413482b9053e1a3425b84b31b0a346466988d116d10fce0d280a717a105a61f9816911011e06449817710c91dee31680188ee31adc3598c9e8e971d2c52c812f17f51d2e755812d151d1c966a28d29071e340238cc13304ed1c1659f8c1304062eb236ec5632bf90b5e1b7844905ae53ec05546db89062e6a362c4ef2b4d13ae27583b88d0340ac269c4d320d91976010938c884b197421245f98a9e404c7e843cf9e260f3c8cc85f9225505ce0b98b7e8823443c8bc82731e450abe15784108cff547432a42af8caa0abca8e8b7e8cab2d941578bcc8c8f50dc1684613825a075c4ad45fd867619f22f7c33b0535169e12b89b525e1162610189ea8ae73efc7f5456fa60e17bc2d98fe505d5155e3a9914a887f30249748cb0858b0274a0c843f0872173c06f80cd01ba41643a49419087210fc0c68549058a0d84ac142c5819a173c04e80dd20b2037c13282c52589152604e85490bda498c21f82618872037c06680dd04c11526abf818d0c5a18bc7ad80cd1ec61eec27180dd23c2011431188df02460084018814d065204d42a482b386522cd458a8b031ca20c54159454989f60d946ec45398f062e0229bc9930299049635481f3024a26ea1c3c28d070d0f1e1e387190d190e1e29b8379070e14e42f945378a6e10ea29cd2632b3214dea59848b0de9144e68c8d210cb2347227fc6230c5e237a079c0f3253913ee50e8d8c843f087c4f24123824644e2273cd71190608845aa44e1826606142b792391ffd11ae29c85331685113621b9511084503a60748c04886f11ac22291f8838b070c0e2918e81af05aca03815f1e75012e06b8f37086e1d2c02544379e6e58bc6dd43d787ae40c481a8ebb01aa40ba1ebc15b21863b8c85e80d5217d0e762d883c10ad10c96a9d898502d605546f2430d819645fa185c2a12c0e48fa182cdf503320f943ac42eba01a398a16ecf191b560f8478b42b39e3236ac1f28f1c805f0b740224005800a00bc159832505d50ace45c832311d100be316802f000a24b418f88dc85172b346678d6b21ca29340c2908a848b19648e64227848a2cfa0ccc19920ee066476b8f64807300e42f940af829202bc4398232815f1b2449340718d8617ac1824005800a0764ac6800503b201c4311830c80e30c343178311000a0c341ce8139061602bc36483d7095a0a2c09c8865044e0c440448dd90ac202dc00184e100e20c7c03e8df514d10a2e15d84c1209a08bc2dd85cf1c425064afe40af8d9212dca8a9529286a08bc256858f0b1614140c9884113320acc226881906d21aa41a284372ae60b1408680af05150c2e1888005073a04e41eb8865044e0c3418583010006138418f944318250c2e0ef84b70c5e0c2c10584ad283211041b2922a89c328fc0538b3e889b0b1c33f443781c212bc38285ba884f077c25b83ab08ce0c2c94d850c87af18b4186c005005e0c442068144861712dc4c3868080ff14f403f403d985a29a45bf8c1317ea192caac90ca800b00f41848004807b1bf4002c03d000a00bc3178144844f089c5764145828a2d9201ec03d06161bf4596832117fd0c2e01e800505fb01c459a403d807a0bf4184c3230fd10bf637e803c849b10d4b2e403d849a001401e8b5e849b09342ee8308849b0934002830905fa30b45bf86c31c66251417d86570ae22fd48038a6908a6192caac807d0a6e06148658dfb211a187c6094309800a))) (q (ReplayFast.packedGroup 6 0x38c00492b70fea1f440b8849d02c644cc2218f9f079e01742778379263d004e047806b01e644c423780bf01c60a146bf87f50fba004c62381bb22520bbc842408580ce44b40359135017e03cc89880fd01f6448485a8085225e02540929137050a03d2092d12f06e203ec85a80fd224203e471b806b01e644c489a80bf0cae0dfc092912a86ff11bc0208437088a42543fc87f700d209243e487df04fe0e6c5128772824b44bc04a80fb216a03f4890806b01e644c405f81250146446a092c05901fa03e40799131024a22b401fce3709f600fc8704085810a049638e87ff02490216079913108de02fc07180850945049605f80f3226211bc092408581f642d403580f3226211bc05f87f90fea1f440428dd50011021607e9121050a09fc89b911b0c923b4c07e912104fe446c142913701f238dc07980852261019e0799131226a11bc03383ef225e0dfc2048f0301f203f471b9121050a09fc0d6913722361fe44ce92cd010b1164399912b09f60212204d13501e644c423784090e521ffc0d64409a26a019c1f7912f06fe03142048e370206040489090b5050a09fc89b911b133a1924221921906ea27148708f9f1d0e07bc742440987de44bc079913108de108c89081070811108e1bf80bf050a09fc0d6913722361fe44ce92cd08861db41558844881342d403a840887df03cc898846f085e1fdc3ef83ef2242041c081843087df03cc8988283050a44a489b83ef084615442aa8ea1210910be05f80f32262038c24e8447088a3c0c89580fd22420a14217406780ce3c0c07c80fb086338dc85a840982e2125c143c509226506b605f80f32262049607184a280cf03cc898913508de02fc071808f024a408c03381bb050d049604780f3226244d423780e3019a032c0628125216a04048c58e37224201942048c47002642140d69128885f02ec89b4409817e03cc89880e30fea12746bf844b226e0fbe05d912a87c738dc01d912101e644c423780bf0196111c2eb909504de13ec148c7492235049689a81b1011e03cc898846f017e038c09282878fba53bc3fa8551093a110c2238286824b075405f80f300ca38dc203899b0a1216f205fc0f3226203341ed80bf22660fbc1f483e31c6e44ac896810301f204041bb80bb22423c0c85a91370b560a142049135024a06c490482910a22019c811440981e644c405f913307de38dc1f1912d020242d41f9c51506a7056c81143519f3e0fcc897412581e644c405f913307d244ac1f78e3700a60f8c896837702020334932860d0176040c0928368852303cc898846f011e038c9bb94ef0886111c2a88287a3d244ba05fc40907b603cc89880cd017e02ec304912b0a12140414388df204644d408180f9020244bc4848ed900ce448478190b507861c7c3e2881700121dcc007827f0c6e1b649c5911a817f10241ed80cd226e10bc89a8431225649941bb886f0bea180c306850909fa408c03381bb06a202fc8908107092d049606480cb018a26041a940bf8192032c06282a9017e3c0c02c80fb13020d4c1b440bf81e644c489b8285055244d40dd806708e2038c066808f1d7a0a443e391290cc218dc3e0911b109a02fc8fe812509f50d46079913108e2038c08180f90202448478190b5050a023c95c8350886310bc89a80f3226211c407183eb1c6e040c07c810122423c0c85a844b078616a4250442f8a0210261ed80f32262379c89683dd2b2244aa1dac379133a10ec1db911b0c6e17c482f90e086a3014c1e18443088e44bc1bc8351076a13bc7cf43c386ea4b5c870435186a20f0c2f890e087ff02ec89643f38336421408c8fb085e31ccc88d40f381e6042e342913681e7041408483f3226603cc89a80ff8a0a125a079c3f3226603cc08591210cae041471b806501fe3c0c08490b508fa06c479a87d1079e21c4082810905e10f3e24b8509079e44b21fec17121690fce0828109216a05c471b42efa04606b608f900e81e7041471b8109216a0ac4177912d08f6042c8908285020a38dc03280ff1e06023c08490b501c610240d693190e4203cc02f85f119420d42079c08f1c6e01943ee878f224213ec07990e0835b042485a81b1035a44d4282902286a30edc2f28443138a3e7a177c10502120bbc178c509092d0bbe0828e37021242d4158c17122650a1e71b91311bce0fac932912a84d327049744241800a05dca3c41fd946604b457b41a7885e4e5484f411d9fb23d9c7ca8f7d1f8a0bbc7dc409f8626581203bcbd115a2334c62180771b1e027c1a88d94813f07f40d38d3880ff1d843a4407783fa34e403b809f023a0eac23384bb00fe361450c86fb07a2366203bcc4315a201fc6c280770302325a0fecc4300ee325c5688bd100fe36140538181825a3a8c0eb8240823b310c0fe8d570302363c08e82691b2a01fc6c28bd100ee325c50c86fb1b3218bc1e88d19068214a432b8b690626515466987a3120e169a134cbd10302363c0fe8d5715a201fc6c28d39014e18bc68c84990a520e3ca5584e8823b06046c781fd15a201fc6c28bd10b9e069c69c88f5014e000c6d4811b023a4e04a9e41a780fe3614a9e8a19128506060fe8077192e0afc03f8d851432547c0d382d11a721e8441393831b2a1bec4a18d9880ff01dc64b8c43057e01fc6c7951f0302365413481fd0c8d09a60c08d9500fe) (q (ReplayFast.packedGroup 6 0xcb2034c03f00121a9c2b4800901924e42007c00f225d019e22594fd20a1014e139826f21c2446c0f88264807f014c08090b5007e44b4280851506a644ca01fc03f225603e4781804701e644c4225876f0f9e1f7c39080e680a700fc89580f3226238dc029912d00d2141489980d500ce3c0a034c03f225603cc8988e3700a644b43b787cf0e4201041b682cb019a032406580c5092e25944bf8f0309f6112c0d640538a0214540ba403f81e644c401f847108da0ffc89b403f807e44cc28290232122002471b81511f3e046c362403f807e002429380531c6e05c40ba816b216a0be49eb8f9e80a7149c00486a10d4e02fc0799131018a040c0808053224242d42d580690a420ddc1fd89812aae49ac2fa86d90dda199489b406980121a8435382f902421454a91403f819a032c062912900ce3c0c01f90b5020225fc71b9121050601a48998085036a42140b584011f3d021671b803b011e002405f80e30e5e13ec0f8821880d344a406280cd019600fc85a897f22420a0c0338f03020238dc01d8065011e002405f80e30a021414896902303721cd439781510fae13ec7cf95e903e2046c4dd912e807f075401f8e3702060da2033c0f901f638dc85a803f80d20ac2004c0672266021471b80091e0603ec1fe4009810a38dc0339133001203cc898803f225605d406a8515225900fe08780c5019a002406580e9216a25fc0428e3700ce44cc079913102ea05ac7cf81170a2e1454287837b0e7a00fc896410f801203cc8988443088e112c897912b06f25834b1880851c6e019c89980c502ea05ac7cf805d021e045c2bb410f8192031402e81170a6d03a60428e3700ce0ac2042c085225a019c8998101216a0fcc004408581f23c0c08090b500ce44cc00480f322620314042912b00a603a42218447225e0de42af960d2c621b742a89085033606ac089818b021e045446285172045044e3a687ff0f2903a6079913108da040485a80672266002405f8c4d0ff21fdc3e887df0e42435c073c0f91e06040485a89c51f3e038c06480ab023e066c2a8800b80164212042c101216a03e478180f32262112c8818c4c80cf0024033912d01d23c0c0428125225603cc898844b0206448405f80e7226e1dd43fb87210785039e03580f3226211b42258113225202fc07180e71b3e168424e91ed0edd044e08090b5020644840478e9f0e3e0f0a073c0f32262112c1b680bf0aa2039c842856317d244ba073c0f32262112c08090b5017e038c0cd80e708be043c08984df2c2a3e7a092d091010b03a478180f32262019c8968009017e033406480cb018a38dc09290b50b6225fc042803f036244ac20781290be244bc00c859f0aa22fa20d8d0b501e644c40d687230fa21dba0d6c0c5019a032c4bf9121108a09bc148403fa242438401f931706e904a61bc840f0b62017c2f8944f0bca006427583b70ec61414aaa8128810b031406680090196019c89680e9024a42d44bf8f0301e644c42218447089644bc8958379035a4b34042803e835b110c00480e91e0603cc8988447225e112c89583790dba4214b06855f018a03340658067225a049485a897f224211b403585030a0a1aa4811864503663cd489b412583aa03fa08fc0e301922714055847306a103a600480f901f603fa034c50502ae408a033c501001303cc89880cd226a00242d19133002644b400bc4030a0e13f41c040138192032c06680f3226244d42d490b512ca3c0c0808e370076041c89085a3226602fc00b912f00ce110c2258013225644dc1bc828500d2125427d80858be2103c6724069a262112c895912104e609bc87090152235019e00b912f0192032c06680f3226216a485a89651e06023c0808e3700ca041c890846f017e019c139826f21c2446c399905b226e18dc1428c1f212615d439387fc80cf032406580cd01e644c42d490b512ca3c0c0808e3708de02fc07196651089005e07991310b5242d408391210192032c06689651e06040471b846f017e0dc400b8e092d361c8a00bc0f32262111c05f80e3019609cc13790e12236416c31b9668801344d4033912d010a3c0c00490b50202041c00783e3225d003e0808e370076041c890800f01e644c423780bf01c6004c24e90950fee13ec390884504de0bc2009c10722420404047806b01e644c423780bf01c6033406480c50886112c07a89d92256446c1bc8f5b04fe10ec31b80130efe4afc99292cd26323af401f81b72046017c842811f0a6d004e137827f00d6097c82f81e3002e43844dd840501d206dc0dd9085023e408a004c00f011e01ac079913108de02fc07180cd036201a400492b726321fd400992bf093a38dc22184470896040c897912b2242014c20983b480d3003c079913108de02fc0348e370206448413f911b035a1fe43fb87d10e420494af4912e824b03cc89880cb0c9203d41ba905b21c103d6221844b133a0de4895406981e644c423780bf01c6004c3fc84a2802701d40ea80f322621f440b8849702c644cc7cf81170ede1b14895400f80d603cc898846f017e038c89b80132242041c85a800f225e0dc4223849d00d21fe43fb81250fbe1092007d137002644840818107216a01ac05f80f3226203d480f87f90fea049440b865f001d0bbe2a88f5a824b02fc3e8968c81eb38dc85a81b1011e03cc898846f017e) (ReplayFast.packedGroup 6 0x50d425b85bf0b9e565cb2d95fb0206163c30f8c808207033c2e78103096e17cc22c94352b2e16fc329822f0a0658ca081c0cf096e50d42df85f122aa015caaa821081ff284c1c340fb930e1a32078cce7174e2a6c0538cf501e2250460340f9953632bc60392db1a0103d62c185ba81e713ec15940f1803e00cc7db9416819f173c311862f01e217cc06780f3095a03d4810909f237a237cafd8d9d205a1d1c4ba82c481eb03c4336862f0c4603cc25680f5283210e207ac5cf11ee17ca079c5cf01e217cc31180cf01e61a14810909f0a9256143a48fb7233503ce2e780f10be603cc7db87d281e7173c07885f30c46033c2a488f681e318bc31185cf2cb603c48a4959701e6079c2bf853d13da162c33140f38be203c427195a5024503c62f8862d0c5e188c25687cb2b0a569491283c1031e45040e487ec81db0eac1d2863481d71d2c2fc40c181822bc456e8209161d03a661a8b67179e080c61f40e788c655e410540e586322bea071c86519f502fe0028d112b1602ee0028d1116060c5458a40ad825e04b45ef40ab800a283c58440a38ea61d942668fc1073e207c0f34075976201d48b580a3168630640558c75000a189c65c8d4b2abe4fcca3140ab814635245a18c19040a51543d088270c4e27cc6a540a38c5a45ac03ac07505f619ac65c8c7505862d0c051862d0b9e353c18d8c192abe1e6c3d68476814701d417d8b4318ea35240bb8d4f0c4e352c60c876728c501d66a68b4300ea353c60c8203064232e416092e90f561e6c6a487ad0c46564c6a58337010b1724867917680eb353460c82030c5a35243108c75048e32e2034cdf720f6090c83f4067846e1afc7844053a03638940ab90aa808f095c16185ee8087052c7c48fbb04923712020c8651fba134c5d6403f986e2d7c1898c8c805712443769572802716ccaa3400f88ae36d2005c5eb2a690026004800f216a00ac71b800b02ea07040f0802b1c6e002c0ba913302d63e7c08b89308017002c8988415005638dc00790b50012002c89885b503c23d040098f03298e110c1b29121007e21141ba826f0522438201fc00f216a002400591310b6a07840e19129005638dc1b2912105064cbc89a81a900263c0c0728065011e1c7c3ee847d021500ae0048089001610648984013801644c400790b500121da471b801303c216d4899817502d64eac7cf40138ed238dc00790b5038200fc811400b80821684015912d08da004c249800f216a1da471b8de701e20c049db844300b21274895800b0ff101060098769001e42d400481e10382408c0098e37007f054401f402b80261da4009800f216a00ac01fd2e11f3d00ae71b815102d60a1c811401380560024009912b0f7638dc01f840f008100fe004801322561eec71b803f008344cc0ba816b2c6e3e7a01fc009002644ac3dd803f268213ea01fc00f216a0024997913508de004c89587bb1c6e01948908f0301d6023c249803f1bce02ec89b828500821684021929f26ee43842218de8808706ec2849022808307840d48dec807f00ec075926114621c6c38e87970ffe127c05382b68027002400983db07d6022471b4013802600ae00783652169004e0098e371e06448402987c9002638dc8908f0300a61f4422580470716124c020809b003a00ac04e911b225e118401f826f06de264402185d7073244b429684032265014e22587230fc21fe442283750eea09bc8709137223607bc399829f04ce44bc31b95ec8083448471b844b008e0e2c04787d1259a1db427d803f1f3e016c0208043225a014c28885092131014e032902302ea014c60f91370e6e0dac26b85070736177c17b40538376140489a40439f3e04ec26f813680833e7c0328033022e04648118175210a06cc60f91370e6e1dbc896403f82d6054489990230ede142489640139e060024044841b080e44cc06a912c801f00240078e370026408c0a7872b1f3d004e0078e3700263e7c0b39133083600240444013801e38dc0048834801f075403a8171092e44cc284807503aa05c489980ff226a058c7cf8497022e03b4896800f210a04e426f84ef114e44ac438804106da04d4a3e80551e06066c16b845f089644bc22182ed2261003e03a81d502c63e7c24b8117038e063a005c7d11e2500260058f0301f238dc07e9121007e44d400790b501e644c405f80130012446a009c0650126028a004c00903f6032c132400b807e44d400790b501e644c42d4846f017e038c009849d0ff61d740ed80431f3e003c85a80690192066c005401381e644c422580132255010e0799131007e44d400790b50b5211bc05f80e30086067c033912b002653f4055401380d203cc89880cd0886111c7ad912e801f002406680c9019625940838f032242014c00787230192032c06689651e06040471b803b00d203cc89880e3065a3824056912b225e110c7ad400f810a3e7c06480cb019a259478181011c6e00fc89a80bf0fa205440b590232266142489680132bd2003a042c069007e44d40048299210a06dc04280e703e20842073c0c9019603344b28f03011e040471b803b020e44840799131007e44d423780bf01c613ec870876d1f8e09cc38b828504fe1c8489b911b1c1202b407a912e810b041c89080c9019603344b28f03020238dc05f80f32262016c02e84fb21c244ac3b68273262e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca466b411f8216010c3168d251a52131c3118077021e033c69e86590b922cfc3598c130266047c6378221057e3e4208fc62d0086304c3178ce70216349469480050a62219c65a410f8c5a010c08781191a81043e08f810b0c5a04646af838f0c5a042c6af8d7915b2312c087813316523362092c07d1b99046601580150231047e316810b0c5e00ac00a8d0119ea301c17e8a9b0266047c091c5270b71047e6038867195d046ea6986ff0926149c2de411982324aea05ec0bd002a00ac08d868b0b75046e08d862f0c460264346411b8056005408cc6850b7503c6311938f2b4a551205ec02b002a16e400a862d017e02f43648329218e00f472e811b023102f6015810b0c5e046c839803d0086005406785250b0a1a8c08f8685257636d409c862d0c4603c40228201017903c643280f101c6372c03e8e50823f00ac00a85ba817b149c05f81270eb202f408188651fcd046e08d810b0271046e085862d0a16149c311802b0086005406785bb21465134342914f032e1d6408d8045040217b4aa582bd0df229ac55a83c91581046e03b8ad515b2040c122410b80560054085411982ae40ea085c53d0b71040e56a8abf08422a92073c945065102f66d986af0d9e215c92786f9127e0b4c53540979a8a14c4680403d8056005496a85ba8057025c02180cf297a00542c5858d0c46400482680b70056011408582011f6e55cc1b483110df217c42f686850ea636a42df8527127e000c7ee8539196e51bc61d402b819e025c021862d0c4601dc2c69001209a02dc0738571002a072c01e80bd0622001408783690ee20cdc01586e5023221ac2e488370c7a18ec08d90fc817b18b42c68097200218bc0e58043019e188c03b904d016e162c073801501f202f49c58685090a16fc280850522ae219407181391ca20c14705807d14a609bc6e040bd819e010c2b880e70c5a025c2c69001007a072ca5e862300ee413405b858f0b16038434685af0232172405e81030237095c5d68a53177e0614a8341199a7a35d466b8ad517aa029c0c28eda817b172431e8839107e1e7c41287b7017a040e54490fd172e411c79940bd82064ba497893a30c1e08040958337043a42dc88f82a6812f033c02194bd0c5a16343178097003a00b410880bd13d226fc51088e9127222ac1e6890c81cf039c00e802d0086033c316858d0c46046410880448233286451486591441039e80080e6822b001468840e78cae039c085c62f008601141e385f10d1a3674311862d0b5e00540858369022a036c0e7927d0652399427885810095045600a862f0d1a367402180cf0c4601142f883c702160da4ac785af12b21d4c15385811be20bcc025410b9f6e16bc36d8355068a4d8c04540e7819e005432b8d9d0c5a1a34257862f0c4601dc08a85af0132042cac785f1078e04642c980e7141223344ac41198a2640fc07d82eb02060d5436f8e68822b0c440028369134603ec087865916da044e1898c9a821f0014a80410b8cae1a343118d9d008618b405b81cb00ee16bc00a80cf266a40fc07d81030cb234f46ba8b6d15aa2f540c280a704063b12081cb6f1af22b645ec9181030a559207dc64b0cb2312a04cc09924c64f8a073c593069e2562021c015096e577c02140b3a8324812021c015286a188c25b80cf008655e405880e70046122407a84408087005425b9435019e03d42154015802a17c4087836506c603ec067862f06ca0054b2981df0166498ca00958f06c618b405f85f10c46010c08583d9020616d42b786f91752155c78a4103942a040a085c0cf002a18bcb2981df0166010c1b2926328020d8c31680bf0be212bc3468a151076040e39d8ce8808718b431180770c5e02fc1b280152ca617c40679263008616d43468657107603e41b1873a8087005431792630c5a188c03b80bf06ca594c2f880cf008616dc34695570cae446407cccaf1a3a2e9c6038b35017717248bb40438c5e00547db83c1019e18b4931958f017e077c05996530be2188c10084af0b661a1405d93e3008615bc7f28d2101f21b8444d40bb895e033cacc40158c5a005204cd3e307ea0e0c2f940818ba217ca021c5b3095e12dc26d8568802b0d94067862f03ba077c1b18089008601147b984b70d1a0d6404082150416109c2f9915501be0a8c09c86a325b24edc024801f029a0e7400a40818c5e0d8c0218045075604e431184b70d1a3dcc22181df0112077406785a1042a477c37480df0546026427d80bb1bd6212c3e68583095a0584821868102a606f48fb8adf06762b72021c62f017e077c044862300ee077406780fb00861a3425b84af0b660d6422d95990206020427d92e7021640fc289807d0e85042e8bc910f0492399a081cb6d16de2bb405d86590821010e311862f03be022403b80cf0cae010c15184fb16da28fc5818aed164602ec2e4812d0b4d010e067862301f6034431781df01120774341895d2456123c021960709f6039c05b82b280870774067862301f603444ae862f0d06124491585b7091e077c04480e7016e14f492c893110ca038c0218e5081a30344069868281f703ec7a581d9027903ee1ac888e819f596c06784b70206042c07d410fa7724552085c3650207040c2e780cf02164bfc07e85f3075e02c2085c0cf286a069cb2d85cf096e565c085858f01c1042e15d8103819e) (q (ReplayFast.packedGroup 6 0x464154807d04a208741108be3064e511c27d877d009a047a091c11301fe30dc319862d01ca2bec5ff8c3118662dec091807d1c29048e08c82a9022603fc61b863311be2dec31682131b4e039457d8c3301e608741108be3064e39dc27d87690c92047e1b98ef6823303fc61b862d1862044c6198b7b15f641ac41587791b4e039431994f117fd03ce07980e5800a03945f140f381e630cc089c0ff0c4e30da079c0ff186e03cc3168c3081e7031c3258b7b04ae177c2e480ff186e2bec6d3906b144a208432b86590f4e206c61c80f31c662f8a015cbe30bbe17d45bd8afb1b4e084c11b8793005608841ee90e881ff044c8af8929023219ac586909f128603fc02241198246192c1848a6122be047c61986af0d962dec317811910ae1b3c2938b26823320dc3d785c90d5e031c08c8e1104ae0cd4427864102fe0614262841f0ada3092091cb7b0c960c24530915f023e30cc3658c0d008a50b4053812302320ca2091c0c72b1e33f208fc623186224740bb411b84ae1b042cb96590de6195c19b834d2b260a6c3d985c1106642b431f93911371044e618811302ed04660638b7b1c66195c357800505f6192c12b85c90c7a20e442c86cf0a7618bc5ff4113818e177c8af8e330cae2dec17d864b04ae0f4a052c4cd0712207a050c421030a256c30392f1035e1e843cd87a3106648ec3d68755097e156c82e81a50d2a1324265825904b60294050863b08fa4a22087c5cf11ee5064130410b8582082497487a10f3620cc3d689190dbe564a081d661053903d602680892b221662079c4b5298219f2063c0f317e2031c31986290206331a079c0c70c5e33143148cc70b862c743198ccb000a2fc45ca821301ea00a42938295025624bc13d40c797e2031c0028c5306262c72063ca85018e044a067cfcf0daa3fd2063c0c700ea55844a88bf0818f2c745f880cf17e2043c665810b018e001408c8cc70d5e1b3c42b924f01e60b4a08cc6230179031e0878ccb163a042c05e8c530d620c6c3678857249e031c66385cd00f20804a1d8bf0818f043c58e80c717e1042e08581139996043e31680bc821714ec6534103818e2c7205ec0bd1996329c29d8cc502ee2fc45ca80f5800a1be42148ccd10ae41c436786af198d02f666280bd0c4e331c5f88b1d040e0014542812d05a61e84413906b172903ce0968a8481cf0e441038f790dc5031e6658c5304421ac4189953112e625dc0bb8cc501ce1cfc17381b9172a51543d08777105a1be4ab182ad05560cfc3df80c70e62332432d8a0281cf1c443ce886104021b3c114852716c618bcab040c79996314c11086b1062654c4063833705c61e74067c2031729031e66586f9051a333205ecb1d17e205dc6658627198e314ca9883132615027e1038784810725e42c38083013e07744d081df2b9e038204fd2bb013e1304ae2409f8b0e020c504918f013e039c1b4409f8d125712041c58701ba020cae2847f0c09020e18e80dd019a037c2c38945085a181405b847f0916121ca4b816d0b6e1bd434f839d06ba0d7c018801f0472027c0418fb704da03ca04fceb508363edc13684fb1ca2038a04bc62900ed01e68528044808700140bb402b8dce27848e840158056010c00a80cf01ea105c2579598807b00145b681130c9500ae08c80cf0c5e042c03c802b012e001401e4097819e18bc0858079005604643258b13007b507c32586f91aba01cc68f402b805604640218079008a080408586230c5e00f4ac686f9012e30546048bf7185e308c0c28800812f25446ac861d197900ae0158015024500f60218079008a17c410080bd0216188c01e862f013e031c081810f0a5e046c5518a3b14f229941c783210d62217c04b411b8c5e188c03c8043008a080404f803d021602f42f880c70206043c06794611be2172408d8a2d14be296c52b8421071e088489e411b80f2010c02282010c5a02fc357852f0d9e30ec54188571006215426386ff287e0e3c538410f95222a5c52c8a6f098e2362081c02b1289031e1df8a8f153e28cc5578aa914ba1abc2e4842125760c8432b91190c76149c147409f80f2042c941804300f201142f880bd0216188c01e862f019e027c40387ef1066232c06386f9153a2b0421094d308a2124c1f294610789031e1c78a9d152252d454b409f813e232c1c7931c813f1be44a99160812f2a5c8a38aba80f3042c311862d0c5e00ac0218015019e01dc087807915aa2a9454d8ab3157e040c1c79425107220f440287f1023501e6316810f0db2042c021862300ee033c05e83bf007a18bc0158015023e01e404b8d751a3a356c5b68c9b071e453c5ea809f2b561bfc29383e70a46065c6d0409f90161e94a2a864a812f025c6a28b4b1e6231ea04bc0970e4a0e3c2108b35018e31a204bc125012e139c641860f105e493c04f8c2c824b19642e48e1916aa5094a6b8137107a0674a0d4079823e043c085862d0c4601dc31780cf00f22d2c59a8b5516da0e3c04bc12f026d01e608f862d021600f43178043019e518409480791a8a33d421088650272049203cc11f019e18bc3168623021601dc0878043025219642e480791a024124a6b8185195d01e6067862f0c5a188c0858077021e047c094838f000a18b44328137185a025c03c8cc0826f1084ad591a5284904a60028d751a3a356c325838f0266) (ReplayFast.packedGroup 6 0x1c241aa80e9163e0cec7ec410182aa1b5c06a924d029e42dc0ba83111fc2040431581290a622d147cd8ae28203493436b80d5029e42dc0ba81551fc20c44080853102c1040685b810082ab1b5c06a924d0d76053c85b817506220e2c313815502ce056c0b58101968e2c2c0808b4482d70c440b5819882b717dc26a85952c121fcc9329363245e056a0cccb511f362b920b5c311098e2ca42278b0682cf28e47cd8a2a82ab1b5cb4c80d5249a08940a7c6bb027206c42668fc109e20eb4470820b0361035631680d50c661b5c188924d0e1605d43138b0b168a0c1c5a3810183c64fb206ac4df026204e4316863302520ecc183866e816b012c31986bb249a02d40d88627041502d609480d5020202d485b8af702ea14c46e8857306ee189c31688df0c2d02d6080933f025228b435d924d029e02d40aa8af70a6208a43af4155899a07e4a91414f8c4e0fd2080c12921822bdc0ba85311fc20e4c06bc62d15f9035692687692d324b5406a812928da02244b192670c0206b478880c9019a007c01181750c4e053400181f107b22b6c139814e81ab1b5c35d92d52d321da4516924d080e02d40d890c102ea000c1b180d48097189c02540d58eb21d7c3ad80d5033102d62fb87010a45012e319924d009604ac05a80d70c024d0486083030e9602b41108e41045e077a056c0ad14e604c452b40d782021da405a812b249a055471780d72586059c13e415586c21b5a080c6d706c202d4095810102aa035c0449267019600841324155a49a1aec05a8101025605540da8031003e00cc26c81f904ca09ac9338a430e96037c71783d90d520ba42e783e707be224c7078f48820302d4095924d020206d4095801f24ce38bc0fc8a4302d625b20fcc4d909e506d69e5814d0192022410a827c82ab1a9c0909661036a548a080c12b0d7604045218eff02aa0e12080c4cd21821484556851e816b04ac92680b5046a37c411b8e17004200c406580db24ce02c40a6888d0d02290a025c6bb0dae0c44926804b043a0c2cb0380b5046a0a846f882371c2e0084018803503f2197406580db01be499c0a683d90a42148c44684c509aa15c432780b109a60c9411c810103fa4bc45288a4f148a1e6c2e4821084732dc45b9833b170107f608082c1148e2e7c9ee8bae82032e0c5c895131725012e0fe804b0dae0d84080415b89b23a6a080d24d0d7606c408092f7004d0406a369591009a022493386010c360324080801f029a053c11d8f691f2a056c79c404b8d76493410582390095082ea3e813907b2555c2668e3e80971aec025924d0dae082c0a680dd048715f41ec420b9f6e09120dad54d0299012e10581fd0dae4934025835d06ce0c9401381b5048637446db82df2772237c6e68dc90006112493193e308c2373c1f48c5a845f4f8c3168ca084171aec36b924d24ca0ddc06980dd091a082c117814d0a3e133443a824586c2009a117c4d90a3e048446a8e0e8417197402e82a483fb1aec105824506ee08bc0fe9634845f1b5cac8924d045d091636b95910d7649340d8822f9b7e3ea40b8815f1ed63cec1b393cb004e17c4707420b8d764934117820b048a06c60d88138848b1b5c6df8fa902e20d8c7b5420ba8da01344b186010c363e74001820b04e63e0a117c22f0473022493380cd2cd908be46f822f27c60f64aab80dd047204e4942960e84733e846df8fa91f4e3e947d5815f0b463cec22685f70aaa3d5a117c03328fa36fc7d4817102be3dac9e58f3a84530d8c36b422586c6012a10cc1d7160108567178167004d035e06b8e2e84230afc35b87a7103650fc17385ff098a0504234420b9f4e000c7d18c491f4107f608b88e32a6907c67c68f9507d23e4a0f7c221062600220f3d26b06d1078e9f991d083bf3bac71c83ed07ce44ea0eec43b2cb9076e37d802a839f005431a41c98c6a19a47d641c7a5e2031a0dec4d1045506ee258964e836f164c84192de836b06d4a028e56836b39fc74040d7804e035c0da81551bb9009e0138ff10492090c7c1406980d237f411d8df8836b035ca0241b38632088436a8008836313342bd414f87ae431481b814f1f8906be8578e0702d63da202fc05f273906b6b4c8963218106aeaaf80c6834f2e2c0bb8b8c833f4e0c325419d8bbe3cfa0cdc2bf0679065e016801d042103863b58e0d069e03820c5c5c30dc6081c9fa4183840e0b4c11281830f4505d60fe812f026228b20b6c89307220e4c54f812d1815002e02e947d026a002ca3841638c6602fa0b0c6330251055eb4c911282a7001450740138212004a093c1cb024d05467359012829714c44ab413b8266131c0c28a4713e2181a09bc12d290904a609281370a8a04a467c4137826e2cb4092924d16122bcc5188ea30f42209c00a862702322cc42e1821f0bc504de7eb81298ef6049659a8f4f166e006400a8e02824700544e7411f802a514a08cc119000a318c6008313165d04666548c0112be0464974879b0f4e345408f8a8d064e103208fc95f1a2a318c59785fd0c4e343a08ccb2f04062e8a089d52d191903ce039807481cb3d7c712402b822630cc07980ff186e18b43198c3117fe2bec109812301ca194c326829f25ce195c342868700560c9c27d8eb71329039607f8c370c5a30c40898c3316f62bec835882b0ef2084c6d380e50c662ffc07986a50bb6))) (q (ReplayFast.packedGroup 6 0x279c49b88a90c26262202cc0590182036402580630a8e025404880db0ab6157434c86910d2a131484e85710096025404985410d76275c9b58945231e25ac32b8949066e3bc42a987b30f5220cc17286430282273429290290cf2040c1ec40db812220543ab87b7026e3bc444540d98096150449040c18096149c84d80c1025e220a060c09501223ffc407880512290166492809112de3bc43da8755026e225a024c00f13f6276c02585270a8200ac03a81312135003e06c80e101e218cc316804b0daa189c36883331ce2003c21a8d3100920304342922700b215041dc40c1868216b405886a3003e0932024c095011e024c78584630e5a1a147448f04801f084c048808f001e0124060872d01b6133c1d980fd1da23b1c7628307047a3b3207ec4dd0d463fcc2b283c10c9a1a1c1b440dbac660ae4186915c8183084c0488095011e024c7648f071e163bd42b0856501823ae4af882db1e010126180801b03ce02da007c091011e024c002800f1e0e41e4844400f8e5a003c06d83471bc258ca007c72d000a024404780fd2a6601246f0818f1c4258cc766800f2b2d03f6048808f2c521df426e8021031e02e476640f1812a024c078802b1402031c4fa8ef10f6620cc8f89053066618944f740f181e21bec4c640f18c5a03c437d893a81e302540498ef10f661bec4198a11204a288a070c0d9144e1bec4fd40d981c20362075c38b012a023c0498ec31416508c1d589bc81c303844418091011e024c0eb81a30e9e1eb448b83350586177448940e181d603f407085dd1279038607580f10122038207ec0f1011e0602078c88b1de20b043d8879f10ee5244a2a8005110d03ae43e809111e20386822813681b32404015889d011e024c06c8063025a539206cc20311ad035e06c80d722d1036637e804382ee177c021802b041210a442b80ad042600a4299853b112a01d206bc1770dfa035c01585df1b4e00142148857015a084c136817720e200ac2ef86cb0c6a3f0403a846b030e04cc34940d78dfa1be45b0817701ae362c770882b0f4a00140d5802a81af1bf437c8b61040a05dc00280c701ae361c835882b0f4a4ba401540d78dfa1b2c06386f916c208140bb80050bbe38142ea82550056084c1ea921b04da0e2c0c28751299d02b600286cf1d7e1a3c9fa40a98a4e02a200ec01d126502ae56a8a5301b22a22031c0bf0c6602ac18a80bf00c6035c055831500c602fc18880ad0c9604a4516814b23b22bda056c063025202b40558315017e0c4436b85270c4e2bfc0708afd0b86476457b816915ea1bec24d8b0481c318b405f40ad862202ac18a80bf081a00aa055c00500c602fc0558627162102ae07085c30bbe02ac056812d00c6001458380c10c21038605f8063000a18b458740ad80c6001451740ab80c600145784063800a0c4418f8319017e1b5c055841b0ed23c4493386010112258c010801f01960324118818f00c6295a055c319063e02fc18886d7000a295c07080ab02c6054c03e85410a8a02b401581d71b7502ae18c80bf01d618cc05540eb800a02fc18886d70a8a3d04313823700fa03840028319017e0c4436b8541015a36fc11e92f71b79038605f83110dae150409c409d838e00aa037c94717e900d601a813480af193c4fb8652809f0b3401540419a02301c6578d0b0c262a6a01ac1490d9200d402083f92bed01062078035806600d47bb85e502921b24afb80a909b20b1c9034035803e05243648d77194a58ea016d2e9018d009e070876b006a01048cb8e4901fa038401680350be201141c58005009e1a3431685eb1aa2083c07896992b4e2194013810c809f00b404e40418ed61f0c7ad95e4806b03840168041006a1f0c087403586923d4c343803501c20d241c3804f27f23d4c32b862f005a188c07e862d0082383400285ed02aa015c028805b21d601bc1b1873b01d501be36c800505aa4304282811d1c9e396c4d38923050604440dc806f028d047607c83430719013e2e895a2808318bc01680e1006a03f41a486c31e42063431c876b0be6174421d86a50c5a01141a78623020e00147a993f9061e195c3438505029203e44d280c3009e1da40d68040820f08cc93e8f2081fb1a1471940358c461dac31787b907b200d401185d11e8d03860b386c3069e00b4070810701fa11e470686230c5a1dac4b28a05214205843178349128a17740e580b30272153c809845d02ea17c408e41679c1a00b4311862d01c2041c07e876b069e259450286c308f20584317804d128a177405981390a9e404c22e85f11c5e589484341618ed648a419784d1088104365aa8b4b16462ca45814107805a0d3c7068a0501c21dac361810d020e11e423385eb07e2259c4db40f981f201da086c02d0c5e0d3c7068a0501c20274086959108cd0276706876b108100b60168e330d0a0b62016d321018a1dac31784c3069e00b431182330c5a596c04e8e330d0e065c02289fd13d228844df89ad11d2108424c83f682b71bf401541559aa21b0c4c080370d5207b4187850f1289053e0bb90088203224c521820502e903566d381d70e0502d64cb923e8097012c05a862d0dae0354926814f216e05d4188862702022d1c5858b4527da1e84413861515c50406313810101aa49340a790b702ea18cc36b821306224934094853107263e5458794cd16a2) (q (ReplayFast.packedGroup 6 0x133442083410c5e30a4346845b013252342f9804500c617b4194804109f6394416e400f9c6604f43168015015a188c083807f23de007c011812f0d3a1bc4377834d01661dac1e88841068218bc9b18329017e30a422d83d9001217b47ba8039008a13ec09580ab0022139c5b68b3f001e2c8a097ce330042007c16494948143056c61d812e80ff173c58680a100fe17ca050c0a12bca2c341d883ab070e1df401881fb201e0d5cac188a70dd615aa050d5e5161a596c00a862f0142063409b870d26090286b2d80a0826f115418694a704c902b61a586771c7902a637c80e8808702a400a8043000a1be436581370d9e1abc056853d0a86050c0c880e9042603d425b8139127e0d840e792eb0c12182c3564143815202b429e80050df2010c00a80e9042604e43c840ad815a02a209bc527015b02b400a8005032102b67b984b7109650c480091750c6102a602186f901521b2c37e8bcb01ae342429d862f1f8502a602186cb0dfa001437c8bcb01ae342436786af295d010e4a2858d004e41c409b86fd128a163401582c10b2e010c3618005032250a416687a31012050c7e080a9187602b43578d7a828700ac03a84c7026204ec74184e4826f1be409b8bf70df204dc37e80c7002a33440a186fd018e005466880051732051c1048cd513e620ac3d282d302564fa443f41478c5256820a1c6f9015a081c59241378dfa0764063412f8dfa031a02fc1f300be3ca427a411d8d82274c1e880cb0576047423c8474823b30846ad8cbb1e5a04743d887b30f3e20cc097834918f651545a5412f9c7a227c32b950b00ed047661082c12b264e5c19b8a67207902861e882bb01961b0433587c308f21d242d2400f801e0282088c00f1d3d043e0078142820b003c97940a39a7a2eb412b8cb48053177c00c80290df214aa014c5df0032001437c8c09005233dc8a580f110ae02b2014c5df00321be44d8810f000a04140518028821f177c10941058bbe0064002810510ae1be460480ad2296155c086d3e90eca00d2082c823249e067c9c192e9195902d60158b33018d027e37d80e0810f098c4be4007800e07141a6923f0d0e02d2003c519010e027c40683570a32021c04f810d0906001a043c04b0daa0aec35c86270a320c2c0ae80070976041482a8087270635bc5de906b16a5001e36c930501da189c025852702ba177c1be800707260624403882704ba4e0c6ff8bbc816b012c36a8368813f282409e80b4810f177c10984fb16a62b9451a8af9010e2c6a003c04b01c203b44e18b4100c60f4403e80cb013e0c9c4a2834920e2001a04fcb41182e31cc04f86271a8503f629894ca81db038407680fd003218cc3148c2d1ad601dc5aa8095040e4ffc41587a525d23302086d27b1412463a081d3ff16a903f6317862d1a0103b6076869b0c5e03b437e804281db005400c80eb81d606ec13640eb802a084a021cd6100862eea070c0e11af203ac3198d0281c330bc0758d03041a2f0456080e11ada082409682d30f42209c4f986291ae503ae0758b5701fa35e408181e910ae493c0768d6d185e081c08640ed820603f46bc80eb0c4630bc0878045158225446a38079005e03b42e785d10455043e61780fd1af203ac08181e910ae493c100810da5d2330a081c0fd1af22d5c002831b190903f63138b5700fa03f45e0409f8442027c10384a681fb18b46b68b571ae641ac41587a501fa32140028c2f2abe330a07ec31929b503c6098928081d7149c29d804b1af1038637e80151ad1036e32582071b21013e0159531009d03660f28b028183498c7db81dc812b2d540028c83062630b2049c481002d024683580771c0a19a412a94ff0d19023e0419100811b304c53480a716fd00463258c1314d230b45fa8d0516fd003e048809301b6004400780fd01d60232007c00f011e0044048809302ee0364002864b2436260a047c011001e0244049808f02ee001437c82fb131a486c49d408f81b603f407580110122024c046c92b243625ea008c0db001e02540bb80c11422255435880eb011e023436786fd0a4e00444f7409581c2003c048809501261be407e80f1124a24ec719894505f6195c2b8864b1022539a07ec00f0df2036c0708091012a024c4ef8a111c66251417d90710cae15c450383330b92204432140f1840e082445840db8c5e005406d808f001e1bf44cf853b0c4603c206dc00501b503ae00789550636236a070c00f0122024c07080050df2177449d88eb0dfa280400a80eb040e486c4c640e181c2036e00780db06360c5c45b40db81b622f2070c0fd002a038400a800f0122024c37e802b1202080c90d80c681fb003c0bb80ea81e33b3c19940e181c2003a075c00f0df2284437e808313dd038637e88d681b7003c00283211225023e0758857106e1ebc00780db20a603840bb82fb011d036e7a2892a811f003c3d78787011e024c06d8ec30df224ea075c85701d6245c3c3808f012623c44e588c081d7005400788570f5e3bc40ad40e18c963bc44c140db91e23bc447640d9a7060ef482940c18df2003a024c1fb2b29003e007804900b315140254049801e012402c8a1f1216414c41f878d11ce023c04988be80b324dc454890b0122023c04989891de21ecc3da878b0fde1d547619075141627440758f0f0319012600a8a0a801f018c024800f00b2) (ReplayFast.packedGroup 6 0xac025852703ae047c00c8007000a305c0df862d184e0e4c3a2807d15f102560968131155100e60038cc1007235ac0088122807300e403b8bbf185a001c002820925d21e84413810280732efc6168007000a41c40708cc128fe00546b5820925d21e84413878b0072042c6ba4039802a35ac3638bbf0bc22d540768e2a800f00e408d8007012a04646b58007157e35140998c83057e2efc10482d10e321e841c98827003227cc04b409f872a39ec47f4095823200e408d80071ad6001c64182bf13d22efc104809f012a2d54a1d87a1104e1e2c097801903fe13e4a798d74825f08240738ee11a5235d4076c4b70121027e0038bbf1906082404a8b552876062c3d08077104e51fc36c86bf01da039c7708d290e2635d201cc11b000e046400a8d670072002c04f40398072001c00a947f157e35140998bbf13d21b0403f86231aea01dc66085c90ed602ac04a81298cae169a01cc007002a359c64182bf157e34a40948d450df603b41c78039012a34da094c015001651fa08dc007185a046601b8118800f012c2a281250032012c2938541000e00ac55b8c7f00ea0afc0318d37072618b46b040078df604bc070800702520384003811b0c5a2d4208dc04b01c2001c2a081250032149c09b8a751572046c3128aba826f018c0df82190e82493c07893ed18e504be02580e1000e31fc6b08b4f0c4a046c6b141298c5a309a092c5470095047e1ed811f01d9048e00a947e823f012c2a681da82331be407040ff839a01d2075c0630446093a060c865006e1a5a014c23f0011006600c8059005100660148627018200640758d1a81831dec0144019805218b4014804b00321bec06085450055030608c80290096006437d80630252087c9ff882b0f4a0b4c9748131005203fc2a58ca28033018c0948f1b023200649ff882b0f4a030208dc5f5061606ca075c6fb1a0d0306295843e80530304075811b0bbe00a40bb411b802a0462075c19d0182046401b81228053046400c8029139d03065d38caf0182301c17e811b01d6006408c8d211f86082408592e91a3a1e84413878b025241ac0488077096e1b1c893411b980e0bf465780c11a021aac08f800b0d8233d409d8a9a8183301c0928c69057e030400a8ba7195e3f0c03f811b1a39049606080eb802a00447e140c195361aac0028ba70232082400c8d211f8632bc974810b0f423474413878b0252024483584b700ee339c4578e04816b04e4882816d1f1102ce03180b30bbe02d400c80c10096149c1c9864b01d628f497c818281d7192c0b282fe8183177c00c8393006e362456a91cb0c9600f45b680db05fd02d632580370c66085c56a8d8907b602cc7a68b6d00c6192c2ef86d901b60b4c3d1875510125214923817f14c603b2059c0371ab62ac402592fb0a8e01d42ef801900c600dc6ad864b0a322d2463c86e329b20862047c67b0e0d017e25b8f730106102caef89651e5e12a2027c5c30b92364201bc05f0022013c360813d006e021e3b58685015501ce286939b01d500de02f862f011e1b04043876b016a013c22e805f009e04f40d08087011e1b043b580b524524284365838b07420ebc05983110182188c75880ab00e617ac2f886570d9e215c42e924f100620b401b82bd025e049437e802b01e628da097c6fd0056378ca4887e514062e2201bc6a92926136401b40b380be013c09e81a1010e023c360876b016a48a405940c1aac21bf403a852f018102ce36580b3017e04e42fc40f9891602d2075c079005e0eac0de408780fe017a039c6b10d5e528c74a8a7900e63192027c05f002a017c360808f010e004431780630dfa0114100802b018e01d402787a3101203040798ab70dee2a82060c02b0db203b409d8a92810f002c02fc0eb048204bc04780eb01821b6404383db01da05dc64880f900be3f04136405f8d8214fc02f40f982ee0904365814f0f021b3c42b924f1006315407c412f8086215c92786fd01ff369c016c02d005503ae075808681f3491c60d40c18c52021e4a680c10faa227c09e8671010e199c502878280bf133402f40c1a0e21f5205ac3bb0881023e2cb808e81571bc41a089a280cf04ac033408f928a05dc04780ab01061bf40158c87051219ac9cf831704da1bbc19b82010d3a09d405a40ab811e253453180ab0cae1bd437783410d3e0f2c50440ab92fa25140bb808f010605fc37e8d7b178635f40638e11131d023e041800b0166002c365808f0156080404186fd01fe01d419182d31296247a059c6fd01fe04c403a40ab8156011400580830d960e9c2a788488157002c36585f30d461a7442480830a9e165c3e686b4813b133c9318fb7018239547724081a8764ba4627407190ae493c033c6fd013901065f58221160500e629a85291a89009e031924480230054013400f87460202005c4cd0c460cbc00783ab00fe522c00a80ad0c5a17ac1d486231ef601e405f959100160ec405c84f308a6262c038801100ce0ca41e880090576044c27384fb0156184c591400b801e0ea41d586c10015003e311832f00fe0054056800f0cea1b04acd8027027a0f44064862f00720b842668015004e01fc33a86570c4618b434280410be601142e8806301f20f644b1805b86521cea020c05b291900e65029228801f003c719813d0c5a00540568623020e1b043b5859d07a2)))) (q (q (ReplayFast.packedGroup 6 0x20e1ab889e80bf017c44c815d00b2036c02c815d028e04dc09886c10106001c0c1813a82bb020c22186c12b96057433582f5045a58a42ec415d8106001c02c8001084201640008015004a418495d88a3000200642ef808325762264003865700be057445281370412050a02fd2bb0cee1b043b584b7036e017a061c499003102f605e83d1244500b601680c2804b00b4012405b805a016a020c02d00810616016956a823b00b408e40a3805a028a046c02d011902460168090830700b41134181805a21ea06cc02d01b101be016806e822700b408940fb805a03ea071c02d01c500fe016803e82e700b40b9417f805a19fa0bbc02d056501de016807682db00b4157416b805a1c120b4c02d2ad1059e0168e5082cb00b4abb4163805a10ca0b0c02d11c90576016903282b700b48c04155805a26fa0a9c02d1271053e0168960829700b44fe4147805a34920a2c02d18dd050e0168bac826f00b46094133805a28fa098c02d154904be0168a52824f00b45fa4123805a2faa08fc02d16bd046e0168b6e823300b44744115805a2eda085c02d179103b60168bd881d300b466c40e5805a327a06dc02d1969035e0168b96819300b462b40b3805a312a057c02d171902a60168a88812b00b45914073805a2cfa033c02d16fd015e0168aec80a300b45344045805a2c0a021c02d162900f60168a7c806700b45a540018086000400387cb005a335c5ea864b006e0094104803d25d21e844138ad51ab61c644f9839300ee18a400c4001805a192c5ea8037004a082466b803d25d21e8c3aa879b2476010c56a80331b36061496486e10ab20004820403d805a00f2021c03325c900de0168037002a362201bc02d00661bec6cd4033805a335c0168037193600cc6c4802f0c96188c317800b00ee00646ad82170d6e14a45b6803d10ce0884003819b066e299a01bc011005d00ce00a802f805a00f40198d89005a335c44c802e806700b45b680db007a00943258ad5144216840598cd725d21e843cd88270f5a4ffc03b90710d7e25f444f867119360cdc198817f030a001c267831d0ada02ac1dd94b2805f00b404180070c962b540648d5a805b00dc00a802f04da080408a862f00a2010c42b924f005900be01780d71a62025402b402f81ca0114019804310ae493c0548037022a01cc033802e80e703944428033006e3edc93194671e4d011605480330086215c9278037022a01cc0228201005901ce0728073006d00ce06b8036803f00c400f8033015d039601b8057815204543178056805b1bf401640a9802a00de01b80a913aa00dc07286f901da010c42b924f022a02a40748ead187d03960728fc11299039601b80a9022a042c37c8acf187e03944a8410b8152592a06bc62f00a102a637c81770086215c9278005006e177c0548b9901d24ba45c040a981ae05dc05480050086215c2148787104600dc2ef80e90322192c4f985e9096e31141c58467294a3812054c1770086215c41180370bbe02a49c141038ace001a079c8a7000d039601b8e9280af015c00c401380321404009873a8187002c432404f871e0062012cc3d199e013c6c98acd004a354c09980e5000e0614263814501861b8452340e581e62b340128d53199e30f416095850b061b34031817f003203f430c8cff206500965e68c3d00c6333c566812d25e21e8c3aa87a10f1603cc32a821301ca34d43ed80a7004a3bdc0d2827905520cac1aa8ef881cb2d940798fc10032039403e80f51b7903ce0278d0881931b0409d404f809e02b636087c309364152027cd91199e2b3431b80ad000e061406485710b1a013a064cc3d05821b04377897d0cae01dc2e48102815b28341e880c90ed61b0426a85970bba25f442d92ed077647f2027cd09187a36445068ccf058202b4566818501e601dc02783d10682195c081d3bb179903ce506859a815b154468480ad00ee25f435f94bd08a6040a056c04f0aa243946848c3d199e0b040568d910d821dac21e80f30cae38cc64986b727b613149958103a00e0a2a079cd352a0e061456640e59f8200645b2896300fa195410980e50a3a001a072c551159a333c5c281851bed030e099860681433cac8c282732229027610980630272039408090d08133082416940798186107400c40718722534a02dcda3018d014608a80ed003200540288057806e1b2c37e940901e645a2028c0ed022a1b2c00c862300e2173c03c92631f6e3fec04c805113c604d2028c5f124c6173c86c80572636014402d868505da427a04cc0ed00e2188c2e7807924c63fec2f886cb002a0454339801906520bac9cd888880e303b400586231932005408a8099013a0eac286812b2536456c23293990a4e01c4367409d81da002c00a821b01da045400a800b0c463264022820101410266076800b0c46326400a8115057654e434683410132011410085f1013a2f9408180a10a4e146a081c69f0142149c27840ed803214ec37c803702ee3254358833901da33445408ace81db00dc0bb942081c30e8c1d88980812f0e2c1c884f9003100e61c98018800f001c08c8038812b596c67085cf099a24d44e4400781c204e404b804b0a4e001c19386bd000a18b431986270032049c04a804d1b8a01f45a88a351682214c58d404d809a180478884ed1f11038639c8006812f001c39c8a5f00b2) (q (ReplayFast.packedGroup 6 0x540088013002e024c27f920f142a05ac01f401386fa007c003800506523c84311823512c617cc34e84cd09e202fc03b801500223174009806f00e200fa00fc37d0c4601dc00a8007000a0eac790832901ea08d4031806f00a201c47124011822e0014266800f00220eac0c685f7250a4d8c93780dd0fc61192008d217000a4bd49eb800706fa133401083b10eca2e9402a832900c60634934826b06d21a2c01b802c800f18bc314806306fa01dc002816d004a170c7e0800b027a004400381ff2811004600585c3010a009c37d82cd0f42209c9ff85e7023e025c03940078002048c03380b3024e03ec0234005802218b40088005006a007c1d483ab2b2200ec026800b0136031406986230296055408c80d1098601dc0618051000d013600886c9099a038446a403b821a007e00884cd0d920014a4685f30b9a01dc2e986a50ea600d40008f5509ee499c09a800b0292007c2fd806f06c20d8c1aa8051061e041caa280cb016225b40b180ed0cb2387201ac0110d921334a468578800b00443178004805b00b48ac85092782286c05140058eca00441d886c9099a00d44888004806b1334a324005876200840c6826b000a186c345806f00a225b40414005876200840c6826b006e17cc352862300ee002c011915b007601840028687000e0144037400780023a34725865902b5001601d826b0002002c002868d280254e4aa2859120de078409f8079005a0d54003830f0a0a00d40b1805b12da028412b805f22c500ee005803a806f0634311800b0926456c0b48051006e00eea369551011100de01b8e271c8e36bc0b582710186042a01bc18d0926006401b8da51b6205ac9e082ce806f002c2258292806b436c86a855520ed00b68c98e6100be467200ec00b159100461be80a900160094047812b0d92001416a84cd10a200d400e84f10ea60544a04942b0412026404e94e90f421e8c0168789104e1ddc3878293202e258c02893ff1dc201fc0be817b007600dc7128077000217042e381d50282087414082a906aa02942f0809100623544760806900aa1404008804c8153023c01a8e44811f13349f4888d09ee0e2c047809d80160274a04800b004a001410486fb07aa03a204ec025000a00ac4fc80c6811f223400593e92855021e1ca8024810b03940c5811a8107002ca15407b80f6468a040c02d1f3501fe10493f5013101f601c827680b321e402c80c0807b04b4827803c80f746a42aa909680df002c80b4043802a405a018c043132a001c08180312b6101b61ed84a480330f7400c405f87c2006202ec3e50031015e1f5801880a701ec00c405180fa0062026c5510325001e2b68006808710d400340418b06001a01fc15900a500d602e80348077018c128403780c6094a006c063001900be00594088023074ca6388f30329002e008800a805b0e4400c4011805e004401685190c6900b671982fb0c660004008802502da195c512802f00ee27cc41587a5000a059497482d3025a02a2005c00b06fa1dac00586b9027a00dc055802f00161ae4319802d007619ac07c813d006e021c00c804b0daa18b40ab809c806f00ec00586b9200e00dc01f862d04260ecc00c804b0daa018c09c80b50202013201fc03f001618b401b83b3005e0c2c02582130daa13ec1838063027205d47e4403f827a1c3201dc397006f18cc005402d8afa41ba013c2c1057e0322005c02f0016581c1508e3c8017002c3608f5d0cd601fc016802f045a18d42599305052e023c055400b805a00bc03b80010b92002c0a980410246049c033816500c60b0c00480510d8200dc01d86570dda4eec533806e801700bc03b80010b92009c005802502fe4fd40364027805e01dc2e4802d0d82009c08c80950086218c02b803304ae04cc06c803b007e018c09486f0807f15c419b86ed118e02ac38a800680771bbc37986571061009e360802f00ee018c01380d7015e088435b817300764dfc0cd403b822a1b04097813b0b2e001a01bc6ef0de20d040e8835b1355009e031802f00ee17240168203004e053c06480bb04d2195c15486ef270a02aa013c02f00ee1adca2a87a10f3620b43d38027066e3b9c25a402d805e01dc016813700e6060c06d8145028651543d0879b104e1e9c835867d004a0cdc03f8085006d00b6017805f007618bc7578081007601fc317801900161b04850802f00ee020c1c7802d0082059488e85f121b900b601d862f0032017c0058083071e00b401f953101f900b601d800b005a020e08e8114805b00ec31780190a5200ec3178019071e0204031802d21a5020601780770076002c10095a5046a0204194807180c601c40208008810300ec03f862f0032002c000805f023e00cca56876b000e56647244071840607bc057403b82da009401780772882009401d80ad000100ee01d806d80da025403192e880db018c31092e9019100ee31b802f00ee170c02080450246049c03186b70586384c2f180eb01de208441587a7103620743c6806702ca01b417386e72cf207d413c81eb0cb60dc401d810e805f017c338897d113e04c40418623069218a400c8627004a084c0b680ad2cb200bc00394bd0b8a4e0c4108829105620743f887a501020e4421093e500e243fc228816504de05a407381a6810304dc0c180808263227c1ab86710d1a12ac44f84bb1411) (ReplayFast.packedGroup 5 0xda400784fb20160032007c0030c5a084c000804b0a8a04e403181751ee203547c44007801e000c0058063009615140158001024a149c00380510022308c535893f0072075c3a240118006012c2a281da800f001c001400f800618b4005804b0a8a5072004cdc500ba3f2a003c04b0a8a00ac0058a40800b189c001c0010272001c0058fbd0016001ca0480050622020c80b820305a61e844138003001e153c004400f8c5e009431493ff00ed002607a805120263742001c0c1000e002c041916b052600240018891003602e405b942d0042032c1328fb3001e021a004c083003a029c14940078272004c02c8015000a05b410980090022005c0718181011a001c0b340179f2a22ec1808dbd02e206ba009c5430011004625e80590b42110c09c8f9306aa0d841b18f8b1f0e3da47fe80f7080601b47c787f500d611b40884009802a0014109816d00b2002425b813906c24bac31a86090c1617d407a86ac80130054109816d00b205841d981391f1900160028213002a00142c080c100c618bc2fc4005801600240029408801f18bc02740058012001400782030105003e0048063001645ac47c8e748013018c00a805902da39d2003c015004a018c02c82d30f42209c9ff80770c5201f2002c00b000e010c005901702da009404a8033008a01640998843000a150c01c40078066149c003806f00b200140994007802a18bc0c24005808a0254160800b004a05b400282d100e61e8c80b94312a521d549ae8040800b0e5416894130f46202404f40018012084c004800706fa0014031800127d214f44f6928512c60ca40b6901b1c4a057c886400180c6003c004837d02da002c2498025000a004400b800080230df400480070c6a07247fc866900921a32007c013001e0df40048007000a1334031801f07161d4c17095bd0256009400584bb28120044041802729be53a403f8001101e007494d85c10d2a1194018841f20ae02f200fc00906fa018c0128005001612dc0419409007a3e6a009c06306fa00141948012802f502401387aa80270df4004816d22150046a0482090105003e1be80bf001200940038011003a003c096802e8023002400388ee801f020c005940901020a4a004c00f216e00141be8007001e4fa43698623002217c400985f7017e0ca42f5800b2a96142c28281212c2e03cc0a6800901ba531c08982ef00f6030c8134013ab220ca40058dd91e820d9411b84fb202d0046170800fa736007c0078623002a0044003837d000a133400984ef2b72258c194808b11220d9490793071d6213ec90681768027133400f891b000e0df4002832912c617cc35284f1017e))) (q (ReplayFast.packedGroup 3 0x4e42938009001a033a004c003000204e4031804b000a003c6e286bb00ae00247e484fd24ca21d406f8f8903ee00a2007d5911cda02249338fc91f9e0334011801907b23f2a003c003024a000c03180070096149c31680f10e8210340018001027205d4031800d1f9e084c7c480050096149c06a86bb1ee205e47888359241e3d040a080090496090a006c003009600342da81090002003c788813900c605d40f0932f0d0a1a2c6e28fd51f763f4c02981a900ca0a1415a847d0f2e0412007c0030c5a00341098003009616d408481e11e823c44313868b0382070c27d824b046d0036001800b000218b496a82130d16) (q (ReplayFast.packedGroup 1 0x2c0258545024a01d40078dc500a205ba004c001001601640064007800618cc00180070002002c02585450012003648780fe8013000c02580630002) (ReplayFast.packedGroup 0 0x300961b540018009000e018c0008139000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39591 : (runProg 6 (evenMask 217) (s39591,get4 s39591 0) p39591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h96 h107 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s39591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,Z7184,(R u1 Z3 1)⟩,⟨Z864,Z4671,Z864,Z864⟩,⟨Z1851,(R Z5357 u90 90),Z1851,Z1851⟩,⟨(R u116 Z2640 116),Z6771,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4058 u78 78) u90 90),Z7310,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z4967 u78 78) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5483,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2869,Z6864,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z365 71),(R Z4227 u86 86),Z7518,(R u71 Z365 71)⟩,⟨Z1386,(R (R Z5084 u84 84) u90 90),Z1386,Z1386⟩,⟨(R u107 Z2220 107),Z5685,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3318,Z6959,Z3318,Z3318⟩⟩,⟨⟨Z602,(R Z4404 u93 93),Z7707,Z602⟩,⟨(R u65 Z1700 65),(R (R Z5207 u86 86) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2427 u43 43),Z5842,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3522,Z7081,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3775,Z7211,(R u65 Z22 65)⟩,⟨Z926,Z4716,Z926,Z926⟩,⟨Z1879,(R Z5380 u90 90),Z1879,Z1879⟩,⟨Z2665,Z6794,Z2665,Z2665⟩⟩,⟨⟨Z262,(R Z4100 u78 78),Z7384,Z262⟩,⟨(R u71 Z1172 71),(R Z5005 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u56 56),(R Z5521 u93 93),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2957 121),Z6891,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4275 u90 90),Z7578,(R u65 Z427 65)⟩,⟨Z1409,(R (R Z5111 u84 84) u93 93),Z1409,Z1409⟩,⟨(R u107 Z2239 107),Z5707,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3373,Z6998,Z3373,Z3373⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4488,Z7753,(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,(R Z5251 u86 86),Z1744,Z1744⟩,⟨Z2454,Z6715,Z2454,Z2454⟩,⟨Z3568,Z7099,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,Z7253,(R u1 Z39 1)⟩,⟨Z975,(R (R Z4920 u78 78) u84 84),Z975,Z975⟩,⟨Z1923,(R Z5408 u90 90),Z1923,Z1923⟩,⟨(R (R Z2744 u54 54) u61 61),Z6814,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4135 u84 84) u93 93),Z7438,(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R Z5035 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2076 120),(R Z5564 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6912,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z493,Z4322,Z7608,Z493⟩,⟨(R Z1578 u32 32),(R Z5149 u84 84),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u107 Z2271 107),Z5752,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3433,Z7043,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z736 71),Z4552,Z7798,(R u71 Z736 71)⟩,⟨Z1766,(R Z5291 u86 86),Z1766,Z1766⟩,⟨Z2507,Z6736,Z2507,Z2507⟩,⟨Z3611,Z7122,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z87,Z3864,Z7283,Z87⟩,⟨Z1047,(R (R Z4945 u78 78) u90 90),Z1047,Z1047⟩,⟨(R Z1973 u118 118),Z5447,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2848 u56 56),Z6843,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4172 u84 84),Z7491,(R u71 Z333 71)⟩,⟨Z1361,(R (R Z5061 u84 84) u86 86),Z1361,Z1361⟩,⟨Z2151,Z5657,Z2151,Z2151⟩,⟨(R u64 Z3221 64),Z6934,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z556 12),Z4364,Z7661,(R u12 Z556 12)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5177 u84 84),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2334,Z5817,Z2334,Z2334⟩,⟨Z3477,Z7061,Z3477,Z3477⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4631,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1822,(R Z5319 u90 90),Z1822,Z1822⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6753,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3665,Z7148,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3713,Z7192,(R u1 Z7 1)⟩,⟨Z882,Z4686,Z882,Z882⟩,⟨Z1855,(R Z5362 u90 90),Z1855,Z1855⟩,⟨(R u116 Z2645 116),Z6780,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4064 u78 78),Z7333,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z4977 u78 78) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5489,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2914 120),Z6871,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4238 u86 86),Z7525,(R u71 Z369 71)⟩,⟨Z1390,(R Z5090 u84 84),Z1390,Z1390⟩,⟨(R u107 Z2224 107),Z5689,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3326,Z6973,Z3326,Z3326⟩⟩,⟨⟨Z620,(R Z4415 u93 93),Z7719,Z620⟩,⟨Z1706,(R Z5215 u86 86),Z1706,Z1706⟩,⟨Z2431,Z5848,Z2431,Z2431⟩,⟨Z3530,Z7085,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,Z7227,(R u65 Z27 65)⟩,⟨Z942,Z4732,Z942,Z942⟩,⟨Z1897,(R Z5392 u90 90),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6799,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z268,(R Z4115 u78 78),Z7400,Z268⟩,⟨Z1182,(R Z5013 u78 78),Z1182,Z1182⟩,⟨Z2058,(R Z5526 u93 93),Z2058,Z2058⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6895,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z436,(R Z4288 u90 90),Z7588,Z436⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5128 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2253,Z5730,Z2253,Z2253⟩,⟨Z3380,Z7016,Z3380,Z3380⟩⟩,⟨⟨Z705,Z4498,Z7760,Z705⟩,⟨Z1752,(R Z5257 u86 86),Z1752,Z1752⟩,⟨Z2463,Z6720,Z2463,Z2463⟩,⟨Z3574,Z7103,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,Z7262,(R u1 Z43 1)⟩,⟨Z982,(R (R Z4927 u78 78) u86 86),Z982,Z982⟩,⟨Z1931,(R Z5414 u90 90),Z1931,Z1931⟩,⟨Z2761,Z6823,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z320 71),(R Z4144 u84 84),Z7447,(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5040 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2100 57),(R Z5568 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6920,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4331,Z7618,(R u107 Z535 107)⟩,⟨(R u96 Z1586 96),(R Z5153 u84 84),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2279,Z5768,Z2279,Z2279⟩,⟨Z3446,Z7047,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),Z4570,Z7819,(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),(R Z5296 u86 86),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2518 57),Z6740,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z7129,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,Z7294,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4950 u78 78) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z1977,Z5452,Z1977,Z1977⟩,⟨(R u120 Z2852 120),Z6848,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4184 u84 84),Z7496,(R u7 Z337 7)⟩,⟨Z1369,(R (R Z5067 u84 84) u86 86),Z1369,Z1369⟩,⟨(R (R Z2162 u46 46) u58 58),Z5662,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3255,Z6938,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z560 12),(R Z4380 u93 93),Z7674,(R u12 Z560 12)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5185 u84 84),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5822,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3498,Z7068,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),Z4644,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R Z5323 u90 90),Z1829,Z1829⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6757,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3671,Z7153,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,Z7197,(R u1 Z14 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4691,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1859,(R Z5369 u90 90),Z1859,Z1859⟩,⟨(R u116 Z2649 116),Z6785,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4080 u78 78),Z7354,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z4994 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5494,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6880,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u90 90),Z7533,(R u1 Z389 1)⟩,⟨Z1394,(R Z5097 u84 84),Z1394,Z1394⟩,⟨(R u107 Z2230 107),Z5694,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,Z6983,Z3339,Z3339⟩⟩,⟨⟨(R Z647 u78 78),Z4472,Z7742,(R Z647 u78 78)⟩,⟨Z1724,(R (R Z5223 u86 86) u93 93),Z1724,Z1724⟩,⟨Z2435,Z5858,Z2435,Z2435⟩,⟨Z3546,Z7089,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,Z7241,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R Z4909 u78 78) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,(R Z5397 u90 90),Z1902,Z1902⟩,⟨(R u116 Z2706 116),Z6803,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4123 u84 84) u86 86),Z7410,(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1205 u56 56),(R Z5017 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2067,(R Z5531 u93 93),Z2067,Z2067⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4298 u90 90),Z7592,(R u12 Z456 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5133 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2257 12),Z5736,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3386,Z7024,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),Z4512,Z7771,(R u7 Z714 7)⟩,⟨Z1758,(R Z5270 u86 86),Z1758,Z1758⟩,⟨Z2487,Z6724,Z2487,Z2487⟩,⟨Z3593,Z7108,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,Z7268,(R u65 Z64 65)⟩,⟨(R Z994 u52 52),(R (R Z4933 u78 78) u86 86),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5421 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6832,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4158 u84 84),Z7468,(R u71 Z325 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5049 u78 78),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R Z5576 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3105 116),Z6924,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z548 12),Z4344,Z7633,(R u12 Z548 12)⟩,⟨Z1598,(R Z5166 u84 84),Z1598,Z1598⟩,⟨Z2295,Z5773,Z2295,Z2295⟩,⟨Z3452,Z7052,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),Z4583,Z7827,(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),(R Z5305 u86 86),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2541 121),Z6744,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z7133,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3918 u93 93),Z7299,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z4955 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5463,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2856 120),Z6852,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4199 u86 86) u93 93),Z7504,(R u7 Z341 7)⟩,⟨Z1374,(R (R Z5073 u84 84) u90 90),Z1374,Z1374⟩,⟨(R (R Z2183 u110 110) u122 122),Z5667,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6942,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4392 u93 93),Z7690,(R u12 Z564 12)⟩,⟨(R u1 Z1672 1),(R (R Z5193 u86 86) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z5830,Z2401,Z2401⟩,⟨Z3505,Z7072,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),Z4654,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1842 u52 52),(R (R Z5333 u90 90) u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2602 116),Z6761,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3677,Z7160,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z7204,(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4704,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u116 Z1863 116),(R Z5375 u90 90),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2656,Z6789,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4092 u78 78),Z7358,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4998 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z5502,Z2041,Z2041⟩,⟨(R u57 Z2947 57),Z6887,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4260 u90 90) u93 93),Z7567,(R u65 Z418 65)⟩,⟨(R u12 Z1402 12),(R (R Z5103 u84 84) u93 93),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u107 Z2235 107),Z5700,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3353,Z6994,Z3353,Z3353⟩⟩,⟨⟨Z653,Z4484,Z7747,Z653⟩,⟨Z1734,(R (R Z5234 u86 86) u93 93),Z1734,Z1734⟩,⟨Z2441,Z5868,Z2441,Z2441⟩,⟨Z3551,Z7094,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3805,Z7248,Z35⟩,⟨Z969,(R (R Z4915 u78 78) u84 84),Z969,Z969⟩,⟨Z1919,(R Z5402 u90 90),Z1919,Z1919⟩,⟨Z2735,Z6810,Z2735,Z2735⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4128 u84 84) u90 90),Z7419,(R (R Z298 u78 78) u86 86)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5030 u78 78),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2071,(R Z5544 u93 93),Z2071,Z2071⟩,⟨(R u121 Z3045 121),Z6905,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4308 u90 90),Z7599,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1564,(R Z5138 u84 84),Z1564,Z1564⟩,⟨(R u12 Z2261 12),Z5745,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3425,Z7039,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),Z4540,Z7778,(R u7 Z722 7)⟩,⟨Z1762,(R Z5276 u86 86),Z1762,Z1762⟩,⟨(R (R Z2503 u110 110) u128 128),Z6732,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3606,Z7114,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,Z7278,(R u65 Z68 65)⟩,⟨Z1038,(R (R Z4940 u78 78) u90 90),Z1038,Z1038⟩,⟨Z1957,(R Z5430 u93 93),Z1957,Z1957⟩,⟨Z2836,Z6839,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z329 71),(R Z4164 u84 84),Z7476,(R u71 Z329 71)⟩,⟨Z1347,(R Z5056 u78 78),Z1347,Z1347⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5586 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3211,Z6928,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z552 12),Z4350,Z7647,(R u12 Z552 12)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5172 u84 84),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5782,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3469,Z7056,Z3469,Z3469⟩⟩,⟨⟨Z773,Z4588,Z773,Z773⟩,⟨Z1814,(R Z5312 u86 86),Z1814,Z1814⟩,⟨(R u121 Z2550 121),Z6749,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3653,Z7141,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4052 u78 78) u84 84),Z7303,(R u12 Z158 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4961 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5469,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2862,Z6859,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z361 71),(R Z4212 u86 86),Z7513,(R u71 Z361 71)⟩,⟨Z1379,(R (R Z5080 u84 84) u90 90),Z1379,Z1379⟩,⟨(R (R Z2188 u110 110) u122 122),Z5680,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6950,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4396 u93 93),Z7696,(R u12 Z569 12)⟩,⟨(R u65 Z1692 65),(R (R Z5200 u86 86) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2417,Z5837,Z2417,Z2417⟩,⟨Z3515,Z7076,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z853 65),Z4666,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1847 116),(R Z5352 u90 90),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2632,Z6766,Z2632,Z2632⟩,⟨Z3691,Z7167,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,Z7188,(R u1 Z4 1)⟩,⟨Z875,Z4672,Z875,Z875⟩,⟨(R u116 Z1852 116),(R Z5358 u90 90),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2642 116),Z6773,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4059 u78 78) u90 90),Z7314,(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),(R (R Z4971 u78 78) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z5486,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2877,Z6865,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z366 71),(R Z4228 u86 86),Z7522,(R u71 Z366 71)⟩,⟨Z1387,(R (R Z5086 u84 84) u90 90),Z1387,Z1387⟩,⟨(R u107 Z2221 107),Z5686,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3319,Z6961,Z3319,Z3319⟩⟩,⟨⟨Z605,(R Z4407 u93 93),Z7712,Z605⟩,⟨(R u65 Z1701 65),(R (R Z5208 u86 86) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2428 107),Z5843,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3524,Z7082,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,Z7217,(R u65 Z23 65)⟩,⟨Z932,Z4719,Z932,Z932⟩,⟨Z1893,(R Z5381 u90 90),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6795,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z264,(R Z4103 u78 78),Z7385,Z264⟩,⟨(R u71 Z1174 71),(R Z5007 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u56 56),(R Z5522 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4276 u90 90),Z7581,(R u65 Z428 65)⟩,⟨(R u12 Z1410 12),(R (R Z5113 u84 84) u93 93),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u107 Z2240 107),Z5710,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3375,Z7000,Z3375,Z3375⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4492,Z7754,(R (R Z676 u30 30) u46 46)⟩,⟨Z1746,(R Z5252 u86 86),Z1746,Z1746⟩,⟨Z2459,Z6716,Z2459,Z2459⟩,⟨Z3569,Z7100,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3822,Z7254,(R u1 Z40 1)⟩,⟨Z976,(R (R (R Z4921 u78 78) u86 86) u90 90),Z976,Z976⟩,⟨Z1924,(R Z5410 u90 90),Z1924,Z1924⟩,⟨(R Z2745 u61 61),Z6818,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4136 u84 84) u93 93),Z7439,(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R Z5036 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,(R Z5565 u93 93),Z2078,Z2078⟩,⟨(R u121 Z3057 121),Z6913,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u12 Z496 12),Z4324,Z7612,(R u12 Z496 12)⟩,⟨Z1579,(R Z5150 u84 84),Z1579,Z1579⟩,⟨(R u107 Z2273 107),Z5763,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3437,Z7044,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z739 71),Z4560,Z7799,(R u71 Z739 71)⟩,⟨Z1768,(R Z5292 u86 86),Z1768,Z1768⟩,⟨(R u57 Z2509 57),Z6737,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7123,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z7287,Z88⟩,⟨Z1049,(R (R Z4946 u78 78) u90 90),Z1049,Z1049⟩,⟨(R (R Z1974 u110 110) u118 118),Z5448,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2849 u56 56),Z6844,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z334,(R Z4176 u84 84),Z7493,Z334⟩,⟨Z1363,(R (R Z5063 u84 84) u86 86),Z1363,Z1363⟩,⟨(R (R Z2157 u46 46) u58 58),Z5658,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3231,Z6935,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z557 12),Z4368,Z7662,(R u12 Z557 12)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5179 u84 84),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2336,Z5818,Z2336,Z2336⟩,⟨Z3488,Z7062,Z3488,Z3488⟩⟩,⟨⟨Z811,Z4636,Z811,Z811⟩,⟨Z1823,(R Z5320 u90 90),Z1823,Z1823⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6754,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3666,Z7149,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3715,Z7194,(R u1 Z10 1)⟩,⟨Z885,Z4687,Z885,Z885⟩,⟨(R u116 Z1856 116),(R Z5363 u90 90),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2646 116),Z6782,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4067 u78 78) u93 93),Z7337,(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z4978 u78 78) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5490,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6874,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4247 u86 86),Z7526,(R u71 Z370 71)⟩,⟨Z1391,(R Z5092 u84 84),Z1391,Z1391⟩,⟨(R u107 Z2225 107),Z5691,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3327,Z6976,Z3327,Z3327⟩⟩,⟨⟨Z621,(R Z4416 u93 93),Z7720,Z621⟩,⟨Z1712,(R Z5216 u86 86),Z1712,Z1712⟩,⟨(R u107 Z2432 107),Z5849,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,Z7086,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,Z7232,(R u65 Z28 65)⟩,⟨Z943,(R (R (R Z4904 u78 78) u84 84) u86 86),Z943,Z943⟩,⟨Z1898,(R Z5393 u90 90),Z1898,Z1898⟩,⟨(R u116 Z2700 116),Z6800,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z269,(R Z4116 u78 78),Z7401,Z269⟩,⟨Z1183,(R Z5014 u78 78),Z1183,Z1183⟩,⟨(R u120 Z2059 120),(R Z5527 u93 93),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3018,Z6896,Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4291 u90 90),Z7589,Z440⟩,⟨Z1461,(R Z5130 u84 84),Z1461,Z1461⟩,⟨Z2254,Z5732,Z2254,Z2254⟩,⟨Z3382,Z7017,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z4506,Z7767,(R u7 Z707 7)⟩,⟨Z1755,(R Z5258 u86 86),Z1755,Z1755⟩,⟨Z2472,Z6721,Z2472,Z2472⟩,⟨Z3579,Z7104,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7265,(R u1 Z44 1)⟩,⟨Z984,(R (R Z4930 u78 78) u86 86),Z984,Z984⟩,⟨Z1937,(R Z5417 u90 90),Z1937,Z1937⟩,⟨Z2764,Z6824,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z321 71),(R Z4148 u84 84),Z7449,(R u71 Z321 71)⟩,⟨Z1302,(R Z5041 u78 78),Z1302,Z1302⟩,⟨(R u57 Z2102 57),(R Z5570 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3071,Z6921,Z3071,Z3071⟩⟩,⟨⟨(R u107 Z538 107),Z4332,Z7619,(R u107 Z538 107)⟩,⟨(R u96 Z1588 96),(R Z5155 u84 84),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2280,Z5769,Z2280,Z2280⟩,⟨Z3447,Z7048,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),Z4571,Z7820,(R u71 Z746 71)⟩,⟨Z1788,(R Z5297 u86 86),Z1788,Z1788⟩,⟨(R u57 Z2525 57),Z6741,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3641,Z7130,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,Z7295,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4951 u78 78) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u7 Z1981 7),Z5453,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2853 120),Z6849,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4187 u84 84),Z7497,(R u7 Z338 7)⟩,⟨Z1370,(R (R Z5069 u84 84) u86 86),Z1370,Z1370⟩,⟨Z2164,Z5664,Z2164,Z2164⟩,⟨Z3256,Z6939,Z3256,Z3256⟩⟩,⟨⟨(R u12 Z561 12),(R Z4383 u93 93),Z7675,(R u12 Z561 12)⟩,⟨Z1659,(R Z5186 u84 84),Z1659,Z1659⟩,⟨(R (R Z2345 u110 110) u125 125),Z5826,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3500,Z7069,Z3500,Z3500⟩⟩,⟨⟨Z833,Z4648,Z833,Z833⟩,⟨Z1831,(R Z5325 u90 90),Z1831,Z1831⟩,⟨(R u116 Z2589 116),Z6758,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3672,Z7154,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7198,(R u1 Z15 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4695,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u116 Z1860 116),(R Z5371 u90 90),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2651,Z6786,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4082 u78 78),Z7355,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z4995 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z5497,Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6884,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4255 u90 90),Z7541,(R u1 Z392 1)⟩,⟨Z1396,(R Z5098 u84 84),Z1396,Z1396⟩,⟨(R u107 Z2232 107),Z5696,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3341,Z6986,Z3341,Z3341⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4473,Z7743,(R (R Z649 u78 78) u93 93)⟩,⟨Z1726,(R (R Z5225 u86 86) u93 93),Z1726,Z1726⟩,⟨Z2437,Z5862,Z2437,Z2437⟩,⟨Z3547,Z7090,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z7242,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z4911 u78 78) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1903,(R Z5398 u90 90),Z1903,Z1903⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6806,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4124 u84 84) u86 86),Z7412,(R Z295 u78 78)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5019 u78 78),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u120 Z2068 120),(R Z5535 u93 93),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3029 57),Z6901,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z459,(R Z4300 u90 90),Z7593,Z459⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5134 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u12 Z2258 12),Z5737,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3388,Z7026,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z4516,Z7772,(R u7 Z716 7)⟩,⟨Z1759,(R Z5272 u86 86),Z1759,Z1759⟩,⟨Z2489,Z6725,Z2489,Z2489⟩,⟨Z3594,Z7110,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7272,(R u65 Z65 65)⟩,⟨(R Z996 u52 52),(R (R Z4935 u78 78) u86 86),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5424 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6833,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4160 u84 84),Z7470,(R u71 Z326 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5050 u78 78),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z5579 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3106 116),Z6925,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z549 12),Z4346,Z7637,(R u12 Z549 12)⟩,⟨(R Z1605 u93 93),(R Z5168 u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2308,Z5777,Z2308,Z2308⟩,⟨Z3454,Z7053,Z3454,Z3454⟩⟩,⟨⟨Z754,Z4584,Z7833,Z754⟩,⟨(R u107 Z1796 107),(R Z5306 u86 86),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2542 121),Z6745,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z7134,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3931,Z7300,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z4956 u78 78),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5465,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2858 120),Z6856,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4200 u86 86) u93 93),Z7506,(R u7 Z342 7)⟩,⟨Z1375,(R (R Z5076 u84 84) u90 90),Z1375,Z1375⟩,⟨(R (R Z2185 u110 110) u122 122),Z5668,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6946,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z565 12),(R Z4393 u93 93),Z7691,(R u12 Z565 12)⟩,⟨(R u1 Z1674 1),(R (R (R Z5194 u86 86) u90 90) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2404,Z5831,Z2404,Z2404⟩,⟨Z3506,Z7073,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z847 65),Z4655,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1844 u52 52),(R (R Z5336 u90 90) u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6763,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3679,Z7162,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7205,(R u65 Z19 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z4706,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u116 Z1864 116),(R Z5376 u90 90),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2657,Z6790,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4094 u78 78),Z7364,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5000 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,Z5504,Z2048,Z2048⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6888,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4266 u90 90),Z7568,(R u65 Z421 65)⟩,⟨Z1403,(R (R Z5107 u84 84) u93 93),Z1403,Z1403⟩,⟨(R u107 Z2236 107),Z5701,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩,⟨⟨Z654,Z4485,Z7748,Z654⟩,⟨Z1735,(R Z5247 u86 86),Z1735,Z1735⟩,⟨(R u107 Z2444 107),Z5871,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3563,Z7095,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,Z7250,(R u1 Z36 1)⟩,⟨Z971,(R (R Z4916 u78 78) u84 84),Z971,Z971⟩,⟨Z1920,(R Z5404 u90 90),Z1920,Z1920⟩,⟨(R (R Z2740 u54 54) u61 61),Z6811,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4130 u84 84),Z7428,(R u7 Z304 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5031 u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u120 Z2072 120),(R Z5549 u93 93),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6906,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4311 u90 90),Z7605,(R (R Z490 u76 76) u90 90)⟩,⟨Z1566,(R Z5141 u84 84),Z1566,Z1566⟩,⟨(R u12 Z2262 12),Z5746,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3427,Z7040,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z4546,Z7782,(R u7 Z723 7)⟩,⟨Z1763,(R Z5285 u86 86),Z1763,Z1763⟩,⟨(R (R Z2504 u110 110) u128 128),Z6733,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3608,Z7118,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7279,(R u65 Z69 65)⟩,⟨Z1041,(R (R Z4941 u78 78) u90 90),Z1041,Z1041⟩,⟨Z1963,Z5443,Z1963,Z1963⟩,⟨Z2837,Z6840,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z330 71),(R Z4167 u84 84),Z7480,(R u71 Z330 71)⟩,⟨Z1349,(R (R (R Z5057 u84 84) u86 86) u90 90),Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z5653,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3217 64),Z6931,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u12 Z553 12),Z4354,Z7648,(R u12 Z553 12)⟩,⟨(R u96 Z1637 96),(R Z5173 u84 84),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5784,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3470,Z7058,Z3470,Z3470⟩⟩,⟨⟨(R Z782 u32 32),Z4623,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1818,(R Z5315 u90 90),Z1818,Z1818⟩,⟨(R u121 Z2551 121),Z6750,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3658,Z7145,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4054 u78 78) u86 86),Z7307,(R u12 Z159 12)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4962 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5471,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2865,Z6860,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z362 71),(R Z4214 u86 86),Z7514,(R u71 Z362 71)⟩,⟨Z1381,(R (R Z5081 u84 84) u90 90),Z1381,Z1381⟩,⟨(R u107 Z2216 107),Z5681,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6951,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z570 12),(R Z4399 u93 93),Z7699,(R u12 Z570 12)⟩,⟨(R u65 Z1694 65),(R (R Z5201 u86 86) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2423 u43 43),Z5838,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3517,Z7077,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),Z4667,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,(R Z5353 u90 90),Z1848,Z1848⟩,⟨(R Z2634 u52 52),Z6767,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3692,Z7173,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z7189,(R u1 Z5 1)⟩,⟨Z877,Z4675,Z877,Z877⟩,⟨Z1853,(R Z5359 u90 90),Z1853,Z1853⟩,⟨(R u116 Z2643 116),Z6775,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4060 u78 78) u90 90),Z7322,(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z4972 u78 78) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5487,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6869,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4230 u86 86),Z7523,(R u71 Z367 71)⟩,⟨Z1388,(R (R Z5087 u84 84) u90 90),Z1388,Z1388⟩,⟨(R u107 Z2222 107),Z5687,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z4408 u93 93),Z7713,Z609⟩,⟨(R u65 Z1703 65),(R Z5210 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2429,Z5845,Z2429,Z2429⟩,⟨Z3527,Z7083,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,Z7221,(R u65 Z25 65)⟩,⟨Z938,Z4730,Z938,Z938⟩,⟨Z1894,(R Z5390 u90 90),Z1894,Z1894⟩,⟨(R u116 Z2694 116),Z6796,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z265,(R Z4108 u78 78),Z7387,Z265⟩,⟨(R u71 Z1175 71),(R Z5010 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2056 u56 56),(R Z5524 u93 93),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4283 u90 90),Z7582,(R u65 Z430 65)⟩,⟨(R u12 Z1414 12),(R (R Z5114 u84 84) u93 93),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u107 Z2241 107),Z5715,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3376,Z7001,Z3376,Z3376⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4494,Z7755,(R (R Z677 u30 30) u46 46)⟩,⟨Z1749,(R Z5254 u86 86),Z1749,Z1749⟩,⟨Z2461,Z6717,Z2461,Z2461⟩,⟨Z3570,Z7101,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7259,(R u1 Z41 1)⟩,⟨Z978,(R (R Z4922 u78 78) u86 86),Z978,Z978⟩,⟨Z1925,(R Z5411 u90 90),Z1925,Z1925⟩,⟨Z2757,Z6819,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z318 71),(R Z4142 u84 84),Z7440,(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5037 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z5566 u93 93),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6918,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4328,Z7613,(R u12 Z499 12)⟩,⟨(R u96 Z1584 96),(R Z5151 u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u107 Z2274 107),Z5766,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3439,Z7045,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z740 71),Z4562,Z7808,(R u71 Z740 71)⟩,⟨Z1771,(R Z5293 u86 86),Z1771,Z1771⟩,⟨(R u57 Z2512 57),Z6738,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7124,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,Z7289,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4947 u78 78) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5449,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2850 u56 56),Z6845,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4182 u84 84),Z7494,(R u7 Z335 7)⟩,⟨Z1364,(R (R Z5065 u84 84) u86 86),Z1364,Z1364⟩,⟨(R (R Z2159 u46 46) u58 58),Z5659,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3237 u61 61),Z6936,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z558 12),(R Z4374 u93 93),Z7667,(R u12 Z558 12)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5181 u84 84),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2339,Z5819,Z2339,Z2339⟩,⟨Z3489,Z7063,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),Z4642,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R Z5321 u90 90),Z1825,Z1825⟩,⟨(R (R Z2584 u52 52) u58 58),Z6755,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3668,Z7151,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7195,(R u1 Z12 1)⟩,⟨Z887,Z4688,Z887,Z887⟩,⟨Z1857,(R Z5366 u90 90),Z1857,Z1857⟩,⟨(R u116 Z2647 116),Z6783,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z194,(R (R Z4068 u78 78) u93 93),Z7339,Z194⟩,⟨(R u7 Z1146 7),(R Z4991 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5492,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6877,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z386,(R Z4248 u86 86),Z7527,Z386⟩,⟨Z1392,(R Z5095 u84 84),Z1392,Z1392⟩,⟨(R u107 Z2226 107),Z5692,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3328,Z6978,Z3328,Z3328⟩⟩,⟨⟨Z625,(R Z4419 u93 93),Z7735,Z625⟩,⟨Z1718,(R Z5220 u86 86),Z1718,Z1718⟩,⟨(R u107 Z2433 107),Z5852,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3534,Z7087,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,Z7234,(R u65 Z29 65)⟩,⟨Z956,(R (R (R Z4905 u78 78) u84 84) u90 90),Z956,Z956⟩,⟨Z1899,(R Z5395 u90 90),Z1899,Z1899⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6801,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z270,(R Z4118 u78 78),Z7405,Z270⟩,⟨Z1194,(R Z5015 u78 78),Z1194,Z1194⟩,⟨Z2061,(R Z5528 u93 93),Z2061,Z2061⟩,⟨(R u57 Z3019 57),Z6897,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4292 u90 90),Z7590,(R u12 Z452 12)⟩,⟨Z1464,(R Z5131 u84 84),Z1464,Z1464⟩,⟨(R u12 Z2255 12),Z5733,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3384,Z7022,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),Z4508,Z7769,(R u7 Z710 7)⟩,⟨Z1756,(R Z5266 u86 86),Z1756,Z1756⟩,⟨(R u64 Z2474 64),Z6722,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3589,Z7106,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,Z7266,(R u65 Z62 65)⟩,⟨Z987,(R (R Z4931 u78 78) u86 86),Z987,Z987⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5419 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6829,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4150 u84 84),Z7455,(R u71 Z322 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5045 u78 78),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5571 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u64 Z3077 64),Z6922,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4340,Z7620,(R Z540 u76 76)⟩,⟨(R u96 Z1589 96),(R Z5156 u84 84),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2285,Z5770,Z2285,Z2285⟩,⟨Z3449,Z7049,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),Z4575,Z7822,(R u71 Z748 71)⟩,⟨(R Z1789 u43 43),(R Z5301 u86 86),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2535 121),Z6742,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,Z7131,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,Z7297,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R (R Z4952 u78 78) u93 93),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z5457,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2854 120),Z6850,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4191 u86 86) u90 90),Z7498,(R u7 Z339 7)⟩,⟨Z1372,(R (R Z5071 u84 84) u86 86),Z1372,Z1372⟩,⟨Z2171,Z5665,Z2171,Z2171⟩,⟨Z3257,Z6940,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z562 12),(R Z4384 u93 93),Z7677,(R u12 Z562 12)⟩,⟨(R u1 Z1663 1),(R Z5188 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5827,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,Z7070,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),Z4650,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R Z5326 u90 90),Z1833,Z1833⟩,⟨(R u116 Z2590 116),Z6759,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3674,Z7155,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,Z7199,(R u1 Z16 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4702,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u116 Z1861 116),(R Z5372 u90 90),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2652,Z6787,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4084 u78 78),Z7356,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4996 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2031,Z5498,Z2031,Z2031⟩,⟨(R u57 Z2945 57),Z6885,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4256 u90 90),Z7547,(R u1 Z398 1)⟩,⟨(R u12 Z1397 12),(R Z5100 u84 84),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u107 Z2233 107),Z5697,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3351,Z6988,Z3351,Z3351⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4474,Z7744,(R (R Z650 u78 78) u93 93)⟩,⟨Z1729,(R (R Z5228 u86 86) u93 93),Z1729,Z1729⟩,⟨(R u107 Z2438 107),Z5864,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3548,Z7091,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,Z7243,(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R Z4913 u78 78) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1905,(R Z5399 u90 90),Z1905,Z1905⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6807,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4126 u84 84) u90 90),Z7413,(R Z296 u86 86)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5020 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2069,(R Z5540 u93 93),Z2069,Z2069⟩,⟨(R u57 Z3031 57),Z6902,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4306 u90 90),Z7594,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5136 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,Z5741,Z2259,Z2259⟩,⟨Z3390,Z7037,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z4524,Z7776,(R u7 Z719 7)⟩,⟨Z1760,(R Z5273 u86 86),Z1760,Z1760⟩,⟨Z2498,Z6726,Z2498,Z2498⟩,⟨Z3595,Z7111,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7273,(R u65 Z66 65)⟩,⟨Z1023,(R (R Z4936 u78 78) u86 86),Z1023,Z1023⟩,⟨Z1951,(R Z5425 u93 93),Z1951,Z1951⟩,⟨(R Z2771 u125 125),Z6834,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4162 u84 84),Z7474,(R u71 Z327 71)⟩,⟨Z1341,(R Z5052 u78 78),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5580 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 Z3117 116),Z6926,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z550 12),Z4347,Z7639,(R u12 Z550 12)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5170 u84 84),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2310,Z5778,Z2310,Z2310⟩,⟨Z3456,Z7054,Z3456,Z3456⟩⟩,⟨⟨Z758,Z4586,Z7834,Z758⟩,⟨(R u107 Z1799 107),(R Z5308 u86 86),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2544 121),Z6747,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3649,Z7136,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z3947,Z7301,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4958 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5466,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2859 120),Z6857,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4206 u86 86),Z7508,(R u7 Z343 7)⟩,⟨Z1376,(R (R Z5077 u84 84) u90 90),Z1376,Z1376⟩,⟨(R Z2186 u122 122),Z5670,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6947,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4394 u93 93),Z7692,(R u12 Z566 12)⟩,⟨(R u1 Z1675 1),(R (R Z5196 u86 86) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2411,Z5833,Z2411,Z2411⟩,⟨Z3509,Z7074,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z849 65),Z4659,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,(R (R Z5338 u90 90) u93 93),Z1845,Z1845⟩,⟨Z2613,Z6764,Z2613,Z2613⟩,⟨Z3689,Z7163,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,Z7207,(R u65 Z20 65)⟩,⟨Z917,Z4707,Z917,Z917⟩,⟨Z1866,(R Z5377 u90 90),Z1866,Z1866⟩,⟨Z2658,Z6792,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4095 u78 78),Z7377,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5001 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,Z5505,Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z6889,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4272 u90 90),Z7570,(R u65 Z422 65)⟩,⟨(R u12 Z1404 12),(R (R Z5108 u84 84) u93 93),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u107 Z2237 107),Z5703,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3359,Z6996,Z3359,Z3359⟩⟩,⟨⟨Z657,Z4486,Z7749,Z657⟩,⟨Z1740,(R Z5248 u86 86),Z1740,Z1740⟩,⟨(R u107 Z2446 107),Z6713,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3564,Z7096,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3808,Z7251,(R u1 Z37 1)⟩,⟨Z972,(R (R Z4917 u78 78) u84 84),Z972,Z972⟩,⟨Z1921,(R Z5406 u90 90),Z1921,Z1921⟩,⟨(R (R Z2741 u54 54) u61 61),Z6812,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4131 u84 84),Z7436,(R u7 Z306 7)⟩,⟨Z1235,(R Z5032 u78 78),Z1235,Z1235⟩,⟨(R u120 Z2073 120),(R Z5550 u93 93),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3048 121),Z6909,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4315 u93 93),Z7606,(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1574 u32 32),(R Z5142 u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u107 Z2269 107),Z5748,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3428,Z7041,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),Z4547,Z7783,(R u7 Z725 7)⟩,⟨Z1764,(R Z5288 u86 86),Z1764,Z1764⟩,⟨(R Z2505 u128 128),Z6734,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3609,Z7120,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,Z7280,(R u65 Z70 65)⟩,⟨Z1044,(R (R Z4942 u78 78) u90 90),Z1044,Z1044⟩,⟨(R (R Z1971 u110 110) u118 118),Z5444,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2838,Z6841,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z331 71),(R Z4168 u84 84),Z7489,(R u71 Z331 71)⟩,⟨Z1355,(R (R Z5058 u84 84) u86 86),Z1355,Z1355⟩,⟨(R u121 Z2128 121),Z5655,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3219 64),Z6932,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z554 12),Z4356,Z7649,(R u12 Z554 12)⟩,⟨(R u96 Z1638 96),(R Z5174 u84 84),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5785,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,Z7059,Z3472,Z3472⟩⟩,⟨⟨(R u96 Z794 96),Z4624,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1819,(R Z5316 u90 90),Z1819,Z1819⟩,⟨Z2556,Z6751,Z2556,Z2556⟩,⟨Z3661,Z7146,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4055 u78 78) u86 86),Z7308,(R u12 Z161 12)⟩,⟨Z1129,(R Z4964 u78 78),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5472,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2866,Z6862,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z363 71),(R Z4224 u86 86),Z7515,(R u71 Z363 71)⟩,⟨Z1384,(R (R Z5082 u84 84) u90 90),Z1384,Z1384⟩,⟨(R u107 Z2217 107),Z5682,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6953,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z572 12),(R Z4400 u93 93),Z7705,(R u12 Z572 12)⟩,⟨(R u65 Z1695 65),(R (R Z5204 u86 86) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2425,Z5839,Z2425,Z2425⟩,⟨Z3519,Z7078,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),Z4668,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1849,(R Z5355 u90 90),Z1849,Z1849⟩,⟨(R Z2635 u52 52),Z6768,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3694,Z7178,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,Z7191,(R u1 Z6 1)⟩,⟨Z879,Z4679,Z879,Z879⟩,⟨(R u116 Z1854 116),(R Z5361 u90 90),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2644 116),Z6779,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4063 u78 78),Z7326,(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z4975 u78 78) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5488,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6870,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4235 u86 86),Z7524,(R u71 Z368 71)⟩,⟨Z1389,(R (R Z5088 u84 84) u93 93),Z1389,Z1389⟩,⟨(R u107 Z2223 107),Z5688,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3322,Z6972,Z3322,Z3322⟩⟩,⟨⟨Z615,(R Z4414 u93 93),Z7718,Z615⟩,⟨(R u65 Z1704 65),(R Z5212 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2430,Z5846,Z2430,Z2430⟩,⟨Z3528,Z7084,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,Z7223,(R u65 Z26 65)⟩,⟨Z940,Z4731,Z940,Z940⟩,⟨Z1895,(R Z5391 u90 90),Z1895,Z1895⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6798,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z267,(R Z4114 u78 78),Z7398,Z267⟩,⟨Z1177,(R Z5011 u78 78),Z1177,Z1177⟩,⟨Z2057,(R Z5525 u93 93),Z2057,Z2057⟩,⟨(R u121 Z2963 121),Z6894,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4286 u90 90),Z7584,(R u65 Z431 65)⟩,⟨(R u96 Z1427 96),(R Z5127 u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2242,Z5716,Z2242,Z2242⟩,⟨Z3378,Z7003,Z3378,Z3378⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4495,Z7756,(R (R Z678 u30 30) u46 46)⟩,⟨Z1750,(R Z5256 u86 86),Z1750,Z1750⟩,⟨(R u64 Z2462 64),Z6719,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3572,Z7102,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,Z7261,(R u1 Z42 1)⟩,⟨Z981,(R (R Z4925 u78 78) u86 86),Z981,Z981⟩,⟨Z1928,(R Z5413 u90 90),Z1928,Z1928⟩,⟨Z2758,Z6821,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z319 71),(R Z4143 u84 84),Z7446,(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5038 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R Z5567 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6919,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4330,Z7614,(R Z519 u43 43)⟩,⟨(R u96 Z1585 96),(R Z5152 u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u107 Z2276 107),Z5767,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3443,Z7046,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4564,Z7818,(R u71 Z742 71)⟩,⟨Z1777,(R Z5294 u86 86),Z1777,Z1777⟩,⟨(R u57 Z2516 57),Z6739,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3633,Z7128,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7293,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u86 86),(R (R Z4948 u78 78) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5450,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2851,Z6847,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z336 7),(R Z4183 u84 84),Z7495,(R u7 Z336 7)⟩,⟨Z1365,(R (R Z5066 u84 84) u86 86),Z1365,Z1365⟩,⟨(R (R Z2161 u46 46) u58 58),Z5661,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3254,Z6937,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z559 12),(R Z4376 u93 93),Z7673,(R u12 Z559 12)⟩,⟨(R u96 Z1649 96),(R Z5182 u84 84),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5821,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3491,Z7064,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z817 1),Z4643,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R Z5322 u90 90),Z1827,Z1827⟩,⟨(R (R Z2585 u54 54) u58 58),Z6756,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3670,Z7152,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,Z7196,(R u1 Z13 1)⟩,⟨Z889,Z4690,Z889,Z889⟩,⟨(R u116 Z1858 116),(R Z5368 u90 90),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2648 116),Z6784,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4076 u78 78),Z7347,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4992 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5493,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z6878,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R Z4252 u86 86),Z7530,Z387⟩,⟨Z1393,(R Z5096 u84 84),Z1393,Z1393⟩,⟨(R u107 Z2228 107),Z5693,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3337,Z6982,Z3337,Z3337⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4420 u93 93),Z7741,(R (R Z646 u78 78) u93 93)⟩,⟨Z1723,(R Z5221 u86 86),Z1723,Z1723⟩,⟨(R u107 Z2434 107),Z5855,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3545,Z7088,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z7240,(R u65 Z30 65)⟩,⟨Z958,(R (R Z4906 u78 78) u84 84),Z958,Z958⟩,⟨Z1900,(R Z5396 u90 90),Z1900,Z1900⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6802,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z286,(R Z4120 u78 78),Z7407,Z286⟩,⟨(R Z1203 u32 32),(R Z5016 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u120 Z2064 120),(R Z5530 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4295 u90 90),Z7591,(R u12 Z453 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5132 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,Z5734,Z2256,Z2256⟩,⟨Z3385,Z7023,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),Z4510,Z7770,(R u7 Z713 7)⟩,⟨Z1757,(R Z5269 u86 86),Z1757,Z1757⟩,⟨Z2485,Z6723,Z2485,Z2485⟩,⟨Z3591,Z7107,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,Z7267,(R u65 Z63 65)⟩,⟨(R Z992 u52 52),(R (R Z4932 u78 78) u86 86),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5420 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6831,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4152 u84 84),Z7461,(R u71 Z324 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5046 u78 78),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),(R Z5575 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6923,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z547 12),Z4342,Z7623,(R u12 Z547 12)⟩,⟨Z1597,(R Z5165 u84 84),Z1597,Z1597⟩,⟨(R Z2294 u76 76),Z5772,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3451,Z7050,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),Z4582,Z7823,(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),(R Z5302 u86 86),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2538 121),Z6743,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3644,Z7132,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3903 u84 84),Z7298,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z4954 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z5462,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2855 120),Z6851,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4196 u86 86),Z7502,(R u7 Z340 7)⟩,⟨Z1373,(R (R Z5072 u84 84) u86 86),Z1373,Z1373⟩,⟨Z2177,Z5666,Z2177,Z2177⟩,⟨(R (R Z3258 u125 125) u128 128),Z6941,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4391 u93 93),Z7689,(R u12 Z563 12)⟩,⟨(R u1 Z1666 1),(R Z5192 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2347 u125 125),Z5828,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,Z7071,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),Z4651,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R (R Z5328 u90 90) u93 93),Z1836,Z1836⟩,⟨Z2596,Z6760,Z2596,Z2596⟩,⟨Z3675,Z7158,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,Z7203,(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4703,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1862,(R Z5374 u90 90),Z1862,Z1862⟩,⟨Z2655,Z6788,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4091 u78 78),Z7357,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4997 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,Z5501,Z2035,Z2035⟩,⟨(R u57 Z2946 57),Z6886,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4259 u90 90) u93 93),Z7552,(R u65 Z415 65)⟩,⟨Z1398,(R Z5101 u84 84),Z1398,Z1398⟩,⟨(R u107 Z2234 107),Z5698,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3352,Z6993,Z3352,Z3352⟩⟩,⟨⟨(R Z651 u93 93),Z4475,Z7745,(R Z651 u93 93)⟩,⟨Z1731,(R (R Z5233 u86 86) u93 93),Z1731,Z1731⟩,⟨(R u107 Z2439 107),Z5865,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3550,Z7092,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,Z7244,(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R (R Z4914 u78 78) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1909,(R Z5401 u90 90),Z1909,Z1909⟩,⟨Z2719,Z6808,Z2719,Z2719⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4127 u84 84) u90 90),Z7417,(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5029 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u120 Z2070 120),(R Z5541 u93 93),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3033 57),Z6903,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4307 u90 90),Z7596,(R (R Z488 u76 76) u78 78)⟩,⟨Z1553,(R Z5137 u84 84),Z1553,Z1553⟩,⟨(R u12 Z2260 12),Z5742,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3424,Z7038,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),Z4535,Z7777,(R u7 Z720 7)⟩,⟨Z1761,(R Z5275 u86 86),Z1761,Z1761⟩,⟨(R (R Z2501 u110 110) u128 128),Z6731,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3596,Z7112,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,Z7274,(R u65 Z67 65)⟩,⟨Z1032,(R (R Z4937 u78 78) u90 90),Z1032,Z1032⟩,⟨Z1954,(R Z5429 u93 93),Z1954,Z1954⟩,⟨Z2825,Z6835,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4163 u84 84),Z7475,(R u71 Z328 71)⟩,⟨Z1346,(R Z5053 u78 78),Z1346,Z1346⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5582 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6927,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z551 12),Z4348,Z7646,(R u12 Z551 12)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5171 u84 84),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5781,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3458,Z7055,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z771 12),Z4587,Z7837,(R u12 Z771 12)⟩,⟨(R u107 Z1805 107),(R Z5309 u86 86),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2548 121),Z6748,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z7139,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4051 u78 78) u84 84),Z7302,(R u12 Z156 12)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4959 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5468,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2860 120),Z6858,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4208 u86 86),Z7512,(R u7 Z344 7)⟩,⟨Z1378,(R (R Z5078 u84 84) u90 90),Z1378,Z1378⟩,⟨(R (R Z2187 u110 110) u122 122),Z5671,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z3263 u125 125),Z6949,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4395 u93 93),Z7693,(R u12 Z567 12)⟩,⟨(R u65 Z1689 65),(R (R Z5198 u86 86) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2415,Z5834,Z2415,Z2415⟩,⟨Z3512,Z7075,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z851 65),Z4660,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1846,(R (R Z5339 u90 90) u93 93),Z1846,Z1846⟩,⟨Z2629,Z6765,Z2629,Z2629⟩,⟨Z3690,Z7164,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7209,(R u65 Z21 65)⟩,⟨Z922,Z4715,Z922,Z922⟩,⟨Z1871,(R Z5378 u90 90),Z1871,Z1871⟩,⟨Z2659,Z6793,Z2659,Z2659⟩⟩,⟨⟨Z247,(R Z4096 u78 78),Z7383,Z247⟩,⟨(R u71 Z1171 71),(R Z5002 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u56 56),Z5508,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2956 121),Z6890,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4274 u90 90),Z7572,(R u65 Z424 65)⟩,⟨(R u12 Z1408 12),(R (R Z5109 u84 84) u93 93),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u107 Z2238 107),Z5704,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3372,Z6997,Z3372,Z3372⟩⟩,⟨⟨Z663,Z4487,Z7750,Z663⟩,⟨Z1743,(R Z5250 u86 86),Z1743,Z1743⟩,⟨Z2451,Z6714,Z2451,Z2451⟩,⟨Z3566,Z7097,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3809,Z7252,(R u1 Z38 1)⟩,⟨Z973,(R (R Z4919 u78 78) u84 84),Z973,Z973⟩,⟨Z1922,(R Z5407 u90 90),Z1922,Z1922⟩,⟨(R (R Z2743 u54 54) u61 61),Z6813,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4132 u84 84),Z7437,(R u7 Z309 7)⟩,⟨(R u57 Z1239 57),(R Z5034 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2074,(R Z5559 u93 93),Z2074,Z2074⟩,⟨(R u121 Z3055 121),Z6911,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4316 u93 93),Z7607,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1577 u32 32),(R Z5146 u84 84),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u107 Z2270 107),Z5749,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3430,Z7042,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z733 71),Z4548,Z7784,(R u71 Z733 71)⟩,⟨Z1765,(R Z5290 u86 86),Z1765,Z1765⟩,⟨(R (R Z2506 u110 110) u128 128),Z6735,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3610,Z7121,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,Z7282,(R u65 Z71 65)⟩,⟨Z1046,(R (R Z4944 u78 78) u90 90),Z1046,Z1046⟩,⟨(R Z1972 u110 110),Z5446,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2843,Z6842,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z332 71),(R Z4171 u84 84),Z7490,(R u71 Z332 71)⟩,⟨Z1358,(R (R (R Z5059 u84 84) u86 86) u93 93),Z1358,Z1358⟩,⟨Z2136,Z5656,Z2136,Z2136⟩,⟨(R u64 Z3220 64),Z6933,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z555 12),Z4362,Z7654,(R u12 Z555 12)⟩,⟨(R u96 Z1640 96),(R Z5176 u84 84),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2332,Z5788,Z2332,Z2332⟩,⟨Z3473,Z7060,Z3473,Z3473⟩⟩,⟨⟨(R u96 Z804 96),Z4627,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1820,(R Z5317 u90 90),Z1820,Z1820⟩,⟨Z2560,Z6752,Z2560,Z2560⟩,⟨Z3663,Z7147,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4056 u78 78) u86 86),Z7309,Z164⟩,⟨(R u7 Z1132 7),(R Z4965 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5481,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2868,Z6863,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z364 71),(R Z4226 u86 86),Z7516,(R u71 Z364 71)⟩,⟨Z1385,(R (R Z5083 u84 84) u90 90),Z1385,Z1385⟩,⟨(R u107 Z2219 107),Z5683,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3317,Z6955,Z3317,Z3317⟩⟩,⟨⟨Z599,(R Z4403 u93 93),Z7706,Z599⟩,⟨(R u65 Z1698 65),(R (R Z5206 u86 86) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2426 u43 43),Z5841,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3521,Z7079,Z3521,Z3521⟩⟩,⟨⟨Z859,Z4670,Z859,Z859⟩,⟨(R u116 Z1850 116),(R Z5356 u90 90),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2637 u52 52),Z6769,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,Z7182,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39591 ok39591)
