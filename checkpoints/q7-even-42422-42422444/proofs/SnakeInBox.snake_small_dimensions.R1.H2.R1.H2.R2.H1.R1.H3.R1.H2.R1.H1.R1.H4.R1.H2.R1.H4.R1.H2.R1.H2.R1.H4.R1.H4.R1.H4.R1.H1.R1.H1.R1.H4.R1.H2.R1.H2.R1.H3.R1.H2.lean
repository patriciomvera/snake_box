import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s29977 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1143997877296545816) (lf 8781650089261079969866) (lf 90117)) (node (lf 123705863938193) (lf 9371783744745506291740) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276495052932) (lf 1116994970223247418) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584145509) (lf 972865489837752332) (lf 7584145509) (lf 7584145509))) (node (node (lf 1663115) (lf 1053944574500093963) (lf 1663115) (lf 1663115)) (node (lf 101166882275492) (lf 94565516705836) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465223) (lf 1144026463994773580) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 7305793441184017317910) (lf 8121147447) (lf 8121147447))) (node (node (lf 1466515) (lf 1117012563684425818) (lf 1466515) (lf 1466515)) (node (lf 11215908654132681342992) (lf 9371783757939645825076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804250415303) (lf 1117018059967430756) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 972886381901168672) (lf 3244303) (lf 3244303))) (node (node (lf 14564139161) (lf 837753097870065688) (lf 14564139161) (lf 14564139161)) (node (lf 104466155389082) (lf 8486340043499488362550) (lf 104466155389082) (lf 104466155389082)) (node (lf 140202699579551) (lf 972868788104249352) (lf 140202699579551) (lf 140202699579551)) (node (lf 3490133) (lf 972881984928333872) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204359) (lf 1053936880133685292) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 9371954881531346681884) (lf 12013887651) (lf 12013887651)) (node (lf 581701) (lf 1053958868151468096) (lf 581701) (lf 581701)) (node (lf 131407411962059) (lf 7453277316283856453644) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6346382602072256233604) (lf 125353654517824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204227498147) (lf 8043744281021662281772) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 9372062998708729348180) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 7305658335394219212826) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147957893) (lf 1053967666459263076) (lf 12147957893) (lf 12147957893)) (node (lf 12550824099) (lf 9371864822732938641460) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 828739306377019400) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326235) (lf 972885282657959972) (lf 3326235) (lf 3326235))) (node (node (lf 120407194820755) (lf 9371864807339775852568) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956087) (lf 9371900852629469298742) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025113761) (lf 909828288926007304) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490145) (lf 909834889216999492) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 1035926877187244043) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 8633886968994110799916) (lf 11611185285) (lf 11611185285)) (node (lf 120410416455883) (lf 1117012562409111616) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485287) (lf 8781541968785162420236) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433735) (lf 1035940073810214988) (lf 1433735) (lf 1433735)) (node (lf 3288702989) (lf 9371954890327439704108) (lf 3288702989) (lf 3288702989)) (node (lf 1728595) (lf 1144031961552912470) (lf 1728595) (lf 1728595)) (node (lf 17114783935) (lf 972891879056736282) (lf 17114783935) (lf 17114783935))) (node (node (lf 47832447000599) (lf 128650377510923) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 8265123228703135580212) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224209946) (lf 6493947543058389352456) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375413) (lf 1071957877524906022) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 9150611964845915668504) (lf 2214846491) (lf 2214846491)) (node (lf 4362592289) (lf 963872580610555962) (lf 4362592289) (lf 4362592289)) (node (lf 15504007363) (lf 8191237149027105013768) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 1071978769453793374) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 1035927979182309430) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 7822257251347178405932) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 1144040757645852736) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 828752501456273430) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 1053959967663112203) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 8043600170231632674868) (lf 7449468971) (lf 7449468971)) (node (lf 22817710148) (lf 9371972933313251541088) (lf 22817710148) (lf 22817710148)) (node (lf 3449251) (lf 855785095008075808) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 6641602569237720039448) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622839) (lf 9150611980239078457396) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 972865489569316872) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162443) (lf 972874287944171562) (lf 3162443) (lf 3162443))) (node (node (lf 14966579355) (lf 810733699129049116) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 8486466146488078221370) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449927719) (lf 7453160222693544607756) (lf 7449927719) (lf 7449927719)) (node (lf 126452897726475) (lf 8191246189211708604484) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 548871) (lf 85771235622940) (lf 548871) (lf 548871)) (node (lf 1008894837821472912) (lf 1026906483658850332) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6912925767) (lf 963882476215304256) (lf 6912925767) (lf 6912925767)) (node (lf 991335) (lf 972867688861040652) (lf 991335) (lf 991335))) (node (node (lf 42333143932933) (lf 1116994971498381370) (lf 42333143932933) (lf 42333143932933)) (node (lf 101166882259080) (lf 8043699245025388494892) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731147) (lf 9371909876321398472788) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 8191246163922941165590) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1035951066443415563) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 981883680853590068) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 1117019159479058534) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162391) (lf 8781587015776552484896) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 1026904284635594776) (lf 1269787) (lf 1269787)) (node (lf 483381) (lf 963870381587300406) (lf 483381) (lf 483381)) (node (lf 9371954918371161129118) (lf 828755799051681800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490135) (lf 8781541988576371720240) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335435) (lf 1116987274916986924) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 9150638988642703196188) (lf 55528894341157) (lf 55528894341157)) (node (lf 581641) (lf 981902372551442496) (lf 581641) (lf 581641)) (node (lf 130857656139978) (lf 882806691430170636) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 253963) (lf 128649974513675) (lf 253963) (lf 253963)) (node (lf 129205167022243) (lf 9371909854331165917228) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965261) (lf 9150566962934502342742) (lf 7583965261) (lf 7583965261)) (node (lf 16712130777) (lf 8191120065332397817882) (lf 16712130777) (lf 16712130777))) (node (node (lf 14295474309) (lf 1117018061242564708) (lf 14295474309) (lf 14295474309)) (node (lf 169328347856932) (lf 8486457135990288580660) (lf 169328347856932) (lf 169328347856932)) (node (lf 136903762026649) (lf 5682272789415183171592) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195173) (lf 7305676356389798494246) (lf 3195173) (lf 3195173))) (node (node (lf 8043492070650799079562) (lf 8265105198911463276568) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309471) (lf 8486529194683838267446) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272225) (lf 1071957875511640072) (lf 15101272225) (lf 15101272225)) (node (lf 3391851) (lf 1071964475802632260) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1155205) (lf 1116991672695062580) (lf 1155205) (lf 1155205)) (node (lf 15369281669) (lf 6863008545114027376684) (lf 15369281669) (lf 15369281669)) (node (lf 129207314784459) (lf 1053965465221333056) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485231) (lf 8781559983183671934988) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695919) (lf 112159515082828) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 9371972904725949218860) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1008926170815397978) (lf 14430150867) (lf 14430150867)) (node (lf 140204310388927) (lf 972867690203217952) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84023517546408279848181766) (lf 136348770959472) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 981883682330198068) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 7305604282303086018568) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 7674737338654227218470) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 9150638986443679940632) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1035930175722225722) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 8191246156226359771144) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3449251) (lf 8191237178713918963774) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9731907717) (lf 1144014370239397942) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 8633913990591875072044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104460) (lf 136347495825472) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1666396739890462770) (lf 828759098526138390) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940557) (lf 1144031962157006934) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 819754095744565300) (lf 11879702699) (lf 11879702699)) (node (lf 14564368581) (lf 9371981940512506298464) (lf 14564368581) (lf 14564368581)) (node (lf 3178761) (lf 118759605141536) (lf 3178761) (lf 3178761))) (node (node (lf 10805780631) (lf 8043555118842196099096) (lf 10805780631) (lf 10805780631)) (node (lf 136901614280857) (lf 9150620987438333214772) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025195735) (lf 828752500516749320) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293515) (lf 7305766430581369323562) (lf 3293515) (lf 3293515))) (node (node (lf 8191210140627843104918) (lf 8633886960198017777692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6778691653) (lf 9150566947541339553850) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526567) (lf 828747003226963980) (lf 131407143526567) (lf 131407143526567)) (node (lf 837753097467133963) (lf 8191291225207982391364) (lf 837753097467133963) (lf 837753097467133963))))) (node (node (node (node (lf 548899) (lf 810742494416699403) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 1116978477548437532) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 112157702848576) (lf 127008023044291) (lf 127008023044291)) (node (lf 991345) (lf 8781397853597086302220) (lf 991345) (lf 991345))) (node (node (lf 95117487743109) (lf 116557292929088) (lf 95117487743109) (lf 95117487743109)) (node (lf 58827831861283) (lf 9150503889449974857772) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448523) (lf 9150611997831264501844) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 999917874599149590) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147957907) (lf 123154362925152) (lf 12147957907) (lf 12147957907)) (node (lf 3959873587) (lf 1053941275965259828) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 9372063010803357253738) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293463) (lf 7010528450110397169700) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 1116976278525181976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532525) (lf 1035927976698970166) (lf 532525) (lf 532525)) (node (lf 53332689952801) (lf 8191120055436793167880) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473755) (lf 8781650074967428808752) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 98960341893131) (lf 1597603) (lf 1597603)) (node (lf 10773348927599370608644) (lf 810742495222071340) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 663561) (lf 1053959967663112256) (lf 663561) (lf 663561)) (node (lf 1071985919098699946) (lf 118759604977676) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 136347495432203) (lf 1187975) (lf 1187975)) (node (lf 8633913990596238000266) (lf 981879284283686956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573325) (lf 9150593984532266614870) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089087) (lf 936849887898239002) (lf 2089087) (lf 2089087))) (node (node (lf 954848893111255172) (lf 1053968765970890854) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 101167217918116) (lf 9371900851529957670964) (lf 101167217918116) (lf 101167217918116)) (node (lf 9150593986187843240088) (lf 7010438362724686807048) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3260711) (lf 8781442903887011250214) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 9150566928849641881624) (lf 1286173) (lf 1286173)) (node (lf 140200551833775) (lf 1035927977370370102) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913040483) (lf 7674701293364533772296) (lf 6913040483) (lf 6913040483)) (node (lf 3285391) (lf 999907981276201030) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1613957) (lf 837769595577647158) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 8043600165833586163756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314768067) (lf 1035953265466703936) (lf 129207314768067) (lf 129207314768067)) (node (lf 1144045712696787118) (lf 828747003898052630) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 2214731789) (lf 1144030862041055243) (lf 2214731789) (lf 2214731789)) (node (lf 95119165653132) (lf 9150638997438796218412) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698602707) (lf 9371972930014716657754) (lf 14698602707) (lf 14698602707)) (node (lf 2089209) (lf 7305676353091263610912) (lf 2089209) (lf 2089209))) (node (node (lf 118209782145171) (lf 6346382606463792283672) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 8486511179185817124916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489179290) (lf 8191047997842755108872) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277119) (lf 8781559997477323096102) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 6862963500321660567580) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1144016568389730362) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 972891877848776712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3219847) (lf 8781541996272953114686) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 963872580610506763) (lf 1138699) (lf 1138699)) (node (lf 12416589991) (lf 918828887084367916) (lf 12416589991) (lf 12416589991)) (node (lf 112713566560397) (lf 9150539935839179931724) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 891813891356016662) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 1008926172627337306) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 7896044232040197341236) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672326) (lf 9372063005305799114848) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293449) (lf 7674701306558673305632) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929289) (lf 810731500105793560) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576050203) (lf 9371999930721760002100) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862871) (lf 972867688592605192) (lf 140202833862871) (lf 140202833862871)) (node (lf 3440973) (lf 8781541985277836836906) (lf 3440973) (lf 3440973))) (node (node (lf 53330676293661) (lf 6863008536317934354460) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 8486529196882861523002) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 7453178237092054122508) (lf 131407143297191) (lf 131407143297191)) (node (lf 1008889888475185176) (lf 972891882009526342) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 1204357) (lf 94567328645164) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 8412724189696705167388) (lf 15235063971) (lf 15235063971)) (node (lf 1035945575395639430) (lf 981901273039798336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630363545429098570) (lf 7453250294686092181516) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293049477) (lf 119852807749643) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 8412670155297269645356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1053958868554301524) (lf 13893198023) (lf 13893198023)) (node (lf 17114783959) (lf 7305631313796454940698) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295670931) (lf 1144037459110920203) (lf 14295670931) (lf 14295670931)) (node (lf 12148170899) (lf 7822338320538517733428) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 6051162634893771505672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 972874287541518372) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 8265060162915189489688) (lf 120407194837147) (lf 120407194837147)) (node (lf 368669) (lf 1144014369366474806) (lf 368669) (lf 368669)) (node (lf 123710025179345) (lf 972874285662470152) (lf 123710025179345) (lf 123710025179345)) (node (lf 3318163) (lf 118760007991358) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 963869285632622644) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 8043591158634331406380) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291179273090748661770) (lf 1008926169741606976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574823) (lf 7453367388276404027404) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302667) (lf 981896874993221643) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 8486511174787770613804) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912791199888) (lf 1035945569556414550) (lf 114912791199888) (lf 114912791199888)) (node (lf 1720444884563509310) (lf 8191210137324945391642) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954862087519273092) (lf 1117019160754192486) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11437512784544503578646) (lf 8486466143189543338036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 8191029983444245594120) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 909828290939273254) (lf 3309867) (lf 3309867))) (node (node (lf 10537361549) (lf 8634085116382599184408) (lf 10537361549) (lf 10537361549)) (node (lf 1144019321196298398) (lf 1144014369366868022) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15772459235) (lf 7305793433487435923464) (lf 15772459235) (lf 15772459235)) (node (lf 3482023) (lf 999913478834339920) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 963870384875814966) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 819749697698054188) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058123378647646346) (lf 1144039658134208576) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210993) (lf 6493974572352735019030) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473609) (lf 1008923973604081750) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 9372062976718496792620) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1144034160576168026) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 7674638256163890004000) (lf 3195139) (lf 3195139))) (node (node (lf 7896026202252887867526) (lf 8486204919017992585240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 9371954894725486215220) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034775) (lf 7231844327605877866504) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211591) (lf 8781650069469870669862) (lf 3211591) (lf 3211591))) (node (node (lf 12819112095) (lf 8486276978811053899804) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 954865383100809274) (lf 14161600707) (lf 14161600707)) (node (lf 125909249589412) (lf 5682272791614206427148) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408255) (lf 999917877283504190) (lf 3408255) (lf 3408255)))) (node (node (node (lf 614411) (lf 1008908580441292858) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 1008900880973955116) (lf 11879620745) (lf 11879620745)) (node (lf 114362968260748) (lf 1026932872743518284) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023543) (lf 1071957876451164182) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1053962166686400523) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 8486340042399976734772) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 9371981942711529554020) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260685) (lf 7674728328156437577760) (lf 3260685) (lf 3260685))) (node (node (lf 12416458905) (lf 6863008534118911098904) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 7822257256844736544822) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099679) (lf 7010510420318724866056) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375445) (lf 936849889374634032) (lf 3375445) (lf 3375445))) (node (node (lf 88521357631641) (lf 7527109337371195686940) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377182341) (lf 1035930176393625658) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071983720075411622) (lf 828750301761896460) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1035911484024225803) (lf 1071975471858434118) (lf 1035911484024225803) (lf 1035911484024225803)))))) (node (node (node (node (node (lf 155653) (lf 810733698323546123) (lf 999917878491463760) (lf 155653)) (node (lf 725166411895472272) (lf 918820090991345692) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8412670172895966150788) (lf 1144016568390123578) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 8191075021639542636556) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 1053944576715079738) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 1116987273641459756) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 8043744303011894837332) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 7453367393773962166294) (lf 8523800679) (lf 8523800679))) (node (node (lf 1728659) (lf 1144034160575987723) (lf 1728659) (lf 1728659)) (node (lf 11216124826914795126800) (lf 918833285130879028) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441649815) (lf 1144039658134306916) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 8191246169420499304480) (lf 3260687) (lf 3260687))) (node (node (lf 119307817394313) (lf 837753101091291160) (lf 119307817394313) (lf 119307817394313)) (node (lf 102816283967642) (lf 9150422830154240180278) (lf 102816283967642) (lf 102816283967642)) (node (lf 9371954918371161194702) (lf 8191102041038283653128) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3539285) (lf 8191210149419573297200) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335431) (lf 94567060602924) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 1026906484464451612) (lf 15235113123) (lf 15235113123)) (node (lf 4765294601) (lf 116555749425216) (lf 4765294601) (lf 4765294601)) (node (lf 131407411962027) (lf 7674638245168773726220) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7526974222789667537028) (lf 126452897726528) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167038635) (lf 8265105209906579554348) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 8412697199984778100822) (lf 16040845519) (lf 16040845519)) (node (lf 9372063017957162926262) (lf 8781397861293667696666) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14295441541) (lf 125351842578443) (lf 14295441541) (lf 14295441541)) (node (lf 12550824083) (lf 7896161325630509187124) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509721) (lf 7010393326728413020168) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244321) (lf 972886382169604132) (lf 3244321) (lf 3244321))) (node (node (lf 120409073901723) (lf 8412670144302153367576) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 9371909859828724056118) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321377) (lf 936849886690279432) (lf 15101321377) (lf 15101321377)) (node (lf 3514795) (lf 936856486981271620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122437) (lf 1053941278180196404) (lf 1122437) (lf 1122437)) (node (lf 15369347237) (lf 810742498443296812) (lf 15369347237) (lf 15369347237)) (node (lf 129206509478091) (lf 1144034160575987776) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994831) (lf 7674755338759085572108) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695879) (lf 1053954470104891403) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 8486529189186280128556) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 9372062999808240975958) (lf 5839167571) (lf 5839167571)) (node (lf 17114718431) (lf 8781587012478017601562) (lf 17114718431) (lf 17114718431))) (node (node (lf 84022336846697872777953286) (lf 128652189499498) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 8412697181293080428596) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 828747002958528520) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 7305766428382346068006) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 9371972893730832941080) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 981886979388473402) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 7453376393276635529224) (lf 15504007331) (lf 15504007331)) (node (lf 3375481) (lf 7305793463174249873470) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 1053942375476805643) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 8264979109117012951084) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 128650377510976) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 972867689532129302) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 117656804786262) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 8264961099116549947444) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 8634112177562782056544) (lf 119311307530437) (lf 119311307530437)) (node (lf 3514795) (lf 882806692772347936) (lf 3514795) (lf 3514795))) (node (node (lf 153933775577110) (lf 774702703086764056) (lf 153933775577110) (lf 153933775577110)) (node (lf 136901614297241) (lf 9371972909123995729972) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364418639) (lf 8191075019440519381000) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195211) (lf 936849888971980842) (lf 3195211) (lf 3195211))) (node (node (lf 12819095703) (lf 7896017197248293535772) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 963872582355566650) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 7674521151578461880332) (lf 6912794663) (lf 6912794663)) (node (lf 702645114081869848) (lf 7674755369545411149892) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 155659) (lf 1035913683047514123) (lf 155659) (lf 155659)) (node (lf 1008894837687255184) (lf 1035913683047809052) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 98531217821735768159698950) (lf 981896874993221696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098341) (lf 828753600296828940) (lf 8121098341) (lf 8121098341))) (node (node (lf 80999653353768227677749252) (lf 1144016568389681163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 8265060173910305767468) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 981901274516242516) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 7674755344256643710998) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1035951068926492768) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 1008905279020466228) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609976533143) (lf 1144040757645934694) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211543) (lf 999917875270238240) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 1035911484024553496) (lf 50031738724379) (lf 50031738724379)) (node (lf 483373) (lf 981884780365217846) (lf 483373) (lf 483373)) (node (lf 9371954918370892693662) (lf 7010528434717234380808) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3359067) (lf 972891880533131312) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 1144008872681259052) (lf 1597579) (lf 1597579)) (node (lf 10773132750418740527108) (lf 1116978477548830748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 663621) (lf 1008923970718318656) (lf 663621) (lf 663621)) (node (lf 130857656139946) (lf 891813890684928012) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 647179) (lf 128652189450304) (lf 647179) (lf 647179)) (node (lf 6862972516324592599178) (lf 8265123224305089069100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192781) (lf 8412724221582542372950) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130745) (lf 7674638252865355120666) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295670941) (lf 1144039658134208523) (lf 14295670941) (lf 14295670941)) (node (lf 12416622771) (lf 8634031088580233429044) (lf 12416622771) (lf 12416622771)) (node (lf 136904298930329) (lf 6124994647185017716744) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227941) (lf 8781415882289246978086) (lf 3227941) (lf 3227941))) (node (node (lf 8043618172539944263818) (lf 963853890657894424) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551866551) (lf 1026920778115612726) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101206689) (lf 7231979435594699227144) (lf 15101206689) (lf 15101206689)) (node (lf 3441003) (lf 909835988728627270) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 1116991671687872523) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 819749694476828716) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416439491) (lf 123152819290176) (lf 120410416439491) (lf 120410416439491)) (node (lf 1144045712696983758) (lf 972891878117212172) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7600842271574581133446) (lf 1117004867103031372) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 1035922479812231212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323)) (node (lf 140204310257855) (lf 828753601639006240) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84023517546408279781031942) (lf 139646433361931) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 9150566944242804670516) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 7453178234893030866952) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424567) (lf 972886382303821862) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 1116976278525575192) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1053944574500143162) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 8781541966586139164680) (lf 1876069) (lf 1876069)) (node (lf 3506553) (lf 8781532989073698357310) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10268778629) (lf 102258876825611) (lf 10268778629) (lf 10268778629)) (node (lf 11879637157) (lf 837764096207568940) (lf 11879637157) (lf 11879637157)) (node (lf 1495237412451287052) (lf 139646433361984) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 972874286601994262) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 1144031961552699403) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 9371765743541136310324) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708356) (lf 1053965465624068192) (lf 118761551708356) (lf 118761551708356)) (node (lf 3211529) (lf 999900283084193824) (lf 3211529) (lf 3211529))) (node (node (lf 10268893321) (lf 8412490000317058220056) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 9371981916323250487348) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195727) (lf 7010501413119470108680) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342667) (lf 8781505956480817807402) (lf 3342667) (lf 3342667))) (node (node (lf 1318945) (lf 810733702350274588) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 8486511182484352008250) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 7010456379322219577356) (lf 127008828350631) (lf 127008828350631)) (node (lf 837753102903230488) (lf 7674755370644922777670) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764098019508268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1144000075715313692) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 1117004865827602496) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 828755799320117260) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 117653516058635) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 9371864818334892130348) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 9371972926716181774420) (lf 14027448519) (lf 14027448519)) (node (lf 16712130775) (lf 1071975468637208598) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295441555) (lf 123152819290123) (lf 14295441555) (lf 14295441555)) (node (lf 12282405043) (lf 98963563216948) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 1144050653250650224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3424537) (lf 7305676355290286866468) (lf 3424537) (lf 3424537))) (node (node (lf 85232590957989897477251082) (lf 1143997876692058136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 532509) (lf 1053942375476887606) (lf 532509) (lf 532509)) (node (lf 193520556818512) (lf 828759097586614280) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490139) (lf 882809992917844030) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 98965375156276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 7527082324569524437036) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 117655261069376) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1071957875780075532) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 136348770959424) (lf 1302673) (lf 1302673)) (node (lf 8633913991695749628042) (lf 9150566939844758159404) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085556881) (lf 1026938370301657174) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438225983) (lf 118759605092378) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087519273106) (lf 126451354222603) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1499191) (lf 8043744285419708792884) (lf 1499191) (lf 1499191)) (node (lf 1117012018962530456) (lf 7231799291609604079624) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3309863) (lf 855785095410728998) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 9371927857734559154200) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833759) (lf 9371981917422762115126) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181475939) (lf 972881982243979272) (lf 7181475939) (lf 7181475939)) (node (lf 3309935) (lf 1071965575314260038) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 100064886784054) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 1053967664244621376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144045712428351662) (lf 7010456384819777716246) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473613) (lf 981902375839809622) (lf 3288473613) (lf 3288473613)) (node (lf 96768634421388) (lf 9371999926323713490988) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430134467) (lf 9150621008329054142554) (lf 14430134467) (lf 14430134467)) (node (lf 2089185) (lf 8191120068630932701216) (lf 2089185) (lf 2089185))) (node (node (lf 118209782210711) (lf 6862891440528599253016) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 8634085131775761973300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410617757850) (lf 6125039683181291503624) (lf 120410617757850) (lf 120410617757850)) (node (lf 3350935) (lf 972891879862042662) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 774704902110019612) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 918836586081779770) (lf 14161584323) (lf 14161584323)) (node (lf 15369781444) (lf 8191291192222633558024) (lf 15369781444) (lf 15369781444)) (node (lf 3416479) (lf 972891881472655422) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 963872584167505978) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 954857684640202796) (lf 11879637129) (lf 11879637129)) (node (lf 114912724033677) (lf 9150548943038434689100) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 936849887629803542) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 1026940571136852058) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 8043618184630142189620) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672278) (lf 8634112179761805312100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178765) (lf 972881983854592032) (lf 3178765) (lf 3178765))) (node (node (lf 119307280507017) (lf 8412526029114077249560) (lf 119307280507017) (lf 119307280507017)) (node (lf 32439015923739) (lf 1116991671688364084) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025162911) (lf 6272640657369000624136) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457357) (lf 8781587021274110623786) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293657) (lf 819740898383806492) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377247941) (lf 1026922977138868282) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 7674539165976971395084) (lf 135805189808295) (lf 135805189808295)) (node (lf 1026904286984699928) (lf 8191291226307494019142) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 1335429) (lf 981879286095626284) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 8486511165991677591580) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575865442438) (lf 1008922871206674496) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1630363545429098538) (lf 972870987395973132) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112710479093893) (lf 119856096297024) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082665643) (lf 8634031084182186917932) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 9150639019429028773972) (lf 14966972619) (lf 14966972619)) (node (lf 17114783927) (lf 972865490777276442) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537345157) (lf 1144037459983581280) (lf 10537345157) (lf 10537345157)) (node (lf 12550856883) (lf 8265060178308352278580) (lf 12550856883) (lf 12550856883)) (node (lf 123709622509781) (lf 6124949611188743929864) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244315) (lf 936849888569327652) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 8412634115505134338072) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 855785093397463048) (lf 15101321433) (lf 15101321433)) (node (lf 3375457) (lf 999903583229689918) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 981883684142137396) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 8264952087519248678956) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 1026940568519524416) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 972885281047347212) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433739) (lf 1008918473160097803) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 8634085127377715462188) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322190992) (lf 9371981935014948159574) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884026638398) (lf 7674728324857902694426) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1237015) (lf 1144040758250029158) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 8634040095779488186420) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 5903651732698609958920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 936849888703545382) (lf 3178801) (lf 3178801))) (node (node (lf 10805813389) (lf 1008889886931681304) (lf 10805813389) (lf 10805813389)) (node (lf 1144019321196232862) (lf 9372062982216054931510) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15369789635) (lf 7453367386077380771848) (lf 15369789635) (lf 15369789635)) (node (lf 3359091) (lf 1071971072872398928) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 1008906381149601846) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 9371765739143089799212) (lf 12282290339) (lf 12282290339)) (node (lf 8634058124478159274122) (lf 1053968763756265536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856716849) (lf 828750302432985110) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 1026938372113596502) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 6863008549512073887796) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 9372063002007264231514) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293443) (lf 972874287273082912) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551489900678) (lf 8633778871607937433624) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 8486529193584326639668) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701915) (lf 7305631303900850290696) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227975) (lf 828759099868315690) (lf 3227975) (lf 3227975))) (node (node (lf 14966595743) (lf 774704905331245084) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 9150539925943575281722) (lf 15235342531) (lf 15235342531)) (node (lf 15369535652) (lf 5903633720499123699724) (lf 15369535652) (lf 15369535652)) (node (lf 3441023) (lf 1071975471321563198) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1155211) (lf 1026922978950807610) (lf 1155211) (lf 1155211)) (node (lf 12416491657) (lf 1026915279751872556) (lf 12416491657) (lf 12416491657)) (node (lf 112713499443340) (lf 9150611993433217990732) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523817079) (lf 7674701301061115166742) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 1053962168901124186) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 8633913994989921583156) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881991) (lf 1053967664647323748) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293453) (lf 972885282389524512) (lf 3293453) (lf 3293453))) (node (node (lf 14563942553) (lf 819738699360550936) (lf 14563942553) (lf 14563942553)) (node (lf 102816351084699) (lf 7896044233139708969014) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612367) (lf 7231871349203642138632) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391829) (lf 118759605272624) (lf 3391829) (lf 3391829))) (node (node (lf 123705863954589) (lf 7896044218846057807900) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026937276964839618) (lf 9150620990736868098106) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108012517094375590) (lf 7010483400919983849484) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 83571944325144) (lf 8781650087062056714310) (lf 83571944325144) (lf 83571944325144)))))) (node (node (node (node (node (lf 286725) (lf 837755301926486044) (lf 1071975472529522768) (lf 286725)) (node (lf 1008894837821505688) (lf 963856087936139292) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1026937276964839556) (lf 9372062984415078187066) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8121098343) (lf 828752500785184780) (lf 8121098343) (lf 8121098343))) (node (node (lf 24740957921293) (lf 102262098051083) (lf 24740957921293) (lf 24740957921293)) (node (lf 101166211170440) (lf 1144008871808335916) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302214727) (lf 8634040113371674230868) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 7674728322658879438870) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 1144034161448697946) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 954862082686713908) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804250415255) (lf 9372063007504822370404) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 972891879459389472) (lf 3293455) (lf 3293455))) (node (node (lf 119309428072601) (lf 9150422813661565763608) (lf 119309428072601) (lf 119309428072601)) (node (lf 855786745484361882) (lf 918834384642506806) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8265145767599913156766) (lf 8781397851398063046664) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359063) (lf 972885283463266352) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 94567329038380) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 9150611967044938924060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 663623) (lf 1117009263874179136) (lf 663623) (lf 663623)) (node (lf 131407411765419) (lf 972874285930905612) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046280383705464964) (lf 126450682822667) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816082649251) (lf 8412679162496524402732) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 8486484176279750525014) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 828755800259641370) (lf 2039929) (lf 2039929))) (node (node (lf 14295670937) (lf 125353654616164) (lf 14295670937) (lf 14295670937)) (node (lf 6863008549520194945170) (lf 8043735278220454035508) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136903762043033) (lf 7453115184498247565320) (lf 136903762043033) (lf 136903762043033)) (node (lf 3277089) (lf 8191246171619522560036) (lf 3277089) (lf 3277089))) (node (node (lf 120409073868947) (lf 9150539907251877609496) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 8486511180285328752694) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101272273) (lf 118759604944904) (lf 15101272273) (lf 15101272273)) (node (lf 3506533) (lf 118760410644548) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074084997) (lf 98965107114036) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 9150395803058917769260) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 1026943867054456896) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994799) (lf 972888579582279692) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433759) (lf 112159246647372) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 1026915280557473836) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 8412724223781565628506) (lf 6107603027) (lf 6107603027)) (node (lf 17114718399) (lf 828752502127362080) (lf 17114718399) (lf 17114718399))) (node (node (lf 84023517438318590189256710) (lf 1117021359777448042) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 8486484157588052852788) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 7010456377123196321800) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506485) (lf 8781505954281794551846) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 1035911484695953432) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 1008908577555349562) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442819) (lf 7674737322161552801800) (lf 15772442819) (lf 15772442819)) (node (lf 3408249) (lf 7674728344649111994430) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 100063074762763) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 8412553061706957799468) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 1117021358502264896) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 828753600967917590) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 117655261069323) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 8486322028001467220020) (lf 7449468967) (lf 7449468967)) (node (lf 14564368595) (lf 1035951067114553440) (lf 14564368595) (lf 14564368595)) (node (lf 3547567) (lf 891813892027105312) (lf 3547567) (lf 3547567))) (node (node (lf 1261025489527685128) (lf 7527046284777389129752) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416622745) (lf 8634112153373526245428) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 6272631650169745866760) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244363) (lf 118759605223466) (lf 3244363) (lf 3244363))) (node (node (lf 14966579351) (lf 8412526031313100505116) (lf 14966579351) (lf 14966579351)) (node (lf 5704884293) (lf 9150548933142830039098) (lf 5704884293) (lf 5704884293)) (node (lf 61029808136231) (lf 972859992279531532) (lf 61029808136231) (lf 61029808136231)) (node (lf 810731504870522904) (lf 972888583340376132) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 548875) (lf 85770967580700) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 1053928081825726492) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 1008918473160097856) (lf 118211393151171) (lf 118211393151171)) (node (lf 925797) (lf 7305658327697637818380) (lf 925797) (lf 925797))) (node (node (lf 81000833945388945089052676) (lf 1144016569262653498) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 8412634126500250615852) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 8486529211176512684116) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 972891878788300822) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1053965465221333003) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1026919677798383668) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 9372063008604333998182) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227927) (lf 828753601907441700) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 1053925882802470936) (lf 50031738740763) (lf 50031738740763)) (node (lf 483357) (lf 1008906378532094006) (lf 483357) (lf 483357)) (node (lf 9371950412022486253726) (lf 7305676339897124077576) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3391835) (lf 8191291214212866113584) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 837768490630152203) (lf 1335443) (lf 1335443)) (node (lf 10773348927599370608674) (lf 6715425585324827770924) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5436383241) (lf 1026938369496236096) (lf 5436383241) (lf 5436383241)) (node (lf 130857655943338) (lf 909828289194442764) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81605370723245044590002182) (lf 7516717067) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 8412697176895033917484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7584096337) (lf 8486511197877514797142) (lf 7584096337) (lf 7584096337)) (node (lf 16711884985) (lf 855785094605422618) (lf 16711884985) (lf 16711884985))) (node (node (lf 14295670917) (lf 1144039659006836836) (lf 14295670917) (lf 14295670917)) (node (lf 12148170917) (lf 954862084565925940) (lf 12148170917) (lf 12148170917)) (node (lf 1117015867454570708) (lf 6272568599774962565128) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211559) (lf 828759099599880230) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 9371909843336049639448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200551866543) (lf 9150611981338590085174) (lf 140200551866543) (lf 140200551866543)) (node (lf 1013431976446263456) (lf 7305766411889671651336) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457387) (lf 936857586492899398) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 1116991672963498036) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 7527091331768779194412) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509461699) (lf 1117015860944044096) (lf 129206509461699) (lf 129206509461699)) (node (lf 1144045712696983726) (lf 8191291194421656813580) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1187857) (lf 1144026463994478603) (lf 1187857) (lf 1187857)) (node (lf 96768634470564) (lf 9150620983040286703660) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916739) (lf 1026940569324912730) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 7010510433512864399392) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 100615582834835) (lf 139647305891952) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 9371927873127721943092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244874) (lf 7674539163777948139528) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522871) (lf 8191246172719034187814) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 1143997876692451352) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 102262098100282) (lf 5033746499) (lf 5033746499)) (node (lf 6778560549) (lf 7674755336560062316552) (lf 6778560549) (lf 6778560549)) (node (lf 3539321) (lf 7674737351848366751806) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10268844169) (lf 102263910039610) (lf 10268844169) (lf 10268844169)) (node (lf 12416508069) (lf 9150422824656682041388) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082885) (lf 1144050653250650176) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 855785094336987158) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 1144031962425442390) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 837768491032854580) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 1117015860944175200) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 1071957877122252832) (lf 3227913) (lf 3227913))) (node (node (lf 12416393367) (lf 774702706307989528) (lf 12416393367) (lf 12416393367)) (node (lf 1116994424628740248) (lf 1053941276368257076) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123710025195679) (lf 7305649318299359805448) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375437) (lf 7453376411968333201450) (lf 3375437) (lf 3375437))) (node (node (lf 35736342732825) (lf 9150395794262824747036) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289283) (lf 9150593969139103825978) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 7231817308207136849932) (lf 135805726941383) (lf 135805726941383)) (node (lf 83571943931928) (lf 8191264204709729747014) (lf 83571943931928) (lf 83571943931928))))) (node (node (node (node (lf 1106053) (lf 94567060209708) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 954848890426392604) (lf 11476967587) (lf 11476967587)) (node (lf 963883583311200390) (lf 1144026463994478656) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076801099) (lf 7010528436916257636364) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112710479126669) (lf 117657073008704) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884478223274941366282) (lf 8043735273822407524396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1035944470044786772) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 6272613645666841002010) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147990675) (lf 123154631360608) (lf 12147990675) (lf 12147990675)) (node (lf 12550840499) (lf 1116991671687970868) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 5534653800828964536328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490073) (lf 972870989006585892) (lf 3490073) (lf 3490073))) (node (node (lf 85232590957989897410068490) (lf 7822338305145354944536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434221) (lf 100063074844726) (lf 434221) (lf 434221)) (node (lf 193520556818464) (lf 7010555456314998652936) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211615) (lf 891817192172601406) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1089541) (lf 918833289358835764) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 7822230229749414133804) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 1117010363385823296) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 7453340366678639755276) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 139646432968715) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 9371927868729675431980) (lf 1417261) (lf 1417261)) (node (lf 123159329751244) (lf 9150611998930776129622) (lf 123159329751244) (lf 123159329751244)) (node (lf 1720444884563640414) (lf 999900282681540634) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954862087250788484) (lf 126453166243942) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 34638307581975) (lf 8265105214304626065460) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570648) (lf 7453160220494521352200) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3162411) (lf 882806693175001126) (lf 3162411) (lf 3162411))) (node (node (lf 10805813403) (lf 8412724187497681911832) (lf 10805813403) (lf 10805813403)) (node (lf 860289795624386718) (lf 9371999931821271629878) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181492323) (lf 8191210127429340741640) (lf 7181492323) (lf 7181492323)) (node (lf 3375473) (lf 936859785516154954) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 918834384642424843) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 8412535047308448284716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634004080183119200394) (lf 125351842578496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372022478413690945710) (lf 8191048005539336503318) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5435957261) (lf 1008923973335646294) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 1116987273641852972) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 9371981937213971415130) (lf 14430134419) (lf 14430134419)) (node (lf 2040033) (lf 828759099197227040) (lf 2040033) (lf 2040033))) (node (node (lf 6715326495144419672198) (lf 702645109048705048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 1008905280094470196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999919527894007962) (lf 828750301493461000) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522881) (lf 8781587019075087368230) (lf 3522881) (lf 3522881))) (node (node (lf 10805829787) (lf 7527046286976412385308) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 9150503897146556252218) (lf 15235326147) (lf 15235326147)) (node (lf 15369781412) (lf 999917873659625480) (lf 15369781412) (lf 15369781412)) (node (lf 3359103) (lf 8191291221909447508030) (lf 3359103) (lf 3359103)))) (node (node (node (lf 221195) (lf 981886979388424203) (lf 221195) (lf 221195)) (node (lf 12416508041) (lf 963864884029161516) (lf 12416508041) (lf 12416508041)) (node (lf 114362968260804) (lf 9150566957436944203852) (lf 114362968260804) (lf 114362968260804)) (node (lf 1728691) (lf 118759605059606) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1035947767908483083) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 8264979113515059462196) (lf 16040452267) (lf 16040452267)) (node (lf 122610110882003) (lf 1035953266137808996) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195149) (lf 8781505950983259668512) (lf 3195149) (lf 3195149))) (node (node (lf 119309428007063) (lf 8486313005409049673752) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015911276715) (lf 1144013269855240244) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099727) (lf 6494001586253917896712) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490125) (lf 855785096081817648) (lf 3490125) (lf 3490125))) (node (node (lf 87045020344130017658339344) (lf 9371765730346996776988) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 9150611983537613340730) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846534) (lf 8191048000041778364428) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1026904287253135384) (lf 8781587036667273412678) (lf 1026904287253135384) (lf 1026904287253135384))))) (node (node (node (node (lf 1597573) (lf 1008900883859898412) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 8634085118581622439964) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1026937269984591936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545428901930) (lf 828759097855049740) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552835717) (lf 123151745286155) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361732267) (lf 954857686519414828) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 1117009263874408532) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 828752501724708890) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147990681) (lf 1035953265466703883) (lf 12147990681) (lf 12147990681)) (node (lf 12282388643) (lf 918833287546896436) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 6272523563778688778248) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 118759605174308) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 918817894384107544) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 8486457137089800208438) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179297) (lf 882806691161735176) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408225) (lf 1071961177267748926) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 1008905281637974068) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 8412526040109193527340) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385788735498) (lf 1035947767908483136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332299202606) (lf 7453376395475658784780) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695883) (lf 1026932874555457612) (lf 1695883) (lf 1695883)) (node (lf 3020251149) (lf 1008900882047959084) (lf 3020251149) (lf 3020251149)) (node (lf 123159329751184) (lf 1053959968065929302) (lf 123159329751184) (lf 123159329751184)) (node (lf 17114783983) (lf 8781541976481743814682) (lf 17114783983) (lf 17114783983))) (node (node (lf 30238247673875) (lf 1144040757645852683) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957927) (lf 963869283820683316) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 6125012661583527231496) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 118759605190694) (lf 3211569) (lf 3211569))) (node (node (lf 87971467575436) (lf 9371954879332323426328) (lf 87971467575436) (lf 87971467575436)) (node (lf 1144019320927797406) (lf 918836583665762362) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603)) (node (lf 3424627) (lf 122060287705182) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122439) (lf 1008906378532012043) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 837764092986343468) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 126451354222656) (lf 1679437) (lf 1679437)) (node (lf 7583965233) (lf 7674566193072293806102) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288604689) (lf 1035945571099918422) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 819754092523339828) (lf 3154468903) (lf 3154468903)) (node (lf 186922681647172) (lf 1026943867859796064) (lf 186922681647172) (lf 186922681647172)) (node (lf 3318163) (lf 8191147090228696973344) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551422750854) (lf 702645112269930520) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136901614297269) (lf 8634103146174271488052) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701911) (lf 7453205256490795139080) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260743) (lf 7010555475006696325162) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 9150359765465805717532) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 9371900854828492554298) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 828744804203675660) (lf 1892455) (lf 1892455)) (node (lf 3473791) (lf 7674737355146901635140) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1269899) (lf 1035930175722176523) (lf 1269899) (lf 1269899)) (node (lf 12416589961) (lf 1035922479140831276) (lf 12416589961) (lf 12416589961)) (node (lf 114362968211596) (lf 1035940071998275660) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121147495) (lf 972881983183503382) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237139) (lf 119854284357643) (lf 1237139) (lf 1237139)) (node (lf 1450033) (lf 837768494254080052) (lf 1450033) (lf 1450033)) (node (lf 135804653084887) (lf 9150639028225121796196) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162383) (lf 7453376406470775062560) (lf 3162383) (lf 3162383))) (node (node (lf 12416393353) (lf 8412535036313332006936) (lf 12416393353) (lf 12416393353)) (node (lf 104466155454634) (lf 8264979114614571089974) (lf 104466155454634) (lf 104466155454634)) (node (lf 140202699612319) (lf 7453232278088559411208) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424597) (lf 999900284157935664) (lf 3424597) (lf 3424597))) (node (node (lf 88521223381137) (lf 837755300114546716) (lf 88521223381137) (lf 88521223381137)) (node (lf 954875284410613892) (lf 9371981919621785370682) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365720617126) (lf 7305631306099873546252) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1116976279532273688) (lf 972891882277961802) (lf 1116976279532273688) (lf 1116976279532273688)))))) (node (node (node (node (node (lf 548869) (lf 85766202163211) (lf 548869) (lf 548869)) (node (lf 1008894837821505680) (lf 1008892084880932892) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 954875276826345536) (lf 1630279) (lf 1630279)) (node (lf 925799) (lf 7010501415318493364236) (lf 925799) (lf 925799))) (node (node (lf 42333143965709) (lf 102263910432826) (lf 42333143965709) (lf 42333143965709)) (node (lf 101166882275464) (lf 7822338316140471222316) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989323) (lf 963886876006727764) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 972886381230080022) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1026943869671735392) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 963869282075672628) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 9150639029324633423974) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326223) (lf 8191291205416773091360) (lf 3326223) (lf 3326223))) (node (node (lf 7969822190145161576584) (lf 9371783742546483036184) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 532539) (lf 954863182198341686) (lf 532539) (lf 532539)) (node (lf 9371954918371161194654) (lf 6494019600652427411464) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3424599) (lf 972886382974910512) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204363) (lf 1116987274648551468) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 9150620974244193681436) (lf 1351717) (lf 1351717)) (node (lf 5436399625) (lf 1144030862041055296) (lf 5436399625) (lf 5436399625)) (node (lf 129207851638955) (lf 855785093665898508) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7527046286980775231620) (lf 126453166161984) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167055019) (lf 9150548925446248644652) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510223437) (lf 981902374027870294) (lf 6510223437) (lf 6510223437)) (node (lf 25233924214) (lf 7674611231267590848538) (lf 25233924214) (lf 25233924214))) (node (node (lf 12147990661) (lf 1117018060974129252) (lf 12147990661) (lf 12147990661)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 972854494452875272) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178789) (lf 828755801064947750) (lf 3178789) (lf 3178789))) (node (node (lf 6862900449933387776138) (lf 8043744270026546003992) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309487) (lf 9371954895824997842998) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709622460577) (lf 999900281473581064) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359083) (lf 999906881764573252) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 98965375549492) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 9371756731943835041836) (lf 15369412773) (lf 15369412773)) (node (lf 129206375243971) (lf 1035951066443415616) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485263) (lf 8191264172823892541452) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695903) (lf 112157702848523) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 9150611975841031946284) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 8486511200076538052698) (lf 6107619411) (lf 6107619411)) (node (lf 17114587327) (lf 7010501426313609642016) (lf 17114587327) (lf 17114587327))) (node (node (lf 84023517546404981246148614) (lf 1144042957541720170) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841239) (lf 8634058110177997701172) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 7231817306008113594376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522869) (lf 7453376409769309945894) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 9150620972045170425880) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1026922976333267002) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 972886380290555912) (lf 15772442787) (lf 15772442787)) (node (lf 3424633) (lf 972885284402790462) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9739988966106397196292) (lf 1116992772475125814) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 8486340038001930223660) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495239061920104516) (lf 1144042956669141056) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 679987) (lf 828755799991205910) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 1117010364392734806) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 8633895980591412068404) (lf 7449600047) (lf 7449600047)) (node (lf 14295916741) (lf 9150621011627589025888) (lf 14295916741) (lf 14295916741)) (node (lf 3383707) (lf 936849888300892192) (lf 3383707) (lf 3383707))) (node (node (lf 153933775577096) (lf 7822194189957278826520) (lf 153933775577096) (lf 153933775577096)) (node (lf 16711622837) (lf 1035926877858742324) (lf 16711622837) (lf 16711622837)) (node (lf 105785658223678075989245982) (lf 6493992579054663139336) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260747) (lf 1071957877793341482) (lf 3260747) (lf 3260747))) (node (node (lf 14966841503) (lf 8486313007608072929308) (lf 14966841503) (lf 14966841503)) (node (lf 6778626117) (lf 9371909862027747311674) (lf 6778626117) (lf 6778626117)) (node (lf 131407143526599) (lf 6272586616372495335436) (lf 131407143526599) (lf 131407143526599)) (node (lf 819738704125280280) (lf 972891881875308612) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 286739) (lf 1116978478823964700) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 85769423683612) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 1053954470104891456) (lf 127007486173379) (lf 127007486173379)) (node (lf 991333) (lf 7453232280287582666764) (lf 991333) (lf 991333))) (node (node (lf 81000834017446539126980612) (lf 112155286831115) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 918828889500385324) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 1026937270790029396) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 8191291199919214952470) (lf 17114800375) (lf 17114800375))) (node (node (lf 10537345171) (lf 1053965467436007520) (lf 10537345171) (lf 10537345171)) (node (lf 3691421747) (lf 1035926877187342388) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 1117021358502314090) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277079) (lf 828755800930730020) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 83570400428056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532533) (lf 1026920777310011446) (lf 532533) (lf 532533)) (node (lf 1843297) (lf 7453250292487068925960) (lf 1843297) (lf 1843297)) (node (lf 3440987) (lf 1071975470382039088) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 837768496066019380) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 6862999537914772619308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565257) (lf 1035945568885194816) (lf 565257) (lf 565257)) (node (lf 129207784521898) (lf 936849886958714892) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187979) (lf 9329049664) (lf 1187979) (lf 1187979)) (node (lf 8633913991695816810634) (lf 8486484153190006341676) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 101553901350691461298487312) (lf 1008923971792142422) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905708208312) (lf 891813891624452122) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 810733705035399300) (lf 1053968763756265483) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416622757) (lf 9150539922645040398388) (lf 12416622757) (lf 12416622757)) (node (lf 1008925627905638552) (lf 828744803935240200) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227943) (lf 7305703377987562766374) (lf 3227943) (lf 3227943))) (node (node (lf 8043618172539877081226) (lf 8265123213309972791320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866527) (lf 9371972910223507357750) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 7453340364479616499720) (lf 1859683) (lf 1859683)) (node (lf 3506539) (lf 118760544862278) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1351813) (lf 1144013269854748683) (lf 1351813) (lf 1351813)) (node (lf 125906229436549) (lf 7822239236948668891180) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314800843) (lf 1144037459110920256) (lf 129207314800843) (lf 129207314800843)) (node (lf 1076488969238724782) (lf 8781650055176219508748) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 1035944469373550603) (lf 1140957193) (lf 1140957193)) (node (lf 96768634470540) (lf 1053936878321745964) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 9150612001129799385178) (lf 14295916691) (lf 14295916691)) (node (lf 1148553160883421374) (lf 972868789714862112) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 118209782161559) (lf 1144050654123114616) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 8412724202890844700724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244826) (lf 972862191034384392) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211583) (lf 8781541983078813581350) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 6641602571436743295004) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 1116994970222854202) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 8191264170624869285896) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3187075) (lf 972886383914434622) (lf 3187075) (lf 3187075)))) (node (node (node (lf 684626317392527492) (lf 918836583665713163) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11208532105) (lf 9371783753541599313964) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082829) (lf 954875278705459276) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 882806692101259286) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 1008926169741606923) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 7822257255745224917044) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 1144037459111051360) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 7305766425083811184672) (lf 3260681) (lf 3260681))) (node (node (lf 14563877015) (lf 9371720692151699734552) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 9150639001836842729524) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 7453223270889304653832) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391821) (lf 7674737340853250474026) (lf 3391821) (lf 3391821))) (node (node (lf 53328528777241) (lf 9371756723147742019612) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 9371954898024021098554) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 7305604284502109274124) (lf 135805726941351) (lf 135805726941351)) (node (lf 963853892201398296) (lf 8781560015069509140550) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 1138821) (lf 94562295316491) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 9150539909450900865052) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 963886874261880896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 7305676342096147333132) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 119855827861568) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267570048622602) (lf 8265096202707324796972) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 9150621005030519259220) (lf 16040730831) (lf 16040730831)) (node (lf 17114783975) (lf 828750302701420570) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295474323) (lf 1117015861950873696) (lf 14295474323) (lf 14295474323)) (node (lf 12148170915) (lf 1144013269854847028) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 5682227753418909384712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522841) (lf 7010555471708161441828) (lf 3522841) (lf 3522841))) (node (node (lf 102815008792731) (lf 7896125281440327368728) (lf 102815008792731) (lf 102815008792731)) (node (lf 434205) (lf 1116992771199598646) (lf 434205) (lf 434205)) (node (lf 193520556703776) (lf 7453277314084833198088) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277151) (lf 936853188446388286) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 954862086109429812) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 7896017206044386557996) (lf 15369281699) (lf 15369281699)) (node (lf 99739700883462732043010058) (lf 1144031961552699456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 8781505939988143390732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695889) (lf 139647305891904) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 8412724198492798189612) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 9371972927815693402198) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563640382) (lf 7674701303260138422298) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954862087519223940) (lf 1117019159478976523) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11437512784544503578662) (lf 8412679166894570913844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554264) (lf 972859992011096072) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195179) (lf 891813892429758502) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397517) (lf 8486511163792654336024) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019321196298414) (lf 1116992771199991862) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15504023779) (lf 8781505937789120135176) (lf 15504023779) (lf 15504023779)) (node (lf 3408241) (lf 118761215950928) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 954863185621057590) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 8633895976193365557292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478226456714) (lf 1117018059967332416) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584211025) (lf 6272613643467817746454) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214731785) (lf 1008923970718318603) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 1144008871808729132) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1117012562409291866) (lf 14698569923) (lf 14698569923)) (node (lf 17047683296) (lf 7305703374689027883040) (lf 17047683296) (lf 17047683296))) (node (node (lf 7895918115861830975622) (lf 8412417942723020161048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 9150593965840568942644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7010483398720960593928) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 999917875672891430) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 8412490002516081475612) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 8486457139288823463994) (lf 13624729795) (lf 13624729795)) (node (lf 125909249589412) (lf 8781650052977196253192) (lf 125909249589412) (lf 125909249589412)) (node (lf 3383707) (lf 8781587032269226901566) (lf 3383707) (lf 3383707)))) (node (node (node (lf 352267) (lf 981886982677020730) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 981879282807078956) (lf 12416589989) (lf 12416589989)) (node (lf 936861435992506508) (lf 9150593979034708475980) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135255098540210) (lf 999900282413105174) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7674638256168252833928) (lf 1035947770391609434) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 8412553066105004310580) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748167) (lf 9150621013826612281444) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244301) (lf 7305793446681575456800) (lf 3244301) (lf 3244301))) (node (node (lf 10805780617) (lf 810731503327019032) (lf 10805780617) (lf 10805780617)) (node (lf 105015911276699) (lf 837769590544482358) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612375) (lf 828753600028393480) (lf 140202699612375) (lf 140202699612375)) (node (lf 3342673) (lf 891813893100847152) (lf 3342673) (lf 3342673))) (node (node (lf 87046200935750735069642768) (lf 837755296893321244) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311429) (lf 9371972912422530613306) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 8781343810401557757964) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1035911486239457304) (lf 999917877820375110) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1138823) (lf 1035922479140667403) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 1008892085954936860) (lf 15235080355) (lf 15235080355)) (node (lf 5436399685) (lf 1035944469373550656) (lf 5436399685) (lf 5436399685)) (node (lf 1630361895557480490) (lf 7010555458514021908492) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552966797) (lf 123154631229504) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 9150539918246993887276) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 1144030862041284692) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 828753601236353050) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474329) (lf 1035953267949748324) (lf 14295474329) (lf 14295474329)) (node (lf 12282388627) (lf 9150503893848021368884) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764505) (lf 6493884492663606050824) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293467) (lf 7674701308757696561188) (lf 3293467) (lf 3293467))) (node (node (lf 120409073885339) (lf 9150503878454858579992) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 954863184077553718) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321425) (lf 891813890416492552) (lf 15101321425) (lf 15101321425)) (node (lf 3440993) (lf 891820490707484740) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 1008905281906409524) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 8486313016404165951532) (lf 12148121765) (lf 12148121765)) (node (lf 113813212455107) (lf 119854284357696) (lf 113813212455107) (lf 113813212455107)) (node (lf 110621361574202983892762670) (lf 972886380558991372) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302663) (lf 1035940071326973963) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 9150593961442522431532) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329734800) (lf 1117010363386036310) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114783967) (lf 7674755346455666966554) (lf 17114783967) (lf 17114783967))) (node (node (lf 30238650343447) (lf 1144040758518464614) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 9371909858729212428340) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275482) (lf 6272586614173472079880) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 1026904285441196056) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 954865381221597242) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772475619) (lf 972885280778911752) (lf 15772475619) (lf 15772475619)) (node (lf 3506547) (lf 130856380727406) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 1035927978913873974) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 7527109346167288709164) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921925) (lf 1117019159478976576) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792661942320) (lf 972865490508840982) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 1035945568885194763) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 7822239241346715402292) (lf 4228243499) (lf 4228243499)) (node (lf 22817710162) (lf 9150612004428334268512) (lf 22817710162) (lf 22817710162)) (node (lf 3350935) (lf 8781442900588476366880) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 9371648634557661675544) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 1026919678603984948) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938767) (lf 7674566185375712411656) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293511) (lf 7305703380186586021930) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 6862999529118679597084) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 8043744288718243676218) (lf 15235375299) (lf 15235375299)) (node (lf 7449927751) (lf 7231799293808627335180) (lf 7449927751) (lf 7449927751)) (node (lf 3506559) (lf 972886384317087812) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1400971) (lf 1035930178205564986) (lf 1400971) (lf 1400971)) (node (lf 828759099600830600) (lf 1053936877918748716) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695823) (lf 1117004865827897420) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 8191210135125922136086) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269907) (lf 119856096477274) (lf 1269907) (lf 1269907)) (node (lf 62126769446957) (lf 9150422829054728552500) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881943) (lf 9371999957110039068772) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 7674737335355692335136) (lf 3211535) (lf 3211535))) (node (node (lf 14563877001) (lf 9371765728147973521432) (lf 14563877001) (lf 14563877001)) (node (lf 104466155454618) (lf 8412553067204515938358) (lf 104466155454618) (lf 104466155454618)) (node (lf 140202699579599) (lf 7674593206973476683784) (lf 140202699579599) (lf 140202699579599)) (node (lf 3473749) (lf 1071957878195994672) (lf 3473749) (lf 3473749))) (node (node (lf 123705863938201) (lf 9150422815860589019164) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026932878448541828) (lf 9150639005135377612858) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 7453205258689818394636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1116976279800709144) (lf 8191291228506517274698) (lf 1116976279800709144) (lf 1116976279800709144)))))))
set_option maxRecDepth 524288 in
private def p29977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf63e786fc8eaf1f3c3b047558eae1d523a3c7570e8d1c5e3ab87168f431e8c3d047938f461e4a3c4c7a30f111e063d187808eeb1e8c3ba47ad8f721eb23b9c7b90ee51ec63eb87ba8f4f1f5c3d347998f321eca3cbc7b10f2d1c963d887248e531f4439446698f7e19a23ddc7bb0cd107d606b805503e942e607d8057217141be03f906ea0e301fc83850438b3a410a831c04f20c54096031902488a7020422940a780f6029a052c07b0149407e030901e88ab020422a445981021162134c06104d10ace03f82b2855701fc15542ad80fe0ab2157c07f055d0ac603f82b0882f018c20b415580be05520adc05f02b5057602f815c814701ec05140a180f602820acc05f02b1055e02f8156a02b01f480a41a980fa06a20d3c07d034d06b603e81ac8833018c20c441b80c6106a20ac0630829413e1eb904ea207011c0c1500b80c2402a0fac1f500cd44062e28032a16305a40eb909d80be42c23a8c04100ba42722afc5610abe1d441d2441d80c6107287fc0f309791dae2c4858b0ea713442a947338ea61daa36dc07301a60afc01e808a8027004c36d8732a1fb01f40f090f0a1f700bc00c8400a1f303fc0195029808e40a287bcbcd18d60e8c5ca50f5871627da037c05d00dd1c0e02e90f4815b1c0c05650f58a4601ba879c0f50926032a878c0f521df125406549f193e20e844fb50ed8b3a1452875c7190eb143a63ac87638fa21d8a873c07f05d2032a22bc08108ad42ee05690bb028942fe07390be88b7020422d50bf80c20bac06550b3866a1bc2857c037011d1c1e38380aca14f01540b081448dfb1bf40564257a14e095a3a8c75101591cfe02a90ae8ddb1bb439f50af8072019a851c59111ad1c4602a90a28de3015437887990e6609540078005215d1bc602a86f10e2242fa3a8c7030f621d4236cc013015a42cc36c47398f321ce2872c0c90979438e02f81e509fe055a870c215059d1bfe37f80aca16b0dc405690b5031d07d639181f4a1bf1bb437b429386e20a4a86ec4c70ab214fa86dc2ed07751dde03b82928df71ce43cc86fa8dbf1b7c3bb46db8f321b6a86cc4c50fa9435e3ec878d8fa61e323e3c7c90f8d1c1638280aca1ab1e243d187de8ef71f4c3bd50d38d0a157435c50d1892e032a867c4a30b11431e07190c6a14302cc05c90a08687017c0f1834302a91cd63e787348e5f1f0439747238e461bb63e086ec97f32fe41c48b66a19b03cc2d38208a1970f4423e46f58fa21bd2852d0a506051cde3e887368423016410850c9838206cc056808d0dfa1f3c37950c780f6010405050c58c6e2b2a36fc0ad0dbe1c1a380c70101591d6e3e0875aa1871ccc3cc875e8423084412b50c1879a13bc20550598086416285fc0670006050a39ec6f50fa21cf285ec0810922032a386c7c10e1942ee38687c10e011c263e78708a147019c05690a30dd11c763d8871ca17307240a150b785ee0d4a38cc7d10e3142d638c90b38fa21bfa0d5c07d035542c607e8154a15f050c03390ad8e121f3c374504d8102413236ec6dd0e6542ae8308518a1531f643d4c7d30f51429e39980ad0dba1c120d7c07d020a06ba852c0ad0e76428e3e786fca1430124050509f816602d41df509d81c601ba84dc07d035d0ee62898515093e161a1dbc3b9018a0eda3a6c0c707751b96372874ca133087410f8676a12f12b42c947d589be1b8e3c086a70dc61f2a373c6e70fa942560a78352a127025423e50918cf61ae23a1c7d30e851b9e37387c30d4d423e344840909e142360f383bb211703242c54a6594f60e1c53250898cf61a9a843d051006542163be84dea1071a1c35c47498fae1d22840c5930ef61f4c3ce507f8c7210247fa47bd8f7a19a23bec7c90ef91c5637187148f171de43a5c7d70f151b86370874b067141f6278907b8ef21e163eb8784a0f30dfc1c08321055941de33b9075805a00bc2e450738d1a0504279507185e60aaa837c2f1055941b61f98474897f1f543eb87b4896b12d405b84bea0d7130c26e5069803200bc1fe4f859c760afc7c25067842e08541c1506586fe0e0c03f821505e60ab2821c49f2085418e1968101025d40de1eb9036a08713ec8215061810212641eb845aa0bf03f40974f059e021094782505d9ba210946e3505b80c6105c34e8414a0b30174075817700dd415e3ae870f8f621c3a82ac3150661414e05e80c30065414610b82190ced144634e851100c6126420b504f80c6126420a504d8936116a825c68f0d26160a824c4a30195411e08184daa08b19ac3388512a087076c2c250418d221aba0c1c0eb00ba060c037420b81fa04c2102c20b0166081281fc495097940f60628206a07703c4185503985de194a81bc0810932114a28bc5170cda144281ac495097a02cc2c45033848e176a818c5130a221a74817502781020f44813502f8926161e03183cf082d160e2c380c70b0540b624984bca05701742498416a0530174077806ea04f11b42488452a04b124c20a424f849e08f401950238cea19b41af826306a5408621a8542a03f17c4805501d8d6e406e3e190198fae1f5280bc67f0d4d405608681a8a0271a043535011a0220e1c1c989fca023283c1c68bcca01f308c1c88a9ca01b0e4c1cc8a8093b7283c1c889da899f13342678032a017086c1788268a0131564803c4c70a7931de25484ad18ed) (ReplayFast.packedGroup 6 0x47c582881f0daa2c2a467c66f06d2047419888cf070e0e341c5823f13a5233e46789f7072208fc4e848cf87260e6411f8a5c9083130c26f481f8986207a3fcc6910cde1fe41c6838b10820da408e8331047e2762452c59510fb1e843ef484187120e1c587481fa1a6137c3be87da8ff31a443fc8691103e04945eb47f98ff22be240fc69317c2130c34a8b810d1e2ff426f87792032207c84183a11791207e3498be10d1e2ff42ae86d517d51fe61c78bc88fc308fc19847d58cf643623b8c4d10a9d04e607f81a6826704e400c813288d711ac8b1476f8c6e1ada235c46b0ee223d445287d5126e1dbc48485270fc11dbe8c3893d0faa24dc03a80790ab6463c3c7878d0efa1dbc3ce85950b2607cc3fc85290a4a233c46f84c520d61a1420f84f08ee324cc3b8860d12391dc63ea8937114a1b54484918700ea01cc03b8391070e0e3c3b8881f10fa21040cf8315049641540de8de706fe0d740ec892f85e60ef245fc4cb09d51dc68c3893d00f201dc0dc8771125e24cc30e87af0eea45b445f809f22f9202e25186528ee345f44528387071e21f48d1884088d7461c49e807900ee11ac4998771119e202c3ce877b0f52138430e83e9125e44b448e480b8faa24dc36a89090ee2233c8c688f5126612b48cc88a5230e24f403985970b2607c42ab855d1016153c2a688df03721a4c725850f092246ce1eb841688d711ac3b888ce88d711ac1f19187127a01e403b91b31212463427091b911ea1dfc22487ad125e1874499446b88d61dc64528393071e202c095884088d722fc1f1807900e6233c23584058ee21df427043fb87f60074202446f88de12d28bed17d103d46e603c80731c8a11cc7fe84ad126546de1e883fca36b19cc2ec51b38faa1b5449b51b1862a0e0a8d7c7610f3946b63508518a3571a841a8519ba33618728d4c6710baa174c02983d307f9469e1f985d8a34b1a840a783508fab1f548b1c80b072622923eac7d510820e3c45247d58faa23d409587e1a31a233a3eac7d5230e24f433d916310fa22941c9838f101621040cf812b024e153c46785570fc1468e18a91a185460e0a3ead187127a19ec26084cb0faa233a30ec6370c39467e2dc8628a33b11242a6519b8f4e1db28ccd18d11ea461c49e84c109a2137c46f91978ef615748cac79d0b25464e0cf854ea32316f4019518f8ab615028c6c07500f2150c8c5c4c5210b42143c747e18d4e461c49e867b0fc201c403c80770f8a1f0c3bd87a92032137c35c84c10cca0e6c2a9837f02020c8401984510c3e24ba8c4c2f30775461e36986d1114a242449b893307260e3c40588410256047446787f903e61f1c25685968f8f1e743cf877b0f8e137c33186a6a30b07cc2cb51838b7a16ec0195181894a164a8bfc4cb0a9945f61c888a4a2f7091c1985179854618aa8bbc5b90ba945d6151837ca2e71dcc3c85171862a0df28b7c215055945b603c807322d145ae03c807722c945a625584688d971b2c1bf51678f8e1a9a8b2c5b30c3d458e1c388a48a8713142a150cb80f2122437e4eb9879e105273fc04d01450e961b883a49cab115c865845a9ca7394c0e48e7e9ca7395472981d11d7139560e781cb03a6395273fc1cd039639fa711c0db019e036471150ef83b603cc877505780ae13bc3df9057029545862df86288bcb39242f28e3c80830104051515f85de125c327515d8aea456e268854ca2b3077408281a6a2af151c80a51558b7e19428a9c4f90a9945460b68154a29f073c19a8142a29b13442b4854ca29703fc0ea81b5034d06ae0d381ab021a15328a4c1d70411451e0ec8208a28b12841f0510181ea0c2a7f6c09f03793fae2e3910089031204241848b1fd512067ff84811fd9450e2f385ed0ced44662819118a2830f6c1ec8676a16b01dc16f90b4a27f1f5c1fe513d8926105a89dc4c909d544e6262853c83ef15640fb513786260cc289ac2ed061516862d08208a26705b4097513183ca0552897c2ef061544b62dc85d2a257033c01b8066a25303c42d584b6a24f0eec1de831b070541260f39048a24b03b40375123826204e40808330a243194c328911f8b7e18ba88ec0fd02b9446e02983fca233055c0178414a22f1f5c200510d894644321a5c34b068e19da824c2fb209144562dc862ea22716fc2fd47238e4607da888c3cf09f6443e24f8414a21b1b34883510b879e0ff2884c03107fd441e17d8652a20b045411a8032a1e704ac29b50c9a0a20942860c4a10b0d0116022806ea173078c84e50af8d9a0bec1de50ad8f1219a2853c3cf07fd40361e7840093b742b403347d787aa0f4c33b47d380ce42b485c46c585f61b141de47d18f42164a3e7c0f3096d0d56350834e869b0d34337835484af016412b47c981a243223e0c04300dd14462888512852701dc14947bf890e43023dec06321e51eee0e190a68f7301cc857406780aa019a0c7c075031d095602c8254811f01cc047429580ee0a520c8c0750321065603a8194811701cc045443980f210e2205c05b0815064e03a819284b3016412c414b80ae052a0a2c0570289051e02b81468293015c0a4414380ae050a21bc079086d10ee03c843a811b01cc04647b38956119a14cc077053110f603c843c852f01dc14b47a3a01a276a3c3c7c90f791dbe3e487868e271f2438947618fa61dba395c7c10e55)) (q (ReplayFast.packedGroup 6 0x4fc36c851d02be008400a8431026a0d9c031805d084a367a36cc0bf0eee030c46a86d10b1504fe3bb88d510b6030c05f86d10b1614943f8413d827e04f436c48e9884e10b47cf48d580c6017421284311b91216e3bb893300c601743fdcdd5084e3fda3f8c7f1095a1fea3f3c69506ba216a3f2c69311a91dde3bb87e70fca1b4406180bf00c6017c2c588e90b1124ee7318d7102c23b2246ac06300be132428a47e7818602fc34988d48eef1f940308f5700be3a447a6893b018202fc058915504123c2c0b083610fce0cd43bb8fd8a2ab0dac49d4f4d80ba375249dc7e51f7a24ce06180bf00c6017c368858b0b121a4c474c4d10a292356347858a90b3058477547e58fca1ab40af80c3017e02c410484bd10b1217e1b38134900320047a685df1eb120062f185e11ff51f963f2836b1001215e499879a9003149429486d124a623a4400885710bd200636888e924a602fc06185250b16030440083bd1f3624ec345840911a924ee45183a1127523a606180c100c6018434888dd8bf645542fe48d591d2235446e85930f3640642ef86b49003018c7d847ed8fa21ae23f2c6d10fca494c3f387f10da220043f683a121061f463e887dea4a7030405f806100be0d3434a835306360eea3f2c3670fda0e3c3f251b5849646d4198485b80c2017c189835290b3017c02e8e731b460584773485790b621649298856a15b018c030908f8b6e17ea344c689215a423a929c4c3211e164c3c2879aa4a3030c05884bca3ff130c8ff524f8c4a189c2fa425785ae095a926c31b06fd492e2758134a493414c20b52478942105a742c08100fe18cc30b8e85110621fc38fc5bf0c611bee32185bf0be91be6238818f87a2114a001c37105721be40c78003001e1bea37cc71f0e3a1ce437c8293000a022a922c53b03291bee16a86faa487072407d814aa483134c91fc3df0ced48f605880af07a20144019523b82d2055a91cc549206d48de02883fea46b06e409c523387f248c602785d8a45f06f407f909a8c43127431083df08a948b63d68790a4571e9c3a0522980be055c01380caa44f13243508676a44b13442a68aef0a31488e0ec917c8ccb156c91186650cc6186485486b4a447156c48e921aa443112423d51b78baa174c02991b6a43f1a84287521d888611e290dc55b0a79486631a85b50c31485e04f82cea23f020403f911ea42b3ea46d484231f65484e6bb8f3508463cda908cf271e72185c7a0520f80f601fc12582d09d0b020403f863b0c5a220a6f1c08100f611e26efc08100fe19ac31748ed857e384a46cc4ab086a3ed2469c8d311b2156c476491b810201f42a84905920a378c22f8dde920b11842318e8491e3246c478855d1209246e2ac85611235482e040807f222a01ec0158017241519a6334878109b948361f185d6a417100423d520980f601fc1674f1784860b2a31ec63d0f321c1270fc2bb056e387a703ce0705723c5a903c68121b1481621a8618a407131426f52018ab23a428fec08100fa47f28ffc68d028213cc83d84dea3fb132c2a951fb80f601fc16851f9851a3a528fbd1f710d20e7c42951f7873a47d61d188b68f9b020403e84d10aee1552372c23f05a11b8637087da86730ce437287cca3e71e048f7c7cb2025202625e8478900b47bc402838d070e202229fc55b0a7d47c6040807d0ea53a5e1c388b2900b3a5c40291efa1623ab603d807d03793a5e74b8ead072e20ba756c02701720d940aa48778ab621da74bc86d10a2009c05c815501760ed4858807b1d2e47bc1ce8eaca3df389c0d98ee09d5b0e8444686d310f207c40b78ee89d2f01f474b8ead03e20e741d088790da622321dcc14f09920ee427551ed8442088c33b51eb864247a633b82230705479e80485590f1a1e742ca51e58b1602cc25d50e9890a0f3420590e90879478e2ce858aa17703ec85d51e185c6074c38051df841a08aa8eec1df06f2069a8edc6830d6d476607891d783b2032a8eac1db0195474e7d2842d1f6d4746250841aa39f0ba416191cd842a0aaa8e5cc6b07222b5a8e4cac5072231528e3cc5f07222b328e2cc6923870e4456a51c195a20e4463251bf898a14fa8d9d1b3188146f61c88c24a31b017c8c651bb89a2464a2e7c5b30b9d46e68be80cb00fa0e0a610c6d307792a6e6108391153546ce1c88ab2a3471dec26f51998efa1eaa86bd0d70a7d46360318516a30f14ec21b46fb85721bea865c04f02691dde36883bc8df7022c37d87768e7b17c413442998daa08220c6c0b50411004601e873c8013122430b82e101aa118404686f30e6a1d5c21c843b00120044865818d053145f603f82f30195458e085909aa177015c85d507180a600ca7b5c20f05761dda725c5c117d71a7c33b473d88c20afc04783038e7a0c0a5f0c1dd020a05725ebc4fb15e3127c20d4aef893246ca49ec37920e124de30d839b05160df248ec7930fbe1e443d686370c32198435a49098a360ff246fc28d0c6e3daa467c4a320711fe6349868f0cf21fe446788df121224741cb838f13ee2f045e6811f0c722efc49b86d5178924de420855d0ef224ce80c86b4923b1a3c46788df12121fe434a86930cf22bc456d8afd15da0e8431c83930d6e277c3ec811f0ef62104577490997a223d61c78b0091bf233c1c4838d070e1a54349868f15ba278458b8b070746) (ReplayFast.packedGroup 6 0x4a561cf8be2a5271b8c4205291842a1762947c4150bfd4a36060803293d727ac1c98b12a517187431b87ad0fba1ada4f7c9ef07262c5a944c3f7250f09342ec528583aa032a941c3f708f94a061cb838f140d49fe12185d8a4fb090c2ed527b84861752882c9f7220949e60f7898885e3086c17882b2a4ef2bf41c689eaa4eb03fc09b507f83e231a259dcb7116da2d9459d84ad20fd49ce18482d2a4e32d9c31d8b7493ef0e3c1cb838913ed49be17a8650a20b44144efc393070e277a882c9e1071a2bb2001c2d9000542d612291049c3f072c85a4e079c3e381a8f0c05923c1479624a91e48773147c1dc505783a2415a1d2c2df074949b607787c0922310a448846658c6e1992922c1cd2489477e01c91dea3b30bb48ec51e383b6478a149c2df05251efe02d87be9b7307846dc47f783c21fda91dc1d724751cf617c873ca4d70e8484150af83ce42ba3dcc0cf0f711f9628e87e4a2af07848ab52698092028a933d25924c60292932c45708aa00c41ee91930561498e00d801d24c30ab40648454a4bf067c2a8525d833e496e2a786750705496605a80b7055a00c422a52578946495617a80caa4a70e3c1c4886aa4a30e3c1ca881691c301e4470900911f1492e0cf8f00a2ab0c6c1a750bba43e42c2859c6610c3d42b633985faa0df19d41a9505d862a0dfa7f0c49d05ea18943274fdd8aee1dc27c3c04f026d3d5e1c3838d1409173e1f585ce9e9b0e5c1cc8a449e4b1834303861119ed1fc63f8905c9e470e0c16190648fe310a43f84f0b841a0b8c12a404181c60102783c2a105a13c06265854e9dc7078409c4e918cee1f5c740c5c3006538fe1e790249b8b0e0c1df4dbd843641ba6dcc49b0a921622610c5c5088e18a248bc01d07a24904189924a8c9b03f419f91508427084c134464b8c96032432648e785460b32462c04700dd217e26284dc8e471c8c3e546e78dce1ad23fec5390b091fde2a481a88fe7136c33b47238f42165a0c0c42f0301061613b85d480c3070c06b8722802b030c0588061097a061400a806300ba1dde3bb8db908563712030c015030a0184031805d0fe636e4031805d085616946e247f380c2061400a805d0b4a1dde2128776802b10bc00a472382c21c8c0334015885206140318015030310c47ee4015a4a2018c0c284291f3e01840c0805f1d02008400a85a71dee05843f987fd0a4e217a3f9c6090c1e1fdc3f986df8b6e174a0c2c8c500c206042748021002a04d41978025080206142ab85d5030213a447186ad0a6512be36f84ae91c7018c02f86710cd61462462c061018602c446285a50979231602e88c511c610a46d148e3884a231602e80631b3e1fbe2188fac8de319d4337851880c32314471842900c601847a5806300be3a1c3f780631f0e238c92880630de205842d58f008de30b5c47180d9030a074492886f121660ccc0318fcf018202fc61048e3a4a2018c02e8dc70daa238a3f7c18500ba239c6d28917018602c403184bd1f5e245c2ab918d00be017473a84ef0b56061c74887ee922f018c48b8faf084e3eda473c8c50186030405884bd04ee0c2c36a85ab056a239c21488e3830a155c8c6805f00ba34dc27788e291cf02c406184b900c601746de8dc691c7238c30888e69b7b1174031805f122211cc7918f011d0e38fc06b816100721cfc86f808e922310bc7ef48c59b7a10a47834185918a0614771891084230b7410843b98d420ee2783c0630fe13b8e21480631fee167c3f84911830a24446dec06300ba417248bc05d1b49244646281850b3e3d320c2c8c50b4a06144628917122135c60cf924c922f0174212859b1ba524460c288c500c601742cd8dc8830b10bc46281850b36018c48b85a90b4a244248bc91700c6017c010801501ae10a47f08fb11d1213a40c081c3026a04c419781b11e4a1c8c39f491780c6017c2d485a50b3624440b08e89084e3a3a488cf07084e3c0a462c185027e245c30889108fe310c47f847c98ef613820c2c58f030a1fc406180b100c601743e484bd1b89228e2db85d490b719c433585148f93030c0588185097a1fc402e8dd100ba1fc46d1813f10b61dde2108dbc8bfb01d43e441859ae21fc43bb8063027e017c2178429030a228c42d81810a6a3f8474084fd02c242b42fe48a3818602c403188a2830b030c0588063030a228e25e8ff08eef35c43f880bf0162018c214842f0eee06144628f00830b04fc031885b030a3bda3bbc42f027e018c02f877710b60604740816111451dde06b842f027e030c058806300be3a1c7ef8ff102c212dc22e84731c7e00dc03386eb0dea02343dc81b103e21ddc451c7fd0c121fda3bbc021002a1ddc1b281368eef0ad4031801500460fcc09282511e461ddc30488a28bfb1ff430787f28bf317f433585f8830b02fc05881849cdf39bc0b08ee29d2339d40b08ee89cc7108c7d14d718fe210a403192511f591fc6031805d084a1fc4499c4311b3d249e2a681a8918b05e410448458cf61ad2406c4490c511fc6218842500ba018c6e3818100c6109402e80bf01621fc41048d5a8fe304fc031842500ba371c29b84a7095a129446287f103de2034274812b108a23541ca882291ab027c23e4257841a095a42dc18110b506160c2820890b713a429b4849839242ea3bbc827109208a449346d991d2367a09fc85b0eee))) (q (q (ReplayFast.packedGroup 6 0x29c421a84a708ce46bc2c953d5a6d24f1c557855b071e0e5499d93d727aa19949ecc43514e14f5e9eb879d0f361ea480c8a810c6e1ad435d86610736186c2e9828b271d4f5e8c0906ca7ab2a3c21a8a8f0ab612d49e9c4a71ffd4f4634f82630b6e17da9b7c43526dd4f162de85bb26254f0e01983210ced4d3e2e9934f0bb54eb6264851d09d54c562fd85f71d1f128420a4aaf81022abc24d8db90b122b5e06281e720f12ad62db93c4955f4cec219924b20c200949e3839527864b6c9cd845708b2031c248849d006200741ee83df258a4c549c18529223a2abc56b8ab5155225bc549855909563a3a557d3cf15424eb455753cf8ab619949b78acaa7870e549e1838f15094f0e1ca93c724964cec9e18ab3279b184455853c3886619941c78a80a7370fcc9cd85d2997342a486993c319714f2e2638561123a14f29e4c26f0bf14f1e1ca838f14f14f1696285fb093a0be432853c38c6e186433086b6a783149482053bf86360eac1bf53bd86360eac1be528f8d22067c8dd925d088a11042a78dbd24de19c494753bba4ba4d441104e9180660c8474853b987a2116296dc4c925b54ede1ca8611159d4e6e01286730b7a0f7c9cc845b01fe031c248939b03514ed60da81a8a767055428c4a2994520e4c63253b1871e3142651c55b19454ebe1d090d2a5b7147496d53ad8aba4dba9b2d36516294eae08f8534a7531a7c9d3c5c30ced4e9602480e701414e8e62b8393144932c62b0855b19614e865b190a916b54e7e6de837ca6634cc451e539d87ea11f29cdc081025200cc1e881b908f94e661c1837f05e60ab29cbc6a70f8a0e543c68a7914ee402453a5395872a29f29c9c31b244d4e462b08caaa71f19cc1be538d9e9a27b29c5c4cb09d64e261e89236a70f16f411b85d4a70b1a7433b51db8d3e3a42854c63b24c642a48ed538386361a5433b5375a6ea0ab29c0c3bd06f94dfe18d8384a6fb0e4451a536fa4c642a49b75339898a130c65449cfa4c2273a95ac3dd256949861c783972671273e93089cea6f70fac3c55379871e29c29bbcb0f072228fa95ad2b50a4a143a9bac5bd25214dce1ca8ad0a6d70e3c9b54b0b83120a2c1c14a3b94762c2a9b8c38f18bd4dbe31d86830d694db61ca8ab2a67b098c99e536b872a2a0a9b4c38f26cf0e5453b53658722291251dc39114754d8e584839114714d869ae935f871e0e54542535d948e0e4458b535b871e31329acc38f18894d5e1c78c4e92df296c554814112dd4d563498676a6630e4458647a5a6621e929a9c39116051a2e187868b0f6146462ed85d507ee4642958c7a10f121e0434284c30aba4ac29a8d32b0882067c92e854f0ce219d4832837f0bb20bcc23883f7055a06f4972802324454d3e3399064a69b0c6c9a5c69f06a54cd62db869f26694d261c789e4a6770e3c99d5347872a29ea9a2ca4107222c429a1c39114794b9604a92e503794d06350814f0a254ce61ca89d2a52f0e544ee49cf939e0e444f0523f87ba48fa931c5b50c761862930c39326710886930926324ce36f40409265033e46ec0de80c9018e112c829854f20f20884336813524764a5a99fc38f072a29ca99ec69f22a94cee1ca8a7ea6730e645185261805a00bc930405f80be146299bc04b01454cd613185faa66703a405153318f021382997c3df0b9148ae915861ea65b0e3c505532b89b206942a7532981060b4a993c3eb20d54c9634e85f4a6470c6c725532187ae126422a531f87a249fa98ec38306fa077c0d4480390060e4c4184807871e201a086c3dd021a414c22d531b88da124427584cd0996116a85dd0bb0a2d4c6634c8676a62f124425e49b583e207b44da53158102133c27583d12627045c019531188b6124423e5279a4f22822987c0c70779256e0f8895aa1f3020427583d121f1328e2ae8ca2a61b13ac294930b81fe04ba984c2c7058a09fa983cd0b0c06340a982c0c702a94c0e016802f0566032422d530183be0eea97fc78d23294a761c4929ca5fb00bc00e8134a5f71b545b752f9870e2be297bc38f07122f1297ac7ad22c94bce1c78c22a5e306240de52ef871e315a970c30f0651009601292e0a5db134c0194c43871e310a975c38f18814ba634383a10d6d07e60fc80caa5cf098c2fc52e583fa04d2971c19703794b86061845aa5bf0f7c22d52d987564b6296ec0f303794b6e349850ea5b31a6c36752d7844608542ea52bf964a4afc59552cb93ce0e4c58752c9a5964b2296ac6710cd6143a969c5b70be94b461a892cf83ba04140d452cd8cce137a965c397071e2842964c9ed07262c5295dd2bb13d54b1e24e8650a57f4afc5984f7da332137a4f7cf7d13dd4b162db92bca317462c90d52c383120e6c3c3830d06fd4b0634186390d694afe5968665164d0b0e14382c305094af634885f4a5770e5c1c78a0e9efb0e5c1c78a129dab3de476a85911ef94ae631b863b19c94ade31b863b1929320e2ad855d19054ad61ee802f0d261464920831b02a94ace31b863b16cd486e262921aa5631374278841f0b254abe0198323255b135433b478b898a150c3c584dc995b158465652ab89aa05448d652a980a61002953d01924d54a962b08f9aa3a7474c6d252a38e961e6a950c74b0a854a7e37184e0a53b0e3c5e7529b8046030415951f3a3e6210294cc0c504114a5e1de817906a5) (ReplayFast.packedGroup 6 0x2c645928b2b086a4afa9f3d2d905ea4dd2810c4c520414dd69ba82ad27cb006c01883fca79b017c9e693bf03124f7c1ca838f267629c453b843507ca1e2a9f1d1eb20ca17525f5c5b717d54f3602f93df26be0e541c793c7267629c453b8435231514fe262853e818716f42dd93cc816315dc8dd405f8dae02c402f8fdd246247ac40485d307de030a833d1eb0ba617541f79067279920d61f785d880bf1b5c40480b1033e48c441a83ef00be030e06185d4a7c3005494653df8fca4cfa02fc6990ce219cc2de85b700be2dc4363837c906b067c9188809004b009441e883527994d969b59364a7bb30941c78b2ea7b74cfc9bed37d16094f4e830850ea507026c9415231803a026c1fb931091c7066c0cb819f00fa16f42dd905311c64f328f5c6730b7a4e62061c237002a4f3202fc19b00fa4db4924805f279902c63f280b1033e4d4406186c706fe0e0433a8673064601fc2a991eb07ee48c2061c0b10fca4d440cf8ad70b164f2c1fb84410aa6136406180bd07de00cc33a92d707052b5e05c8ad6a79712542208474a6a34d4492f53c38936162a058c7e501620fbc1fb86d7101200549e692d72785202603d8081015e02f440453c3a51a4f341be86c127854f1696b8b70a78700b426d936ca6a74a341be4ffd8aba47fa5b8d3db27992d4e20a85f8956b00b409a4aaf80fa00a49cc4843846e4f32152c0f3212502c636b82a5004b02c401242a58fca0a9441ac5bb0ba50a96988883500f6026c33786c1054a0df241ad311106a01ec04d936d279920fe0ab834c804b030c01284bd08e920f62de82370bb10a969ba80c1054a4f3241ac6710cea136c2ec8823833641923f2c12b155e0fcc9a984b507e22dc422c83f9104620fc264851d0fca1a4c9b693cd107a211c4218835107612b421a8ffc907f4d4c3688aaf07e64d4c25a8b711046160c5a98ab5273612b42749002907b20fc41e93cc96e3132c925819f0aa6126c8d74b4796e2156c5a34aaf955e1b449a952ffa1ba156497f536f886a129c7c653538256208c9b292a38c22290a836d35314653ffe2da86350c353fce1c88a2c9f1b164c9518540946f28dc1c88b06955f2abc26591fd2496067c275855315ae126c9e1858a9c9b17ec2fa82610ca12abe09586d710464eb48368b532736047c55784b502522ad42568fe9084210bc7f98dd3206e1d4403780ed1ffe39347c68463058228ca55ad39b26de4f14348906115694f1658e8b4916da10d49e9539ba7362d342ac8b3ea6df2cf458e8b4916da2dd45b3855926dd4e6e2ae855b166541b69cd906d08f604a404a84bd01864f12471c58911c52d4e5a08b3516362d4c5ac8b55086a4f2a9edc0c105594eae0c49064a72f0d343514a4394860e4458950018c222db2588c55b0c7610d480048d98f1a23641c88b111606408458448d9948228cc8108a389047208c46c93970996492c0cf857b235e154a9cbc8230da223641fc83f11046047c9cb84c90d324db400a93cf27994e5e9e3811f071e23641f9882327564e5a9ecc37f070201fc94653978a6a12d4193939706da31a460984ab1f6d4f5e03e807f07014f562649318a79f02bc05c82091d594f36946803303364e629d5d3bf03364efc9e7819702ad4b167798fd30b223f62946c321064600ca46cc823278e236426591fd2496067c2be85770aae154c9df8117023e04a48f59321251a42bc9d584b5258a0e3c1ca933b14e22a0453a8a7d0956102431a8ff4a7574efc1c793ab26d61a9c340867f17114eae3e587a1072a164c53884ab15014a3683c8381016a499c855c209037923669e38823251a42ac9e693ab023e4eb42bf8457096a0e3c193836d11b14eae41186d127554f360948015278b174c2dd93c500f64c42855d3c7279a13ac85593d70a3a4f529ebc82321564f3408f8117251a4f1c193836d27b61a6425a838f260a23661ca933b14ee29c446c8a80a60b418422b93050a314eae9e69373a75613aa855d3cd023e045c2758823251a1b4429a869926da4dcc0cb81b902aa42ac23d53cd90461b449e653d5871e0e5499d8a7714e22a049ea8a74a79b4dac411928d09924f349ec93c6a72f4f5c3409396a7b74dac9ecd3db0d020e3c9cbc39526764e5c9ec8a76a7b70e3c9ebcb8b170a2e245ca8b9327ab12b421a9008a79b133433a8671234e41940dc9311a62211ea948c0e909794a3618d83ab0d364efc1be8197251a0ab494891eca51b0eac18d837d279e032417a92d9251a161427f84eaa51b13249e651eb833e111435f86c723d64a3483c53cf86360eac34d939f06ad4f3633a837d06fe07842c280c926e94a4633a867107564a441be48239046132c0cf85532496126c8d791fd15ae162c27593c389fa4db49b9d3990ce6174a8d7c3f320970f4422a482390464d7a557c58320964eb2411caaf27aa4f5c8d78822a0970fe41f885830992155c825813f022e4db40199053017216229b6c3210b7a19da411caaf27aa4f5c2c184c9275a13ac27d84fd26e64f1c41193cd26d9208e411839515222b549dbc4350cc9208e0948117072a4da421a8665279e208c41285b707c24f0a9b9d3d50b064eb49db9372a7af40d483653d5a7aa4d7a804c55925fe40223e8c6850fa21ad29ead3d507e646be1f191af278d4f361ca93cca6d3184454751afa6764da42ad838f072a)) (q (ReplayFast.packedGroup 6 0x4d1a3c7c78f071e4d0a3c7d34716191e2e9b38b088ec30d9c82a47238a26145424f85888cc30f947f38fe508c238ea234c1bd08cf012409a42bd898619a2060c0b70b15017e2a8926524ce496406390aa804b00940cf87e50182017c49b80c100be0094368805f033e1f9458d8ad7232a24bc33a866f0646154c990849b08aa162c00e81350a4a14540b686ae818300940cf82bd0fca030215ec025033e0c549cc80230f1d030e80e86a6804b009406186d10fb6119a061c02501861b4402f40c381861f9454b80c315421984061824720aa0d6415e8391240e294a15ed2071719030e33087e5057a11a454d802501861c8c123905506b2481c52b47238722091c82a8359240e2e4a234cacf0722318a15ec6610fca00943c582bd152a030e4718315024e12ac123905506b20d943e3859701860e440f9896881872abc44b8b8b0186404c3e2877b09be2104260931918510af63c586610fca0af45438315024e2abc3f284350956091c82a835906ca11a41c88a4f12ce07cc391901288d322445c380c320261f143b0920d0f650af63c58661057a11a4123905506b2481c5264469898a10d412384df0efe1de43b9874b0f6640841f1818920cd0af633084c5057a091c82a835909be0e443c091ef17090af633084c50f1610d425584df0efe1e043b987ad0f9611a435382bd21651e2e11e87e5201e19843c5824720aa0d649038a588f171984123905506b243641c8868117291986330831510be1e2a330c661151646ca413c10902b119863308a8b2381198618a87e50cc2209c42f8a9e92cb031c25d48278cc20c543f2885f237919863308827023a4a7c4b248278cc22a2c1c8811d132119865558315024e2abc545866115062a4441381f3086a12ac061859720121e74553877b0f522a4c90c8acc8cc34a7c3304ab189a64c62555ca8b23892a4e34e86770982137a545c31510bd2a2624d845690bf0d9c8bd4843848e175a41bc4d30ced1f9e2488456804b009436b47db802a1e3e18a93e30336049c55780c30ba617541f7824e8a7f156c33d91670f1e1f6c29f909103120e6c82e478b957e0e4462646bb83124082330c391182508f661f83911561030618a8b2e804b1aec3c59231101200941f780c114761e2c9188809004a0fbc06086bb0fca08f451a8b2b165a2cc45928837160a12b431b82ff0ab64a34330865e847b1e2c9188809004a0fbc06083e30d764d8c35d84c509ba1de43a5935d0ab614fc09f8189108503069e2831522e20e0c0ef819b047a41548c8835d0046030211ec23d0fce093a3c5c78b10be2a2c1c88c0c90bf1f943c5885f150f2a1c1c88c0690bf1e2c42f88e398160e44544485f8f161aec836878b0fca0c54597818910be2a4c1c88c1490bf156c29f878f0f1a1df43ce8b1910bd1e2e35d87e508ba2b8c18a8b2f0312238c3c58a97952e0e4460d478b8f162a86555839118711e2e1f2878b086a31241c88aba91c711743f286bb15c6238c18a8b2f03122a8456984a718ce4bfc21a8c8491c70c5409387e5165e065c0cd8aaf11c62dc460c80230fcf1f9c0604c679f1a4bfc6418c8895a71f9422e86bb15c60c54597818915a62a8260cc3fd049e175a5b8c4d3232d030618a8aaf00662dc406083bd22e12b4e1f290730ab61e2c21a8c6707222b4a550c7e515422a5660c839115292a8622e87e50d762b8c18a8127165e065c0cd811d07ca129c8d484b5232e160c297815715423a347f3900307fa13bc1e78ff0a32f1a4c4718676a103465c8354aa198520e445504ae394764d8c571937c8d770c9c35d507387ca129c568d08110bd29de3c7877d10bd1aee02f86d10d752056263855920e51aee02f87e50d76067c58d8557027e210c56846bba78e0e541c7935f267629dc35d8a71086a199454046bb902a206491886baa68b12ac32f52bf8c6e4ba28f5c3610d5d00969188024a3470d8c35746bb81861aea497c383125e0dfa8cac19f0fca0c6c5974ab580362ad2833d1eb0bad2b468f58ad0963f18d46744937a6a2155c09f8843a69e0fdc40490668f6b0ba41be46bb8ba617541f788428cc31edc3da87a920321ad435d8661126d017e3f28467033e017c58f91950dae3f749be92bf0aae290c83684ab0b2628dc3ce84c323454afe0cf854f0cea2cba8cacb1f147541e631b86870d692c7e58f936a96df0ef483c4b4789361152597c38306fe0bcc9ba4b1f871e0e543088a809637067c9dd855095cf134498a4ad1a36e46a42a94ab38516186a528c25d0bf523661af909488cf017c52887e511b22acc2338b1f165e2d2c94f8b6e88cf294402f87e511b22acc568936320da13141f2846710be10d43c091ef15cd2b8e26283e5094e119c42f84350ef62d1c8ca4ad194a21f949be4ab396362b8c5ab8b27257e2d02528c8d900be4f7c9a2839514a22acc5688a91253f13149b7446787ca129c2334a51872a4f345448a510d020f9494f53cd871e0e5453892bf098a295c9b7c3e5094e10d4233c4dd08ce1dcc3bf5345872a2afc5458a5315564afe1f286e38d021b8a58cc42b0b251b8e371885e91b3017c9e687e5257e4efc9de818927ce155c58c8a3b26c6131446c879d0b2612b45214b1996322c94595936f164d4afe9e6805f257e28ec9b193e90f1e4d749a2906d086a486a9f4c77d10be0f9483652bf8fca) (q (ReplayFast.packedGroup 6 0x38960f3837e9c1338247b08e2505763c62704ce09056e0afc70d4e099c120ae478a4a4987420e7c52451978ea615448cac4950b152bae1ce8aea95cf19b457351718bf22b8c8275167833a2cea5a9cae316a5459617482ef0c5525960598964a2ab07740ab513180a6174a86cc1dd020a055286bc74b231d43561e88032a18b03241554481890e1202859c2f3056542ae1ee8452a14b0d4c1a7909183c6055a844d3c30aa5301624f8416909313bc4244bbb980a0e745dd50738842371a836cf991f7a1acc7df506789b206748338b470aa5419e2a6854f08aa0674829501d8332153a19cc67b067242225e8c38b07222f42127c115049d329e34f8cb90ced30e661c8ca6a01f0f3c7404bb5873a0a345da500986a63f9608486769fc302d405983ba926710944994f918d424ab27c6c5d50ce60cc27c2c5d50b7616f4790c11500653a0618b8319006532e618e8cb89c77031c20b4cb9863e00ca061c67b018532a66d984291f9d1b9e33d86e6994f2f3c1d18b96992715746544c8d9f6e3ebc2138da499132f441c48b16990b1a8426a831f0ced320e35090949903027c23c4c67829e0d325bdc39f07422dea4d7cf991ef60f0c7744987873a261a3b0c761135e15844d449b3936626b62ac89ac970f2efc1d18b8698730e841cf8b82985306642a94c1982a646b260ac4a719012e4e34a8b92981704040818676980f02dc063820897270c7c1a741fd83b6162a0fcc1fd03f12e2e0ec83ba96e305ec0de4b6f81fe06f25a5c5b924f52cbe2538b2e967713642a74b2b95ba0e8c5764b198b720a8c3158b19033e496c1c082fb0d9a079c8934b1996562c6258ec4a716392cbe1f28fe696570a8c04f8b1f84860b4258dc093059d1b26364867696330a8c2dc862f0c56127498f84529613135c22a4b05871e2c8a571c69d0bed2b5e28a91310a1d2b260fd81b5125d2a7e05a80b307792a761e78418953716cc30c4a99850e011414049698c06342244bc4c50986329a448c2ed077914fe307853e8f8f2a5c198477d89a649041f0453f8a7e2a6c54f46819f0a3c8229fc6d5004912ce25984b10195017e3698025953a224454e80250efa2a74012878f02561a0402f8a9d004a1f1c3c78969112e0e4454c853f159129361d08a4c92d3307462c853f18751f1e340805f153a00943e38a9912d22b223e3ca9d004a0e4460e896918b11a060128a9d0f8e2a74012933102561a02569ca8926092b3e32e90a4957702940de4ab78d3a19dc557c5c11d0129462e18a50955b4ea40194aab833e0dfa279c685028249ac86a84f2954b4bac5a54a9587561a6c54a4a97846a091401949698cf6067c1bf839b0d4e1f143e1877b2032137c4b4909095270ef446cc2fb05ee17e23d2c6a111b1173e1f587a50b9d2a2e2ad8a8a94ab134c72549698aae13048c94891804a2a5a340c05f153a00944b48681112200945498a5520261f143bd8aa524062ab2552c0b110822a92340c05f004a2a744b4868107220e545864681872200945498b8f0d022aac86c8c3a955702c49498c2c92d325a460e4a9387561a6c549405f953a009402f8aa7958e0e4462b4aa18eae1bca54ec60f00be2a7454fc60d15a92a7602f8a9b8c1a0e446344a9386b22a5202fc05f004a2a4c54bcab7072231122b2c0ad0f2e159254ac31b273e4552549c05f1526183455e4a9387222a1e3068c4a949b1a14263856121ae1ae2521c52f0d5d28ee9e38a3a947b4ae458f8cee8f0f0c3c3468786914b229435c496b872a2b2a11ec1f30b29017e012823d2392009411e805f0f1d22463e38a3c80bf08f401286d100be04ac521889112d20474526855b07222a4c4b54a4398b230ec60e89a78ab612b44b6ca870b2508f6306823d0fb7290c4d3423d8da2017c30691cb047a156c08e812b0fb625b45408a9315391f6e1c8812b0da2017c30691cb047a156c611831507d20d9c3ed93ab06612a4e0f98a8b8b2a2a1e3ce8a598ef6480a52bc5250d26294e1b586ae949b0e445644a43871e290a4d3ca4d1625215e42b8594926f156c2ae8ca68efb0c543c747618ab615744d342218c6e0bfc7c8418d80de0a0a0b4c5b30c3504fe31d90c480bf1b440cf813f00be1a4c8f891bb09a215e42ba85530efa4c8422a831506360c8c00e83d116de4eb405a8135014a14940de81690a29017e0cf89370cda19d426584d927320e0c02f801b1b7a04741108ad70b1624bc05b8363014a0d4c91d81bc827f067c36887610d2647c48dd84d10af2155c2a9813f088a1df418d928d01362dbc08d818d03791df68f493988ec3067c368802514a619d426584d72732006c200876115ae4f2c2c54761833e1b4452986752732006c26584d90ec20474972837f07360e0c14584c1004a1544219928f08823f8425e8a59150e067c2a8843322ca1eac3be84df267e295a543d3a1150e137c3bf87790f5a406465c935e950f324c8548c8c94b3413c99d8b3a8ec3067c3688a530cea4e6400d906509b2132c3b081348443067c1108550926f067c8c9855315ae4f0a02fc19f0706419449b805f20aa2b5c1ae892e94af2cc459590a91651294e0cf85532326110456b858a949f0e3c526c395150125a61c88a9892cf15ec2208550926f2ad49cc48e38936161244bcc3b11230e44556485f8a861f9691686188fb729dc8df47c7871e) (ReplayFast.packedGroup 6 0x8aa839cd91129e41cc875c69f1b9541ce43388b30742366a6e5c2630bf619cc1a74dc380fe01f48d84d918da235926c3c07f00fa34fc6968d910f7e43ac9224d6d904a250c14688869acb24a430689489a3b34746b282bf1b0d352634b85bf24bd08a6a2793f91b3e514411486971b861b34a264229a8a2372c839807d1a9201fc6c680bd0172163434e8229111251541b88dac845301ec03f8f0f0ce60c542fd826d04e235b416582289b9702ec05c807f00fa19b433886751b8617ec6e586cd28ad372e03e8d4900fe36346d683851b95515e1a08dc4a8ab02ec05c83baa8a301f46a4808128a1513603e8d4900fe363400f802b002e36b49ec8dcb86e222226e1c07f1b1a02046e18dcb0bea185c2df8944a7f301f46a4807f1b1a02046e180bd017602e436886d5223e44843b58dcb27f21544a26544fa896513ca29c603125151462a893f91201513e03e8d4900fe36340408dc3017a02ec05c86d10daa44843b585511b9618b49fc944d8c2e23eaa25c91f0c1a24d2a24caef227a11e2a23c031005e0c923c3c75105a5186626384350f0e1eac30c53a78d2e4e9a94dc2d105a64a6c8735445805e135c0d3c553034e15329cec09705a20b4c14f80f5273a00caa21c2c505da0e0c0ef80caa88300cc0d293d8a87f16e401782a3064645e488a8383093a0694229543d80fe020488a528787f24a1aa1dc2a311ce50e6168943781ce028aa1ac2fb0c5550ce24e9106a1bf437c3dc543181d6011212cc4ad167908361068258a6b711c473f50c3a186102a5abd35b16ad4d669ac8b4ea85f11cc73f4c178dea0232582cb05182d26ce59a838f18551d863b089b3137950b634f8356a857302c0194ee38aa63b8c2a65429853e0e0a92fc6410be9442600d91089f2301240198117014d3d261f984ea9e5f3e440194e258892497a706c1e11c492be634b86410bed28fe26890aa800f3d247a78f2f000e3832170ca3f15f20a345b242dd85c20b7416a8f30a84f0e0c19583230269008e01880290046006c9a954258992508e350814f0a29508626484eb00a244caa0fc51b283b0144275507da0d6130c83e541b8c6e186aa0cc4a328192cee07f8b3aa82f0d6489b541580fe0bd49b554139f2a178c79954118d3a29449f38032a81f31845e483a317214a5617a82b29fdf124c20d4f5198664a546604f479fde3d1c2ef8f509fdf178c2f08feea22719448898652845324a441482291099503617d8650a81736940b08e749cd736640b08e6aa81300b4097540780560ffaa02c0370115500e07d8144a803302c09753ff81f606429fed1ed05554fee24d8549031d06ae0ef837903554fe66e4853b1b85018601b8060a7ef14e40d4513381fa44ca9fac0b3018e12e2825c49120954fbe00c93ee834f07840d353f383ca056a9f8c05300660fc45464c7380ee01d46f34b9b98e605045cd53ef805e0ffa9f6c031005e0c943eb4a1b836600f40464959943625640f98a0aa29303ac8a45155820a455282fc04320bd4fae0218134a7d303ac1044a2182b60564059801900dd107624c83d70839257e4af8c4f132607bc509495f92be28840f689bc92bf07cc0f8895ea6f30f445a353698ea209fa548c4490aa52a3e07e8158951b014c1284a33951a4de45194a8da6d22a447c68a8d0c1a2a3a7c6c367048e3e329f3c5c1082217ea9f1c11100654f7e338854f0aa60f7c5a353d38cea19bc28953cd899e13aa2b1c56301594136228854c8eaf135428a4735a09a4f4a14bc0531e290a562bb915a80130a9c14d8024800f185c16d848908c2002415c8007000a10e414a87390ed1002623082b90c2e0b6c07084890012023c37987350eae0a5c0c5843aa7970abc15582230c511fde08287f69dbb18949374e599dba3b5c2778e58a78f16e431553c59e7a0cd47cc50d38b7e45e2370c6850dc2434a9e1c31b06a51b2e337866d033e1b2c8c948599cee21646d353bb8c4a11529d5c4c309e14e86339866b06a54e7e8bc82a3271d004e10680131e150e960e583a48903155c240537d813e11ea4efc38f13bd245e1ee8916827b015c09e537580a241a4098536f80a20ff29b5c0f321a14d9e220854ca6c702d405b8650a6bb031406386509f0b00547c25351802a00ca9a7c07b010211ea839c07d0102154a488c91120e636fa9a3c151268714546028512a67f05441a9533b9fee10a46ea53318d3a302a98fc35104da0d5a989c0ff23954c1603e808101721dac48d52eb829a0d4a972c14f268219d48d54f9199723e4295cc69f04c64c52956c5bb07e2174a001c0d300054a4e2ed85d50b760ff2947c84d071e22ca933c6730cd60d42932c25b044917be2f7867692f30e7c4bc525b83ce0eea92cc54d0aa645740f080caa48319cc335913f80a244fa91dc69f0bf548c600a9312a45b03bc143521ba31207640ef81bca433047c9e7520d8b7a08ec2ea5207a5ae0aca8f7c0b5253147a60de80ff2195472e028813499630c7c84d4c939962324c6654bbb977631b28e2c03303364f628e0c4d307c146f618d8c82817f01f484d80bf006520de3508836a36707644974a7794ee486a788c1bd022a3c4286ac3131c9528be1c38a2e9ec315a43b84f5b87e611f278cc69d25593c4603e80329e1f01f403f838291db3d6c4768f0e9c2b381c7ae8e15057e3c4278ac08121a9))))) (q (q (q (ReplayFast.packedGroup 6 0x195c06a80111e2510de03f8f71084a3dca16ed43d0c0e35b215dc821104a20ac40e881b276e28ca003c07d0102154405e80bb0c9e02bc03d807100fe202425d82931e8e0aec16e8007086e1ce402d85e3090a3a8c7088f591eaa034c15c81cd159d1ce603d807100fa3d3c75e8e411ff63fd402c80d3057207342438ace800f01fc15d80811e8e01ec03e85e10bbe001c75042bb8e7217842ef8f28851f021432a8617287a2514414828f057622241468758857704f42c2428f810a195430b8829287a25142c2813d11120a3414782bb04da2132147c07b00fe09d4147473780fe362c13787368eb31c8449c8085287a251405e80bb00fe193c4a486350e733dc42f18f2a8cab195404247218b0a4cd40424585810a19542c2470780f601fc58f465580f601fc58f80bb015e0c2a2c2c6550b0a370c05d80b9077a1b4494742bb80f601fc68e82bb1a320adc68f42bb85720aec6b34655810a195438383870e411cde03d807f1c291cce1cf807f05fe237c7c1890f0ab623ea390c70727ae50f405e80bb0172020403d807f00fa220c36a86d1059e1dac43c888d0ca2221c409855110ee0882383d3d710da185c1c588188cab50f44a28867003e00ac00b807f00fa22cc30b882912924f6417f8889073a0a347ae461780f601fc78b44379e62178c7c44085886e02122c2c0bb01720ed221bc4371ac9159e33790ac8aab02bc00b806e886f1b4421b443d810201f43368552886f020403e84370cda10f42a98736887b10dc040866d00fa15546ef86910daa0e16404864b070910de00b8437015e05fc0374437815e005c357836b00dd0e161498385117a1804464438581020e144a6891512862c4447f43858c0224b44838921276e23ca149c935121624c449f88f7276e2302148c38711110a3e13788ec815b02b4114ce97111102b603f807d07564dfa042c0ad010a0a443689452815b0214a2580ad010a08a42ef828f0c0202ec05c83bb017a194c4a688af110e0e7c6db428f817a02ec05c892d10f60eec450839f0ca636da056c0ad027b0c6c78740ad810a08a405d80b9015a0a3c2f18293070a24c409e83bd27ad04f605d80b9077e04f21c2c08100fe18b2149c0bb017a02e403f807d0caa08ac3398dc5070a229c1c3887e851f02ec0148269017a02e403f807d1ae634f41478655045619cc6e28d79070a0dc4436885107422232147c0bb005209a40408d7d00fe0a3c6c285df0c5a24c2056c0bb005209a405682931b0a177ca2540ad815a0a4e2f18290815b02b4148c6d1127102b605d802904d202e401380ad1a5605540b68d76815b02ec0148269010235f41e6848500f6346c03e8d3d00fe35cc358805b017a02e403880fb03920a446c186cd1af20b7c1b8829309da360421b85850a720654390871d0e6602b421e80d301aa184c6ba915f1afd10de2cc859d1afe354c06a81b31c3d0a4e01580170c06108449488db1b0235ec28e8400852301f469e81c9010235f41e684850056005c277853b0ace1e543b18437084211741ff8d7a8457020403f862e827b201405d802904d202f403f86130caa04f4115828f0bc6218449f83a310fd0a3e6b986171b0908ae6c586171b6d04f605d802904d202046d78d351afa3d1c19a8860810b02ec05c807f00fa3644042813d0cde1a7c6e2413d810a364405d80b900fe01f4108822b0bea19cc09e422b9b2202f405d808100fe4482108c0bd01762372044c0b90102022209ec2631b89021e1ff84ea810b3644114805b010201ec038802b002e01fc03e821104560a3c148813d1ca6021c6948d151a5a34e469a853b09160f34042843708ba118c1ff8d32810b0b7c29d83710ed21d9c39987390e3a1c1c9228193010a003c1494737817a02e436a8588810f08ac478828f0522021c015801708424cec6e0870189d21002043c1cf0d221774040802b002e01fc03e848b09de021c6a58d8f06e20b7c380840b079236ec20091fd0daa4b6c4694701810201fc6c7807b1a4a122c02d80710eb21d6c39b87011ed6034c6b782771b2d021e2ee807b00fa1efc3ac87190f2e021c68b837101f649123cbc7bf0eba1e5c38784ef0916073c03f807d1a7e03ec29d92431b0e0e8c2b340878bba1efc3ad848b039e016c05e80bb00e201f416f80870e02034c6a0827111b90a462ee808100f601c403f807d1a4636bc6a28d8b027a34c40438db4851f01fc03e8381100904f636a8081017a02e4044c07d0ed5021e0e480fb079a1214277853b20ae1efc87487590eba1c643b1870f248a064421b8145051e0a440438089027923c634880bd005602ec05c801f010201ec00b807f00fa1b5488f91210ed64f6495e85f90aa2201433885190ebe09ac16788f11b1636dc6ca86591ad923c642688f1111a22dc5da882a91e3020403e8d6b11e2373c6a88dd706e23a126b5cb7b1129213603f8d888ebf02ec057807b00fe0a24168830a84571a441b08dca842336442ee8229017a02ec05c80af010201fc03e894f20e608ac34f937f1112098c1af923b116619cc1cf83571b5e362c6bc9229090a0f3410884ed218508ae8398d91129e1774114886711660e8411586dd871e2132115c0811b5e0f34242807f1b1601ec691886700fa0c9c82e8365100a1ffc698814108161d643af87290dba08446bc826d04e235ac703803d041e) (ReplayFast.packedGroup 6 0x4672652c8a10bed322627f915498df0fa41f38c6e9887058469346cd8d9a506261cc4ff27e5274e49885c920ea006c09749d19872274c1c389d098730e4487a406380c6403a61bc9051d05309e02892fd0801020e04182b911d92ff68a0841497ef006c016813097cf00b401893e5232210025eec127022a2aba5ddc051222d2ed619790ca82d318dc0b44baf891613bc2054ba3890e461a5d0c04903792e2605780b9040d2e0608192ec96ff15bc2d684930a2d2df6151943f16324c725a6c3670fc12ab618990d515592c7e8c1824b0bb12c4607f81a895db01249994acf81ca49a2530d1410831296e740867680d71a74131909518ce053c8de86750ce6144c28a8fe1093e079c20880cb194e0bb4035804f04fd29265bd8b8890af156c42b425984b22cd237cc62f05a2127437c4a33992633c24b4cf2512d2183c3048cf492d33c9468085cb1e4a25a24c3c03105560ac417a8c2092ff05fc936497b9d92173477d497985460b424a6c3df08b1251e26484cd25710d6e189835b2349250e2e084110be924fe189835b1905198e33184de9273310c5a64935847e505a498c02f003a04ba494c08109364752492c55b195d24862ac8cc0923b32942ae8cc6922b332449b8cd8921f33942ad8d0a91c70784471490b83c2426a483c31b196123fe336867506a123ee417842d1b8d150621a891d0a8123de07a903e91eb502c77448f389923d22478c4510c510ce61d1831102820ce2469d35716b123260f3858a91830a8c31748bda4420fb401985c7055222de224862e915711d4050c47b01d20282453c1d501fe4ed2450c6730cd60d3a44dc24311451efe17d91d68e431c843df83a107462602443c64b0ca61274317488388da12e243fc5b90bb121ce07a887290f70dfc15945ef8bd617cc33b45e98bd217ba439c2ef21a121b600e806e90d30cd47854867a3da0aca430c5bf0c4a17da083c1071fc907160e282d90df9214e3eb907084ab07940ab400f801e0952428c46d209521362a49060907343b428c482f905e36fc2138fe6905f107c2118dd0905732241c388f4904b2a0c1c38a6c904307dc1c5839115d92076a078bfd073a2eca40dcbaf18b20e745fb481990322e3c1d18bc690330e841cf8b7e9027503c1d0839f1701140628084f70ced1f963f28a4b14ba0e8c54247e59492296c1ce8a6e8f7f1c844c389928427084c14447218e4225fa3cbcc3917751e565c683a317891da61c989dc8ecf0e1c530475f997246aa3acc1530e731a8428947378be24742392c4c7051907de1c78395071229720c8ce6f1b3905260b08148826f014409b414583921c3c38e8725028a07dc0c8473383464172391c38303be0df2390c97912f514f626290850a791c7e1cf83a116f91c1e2c480ad01951b965d08bdd073a309a36ecbe717460e7461b465580721f4a327c42b1fe1161629585250b050aee00d80310801007e2649384800f007c003429384c60a1a00fc2bb0e0e209400f8707104a370c1ca8292887b12ac2cb43b580f601fc372438587e64d3a1b4cead025d001e15d80070c1e249215dc611000d0a4e0038611108d007e1c58886802347f400f807b0056009c00b802902623c4409a4007800e0042146c4350fca14f2056c0bd2609021605d80b900fe01f409e82ba800f001c00b802b0052009c92480ad000e02f40158691082a02149e78525023e1abc1b4828c810b02f40158007082a1a44042852514a5021605e802b000e105434880ad0172009c14991fd0a3a132436886af0e46508404281548527005c0138130852309dc8fd40858d220c4c1ae808506a2140c820428d80f6009c00b807d026e05e40de42218ab247fa056c6d5002302ec05c88b3051a02b400883ba815b02b4110428f871a2222110c221051b22cc9eb8290844322cc05d80b9076a00466e186dc800f0a3c003843d017a02ec05c808100fe01f47c686d10daa194c3b5862d0aa20e12003c28f1b86001c03280bd017602e4040807d087a0d9c34880110da2098c1de86d5100a447c3b5875f0ca239342a8823f04d619c428c82211106251c45588210e66250a110c28d10da21cc4468879110e204c2ae8220851b02ec05c83bd05261614146838710310a4e14991f510a50a4e149839d10d1185e040807f0e3d161603f84291ed1121633786730be910f614782299b8608a221bd1210c590a3e003828f251d0b7677081611cd90a669e7812e85270e7c1d08850851f02ec05c828f0da20dac14c83bb05260b7434a8dcb115e181c45342dd916e0a6443680bb01720eec05e885305ba0e8c349843d0b1a2254952889a852702ec05c828f0da20dac14c83bb017a0a4c1c7882f073e0b74349843d0b1a20e4952883a85bb01ec013801700fa1abc2948b71026d0a4e14786d105260a6605d80b900fe01f414c82bb877a0e0214cc07f00fa02149bf429386d61b4405d80b907760a4c34a8dcb129a181c49f4293911a21a41ce84291f290a3e1478ead017202bc14c418188520602147c017004e04ba108c69523d5021605d80b90da204f41dd40118da21a4410840078caa1c842c28085287a02f405c808100fa0a3c36a86d10ed6154409e8809052650f430b807d0102154440482bb017a02bc25d80bb01720eec003864f00f601fc16e8737086e177c1738d8d1ede3d7c70b8f6d04de)) (q (ReplayFast.packedGroup 6 0x18bc17a93fc8c0b129c2568bd28bd74db4957450d9816139c6bc4021805e008485a94168a13195c32e8f8e856f01f494241b38366000a132d39b166a2d0206ac0d51c5e038470e40d581a603547bc4083893228fc827405d84ea01747fa8082843b02cc84e4083808e0f3c54e84170a1a142406480b700de053c84c826880bb011c1e7826f00ba099413985eb1fea402c54e8c05082e40ac57790c1017a03240638269005a087410f8be7124e18c4264851f023e4c642898dc50d260dfc0bb8b7f01060fcc4b44083a21201049068083056e2ae455f860515790ade69f8a3d1a0e18246714083a58a3b543f2808311da0adc7024ff58bd6011c1e7826f00ba3f947fa80bd04ba38427fac3cf1fca17cc20a84c90226426400380328bd7011c1e7806f015e02dc82d84170bd609747b74fe591461002132c04704ca01bc023825b079e098c9248a9d09aa30140bf934084cb0f3c023805d015e02dc65c8417082a09942f588368c9f10843274ed79fee109480140df81c2037a6f8c07300f237c22a2c545093642aa06fc0df1dad3cbe05c8dc307753a2e21a937a90930e8c5e64837906e3cba3a7c07510910e967ec84ef1f9d072e0e583a506e21d3c38c8192986f19dc4f5c4d909ae00ca482c905186e37842328e8a93cf16e44f2ced91a3d0a362da8635051927867c381370bb1198e3bd866293bf27844ef89cf13ce23044f5860d1fca27927c4c8c1093a45e24f3c5bf13d6279c4e786011f113f964e789e113be090c473897910fe039c9ad4f89969627927c1c5b924fd27b61c6838913d913f62cd80b7016613f435f858a9eeb171c150862a9ee70a8c1674ceb947a33aa5acc49d2775280603f925693eb02cc06384bc93e327c44fa8a00966b2d642b08b3499c34e446704f71a026406c974485b90b641127b7c05d008650aa7b6c4d10a253dae336854e9ed30bcca1a4f6783b2081a7afc4cb09b204c27aed0050cb23e2a7acc3b7251a24ba69ec0f50979341e6838d3c9eab0a8c9e34f4f8cde19cc2fb4f49813e4c427a3c2a10b8e4992798c2a1044917fe5fe85fe9e570a842e382248d731a0c2ad86b89e53105c28c4f258a3a23ca78bc4c90a3e36bc70883cf09d53c4e65c80330b8e489a788c017280d3c2e20b8c189e1316dc2ec4efba04e18a276fc49d08a51d662b987589dbb0eec97242cb80820b2a42dcc0510b53b6632291609d4702ec65c8ed893e327d44f84a138466090401949f593ea3a8c5094ed98d4242dc3af4ebd81760eea751c3a313e53a86512860d14552c06264903109d52b6e1d0839f15b52bae5758b0093eb0e7c1ce89f49d2f3a5c76c86591e113a5e32e86571dbd28767cb8f750cb63e723b8c4d10ee215324dcc4d10aee3f7434c91590a250b7e17182df1e4d256e4ad8c49143a07b44dc495d9376263c0f8895c9d0b33b483f8a2a8ee313443b891590a213a0e805826905f24f1a737c81b2449394e62a8e41871e2d7a40dc4ff22b21dc240cc819103538ce337867510cd387e3078a2293fb49dc1c4839713f9385e339866f0cea47b417892950bed13c6263856109e1336e6498cda9c23044c09180328293070c0a44a1b888a5112068c0d1143516860ed85a09b0b00b46c24ae78ce22b9a001c1cb0005381e07a8d349bbf0dac9e049438d3a250a6ebc17f0f81208615a88209b9f03d48974dcb80f642fa6dbc16b20bd2be62df8af882e305c48a44daf8a3e50926cbc69d27cd365624e8edc959f06ec5674c7380e631ca6c8c4c9283d06be0ee81ae9b1f03a4a1749178d42245a424c48b1091363626892589b170c7c8044d8787ae4ad26c2c01920cd2b9e26b8ae69b070c749d4410d8a9604326bfd04f1c7e11e26bec6290c5e128492a421384260a1a6bdc0e51cfd249e264811f124d238e2a488e29af3013c8434d75825e04cc02888be9ae70724a014d51803a00bc0aa80b300dd1cbe0be926c801f1c34397800f229d1c1615c9404839f015c0e7870496db013c01990cb04a20fc49e64b65809a0f4423883fe9107124444148fb83be45f2181c0d30606022a31ec66d20dd074e0e986b30c7920be41788fb1fbd1b6636c8fac96bb19ac3398a60931b04a408b8aae92b7256c0f781f31419256e4ad898c93d32db46a889e90c1a2d745b6889b0c0e2d926b7c55d0fd935b610a92949ad71a1c6b3c55b0fd9359634888a304da423a6a9c2650449354680092fa9a971a6c9df831b07564b426a2c4a30ca135061f184e08cbf47a416944bf8d6e12fc32f4afb92620ffa520c2f9050d23ee47d8ff093d329041c5839915f600944f442f785ee402c1be4d3f9ece38cc15c8f7e9a0f341c684863b1a1d341e31b86391a0d34f66868d130c6a344216ec2dd1b3534e67768e7902c236a269ac497097934ce34e85149a63496422780cb1a5b15e480e4d2b8c824582694c5bf0b860aca691c4491dc6136409880510092488268fc62f0c520bd43294d1d89d2309a380c0510e01346e26591fd0a3615a47b0914d283e03fc8c683d110a214442d690b122b242ec18d91db15dd34662db93849a2f03c41044d15a88e4502680c51501fa2b5a678c2a9044933667658e6502c235da17bc2f704d133260ef83bc86bb0d7489b464d899213ac02883ff005e0f541e7850f0a2a07940b681550c9a489a536c38914d9331e2bb8cb189a2) (ReplayFast.packedGroup 6 0x423c2db800706be4244140936d25991d0e3088a230e8632149bd93c58c122d9a3a1c61114463214353c38f0c12317233ec67d0d4e1f143bd84e10e860f8c11385da94cf0e541c4839714ce00944ec53c1a59a0a5c42983d3063623b25fcc6110c122fe24b5c6110c1225ac5b353bba50a2d9a642c5b704c6365c6428007276b228c966d38704924d423a1c6a70f8a1dec3a192cd06514ea686591cb0bad4e7608191ca8b7b16ec2de8e40a7371a7c9ae940d020e50b28ffc3ef23fd29762db83f914b934d69b18d34a72303fc1bf538fa55a001c2e986710cd635e29c2c5b919094dee1239416a68f1a849a349b785a6273a0f8c95903da07c44db536d879e174a9b5c4e30ced4cde99b82cea6b7001c2ed85d507f245629abc3ef0ba54d4e00390e78bb60fbc87352558b76216a83ac0b7018e081a53dd0751815275e4eb8a7a95ef2bdc92a5349871e4dda53eca7d07162f224ebc3930722275a5e3c38b178d4d0601285c5106d4cd61c3839114cd2dae1c78b6a96730e3c59c5333873229f2670c4c90a3133166708cc49a5b13446965327a79618b2771c4cb1dc54c767c78352a60b133c33b52fb82a607a297ac0b3016e1622060c0b3018127ee1c989faa5e7132c33b52eda83a4d4252ec4cf194d27464e8839307320e3452e52eb80920b4a972c3a70752032a531c39114c54356a0e90d49c8304b472052b5a56a4b4627583ed1c214ad62668e10a55f162c0f08552a54b39cc0b08da2810f5074043528f8a06159a946cd910a360ffc89d4a7b94120e6453d406b86be01aa942c38f18b92cf607f81ac965b0e3c4c74a238c1e288a4c1c38913052bf69798b2c8f0b1e14422c38f070e2bf23c2cbcd07122c4a33fc38f167913c62b0867f20321e1442285df09e1390608c93509447184462a8e410726288a556c69f04c60d7c84881211559329634f82ed05de3292848c31f25d5390635289690c2231548488e40a4ef25cc1c78988a1231a7c08e8313000e00841ac941704c642ac1a783531b2e4242932d0570049497e094923095ef0e3c1c38af6a4ab49545e35259a692282292bc393072e2c3292ac3891619491607e8352a487362c852522384b608d414251ff997220da66ec61119b947d65c09384a3d7134c55b51db848a41947b6c0ff02612aae0cf831515563db40f3892ea3b3146c89d51d78a6e43648eac5170a22104457746e182821b82779c6430c8a032a37dc6430df612648b04e7d9cfa36cc0b08ef2856347b415851c5863607841bf51b9a59e0d5a8d8c4c9156d4696083834c937315dc4dc5193860e0c24065418d816a0be40c6503d816a40f27d0c0b7018e080a714c57f019511967f5863088bf464c232846108be38a2232cfa108ca38b28c9ce2f1f6a118c7d14edba7da0ffa735ce6b1db5464665c8352a31b4e2c8bf4e3b9c7642728c3c285224a0a028c1c2850502011c8924b35a88e2ff2520c2ef1481251e33889468bff19c433a85fe802b005459a450d802a1432500c01514010ade00a82b6986f005461b49eb802a27aa41bc015106d17ae00a85ea9e2f005478b4f13802a3c4a6bcc0151af1284e00a8a129c2300547084ea3802a3a8a7acc0151eb135f600a8d7c931b00544c64d31802a34c247dc01511f52db600a8b6c963f005458f4929802a24a25f3c01517cd2e0600a8b80955f00545574ab7802a2ada5eec01517b901ae00a806a94b7005452d4aad802a2ab285ec0152179214e00a8852852f005414b4873802a21ca3dfc0150f7d1d7e00a875ea2fb0054a214ca7802a329a8afc0152881456600a91828e0f0054383514f802a4e728a4c015255d3e4600a8f90a22f00549f8510d802a4f3287ec015282143e600a9414a1eb00549a950f1802a4daa877c01527c543b600a91c483f300540fc4d8d802a363278ac0151e29093e00a824e9d03005474044b3802a12ca65cc01519712a5e00a8a96a1d300549ec4e91802a3a42873c0152321435600a90f8a1a3005491150c3802a439a85fc01522f942de00a91b8a16b00548ec50ad802a43ba855c0152169412600a9048a12b005487e5087802a43c2065c0150195133e00a84cea10b1714558507f862a0d943f050739fd645e2737c723162126e634c8e6f137141c604f82d09d1723549be8d3f01ea4c5a334c26315f10dce2d98435098a0fac74593270cd21dfc1b992f4a0df352481b8d2aa0cf16fc3208630a0bf0a8c9c788c0a0bb189c1c148bd802a22f41fa9220814f0124053504d86ca4152712ce2506f22a42712c449116e18b42df910c835746747128671089222dc0d58550806700544f5904d0065415e33b8feb802a3faa825c1110f8d40ae1239176a03719048694f6d824e400209dc13b1ed91f1e00a87c6a01f005411a8a970b8a30da804c0931ee5401614f809f200a0f4c1ee847aa00b00540818032a003005492e9193053e27aa7fdc3ed09d53c8600a81271e413fd600a8f730546230431686730e4621ca7c7c0fd02ad041e08381569e8b092c1694ed582822412749cd551b4e16446d14e758aba3ef270ec53908a537167a285e31fa134fe04f82d297a74f1473a4aab862a2aaa5bfc62b00492d062778e92874b0e9473e4b358cea27ac1548382957f0a8c8d083810ce60c6c0f386c522f12af62659014957319dc1bd93fc924f183467648ed8c52))) (q (q (ReplayFast.packedGroup 6 0x4d5a6f8c0751be11be637c862a80b302bc8a7401380b2004a48bc02f122d051607d81449eaf01ec8be4d3189a234c25f3c01b17cd071606e81c4917b47f445e4d87a7ae457a5e5c07b1f212c7e3498d869497483c58f47d5a7ae43d2127c24f0fa928661ca8a4a82b74fd40ad49579412255c0f98a1893f7014489147a19eae27ec5e547678f420e443b3498199ba505a4a9c98107260e1c4a9495592aa0e644b1498192aa0e344c04bcb9eae2f0253fd1d714fe0e2c5e551d787220e1c53449d593aa280c1cc8a7093ab0e441c989d493f327e45de838d140527e61c9838713f14726130830704fd45ae04b9272a15713442bb829523ae3f72848c5372089412e00e809d00a24c4280bc7232701404e11f87e1062e3d74891809d1e5f0b4c79782d09ebb41c469f8f2f860e0aca73fc4112381100e02884029ca70144200499587d20f9c4ca4e1f8d2e387a5c3c6770fae139c9b74b798992364408c8ab68d4b1a9453846e58dca2e1c1d0838716f1387e55793049ae3370c18a811923612ac62e08ab09a8b02ec7974cf9a3e2134455b4cdd86261a7c1ac826306a6054452a8a9699a312f423b4ccd862a2eea499c02f082224ca664c411104132b61d783ad875a42da64fd1db20a92f361b28e811799325621f8e4c8a1314247ae4c8fa6924e549bb4b9184ba2e42642c26117f34d746a293b2930700944c14bf1836a16b25ecc697186d2f36877802d0f8d25062e091c0924725048b58922978f2abc9794bbf86ca412a5c8c29f04492d7e31b8cf895974b2c1cb932c830f03f40c34ac38cda19c472649c3800e19b452884ce92fb270c4be83a1131129f659689768cff19fc6194a73892e1942362c1df0d8929ae1db820503d1299697c8b0e949f495c92c481d8346154a409c813103928c699a8a7c923b24742ad8cac8f871f0c56149d9946227641c88a0a94630e4c9994a2f87162f12511d0ab0fa9285669684d122ce4eca499c4d315ad208633a831915ad1f5619881271d011f260f381e30a2d1f1601281f783ee20845178a308f431e8453941d3891e074a304c31520aa182466490648f430e2c5df46a587162ef2304c31520aa45bc1be40c381861a944b487a10212001c308860917621f54906927b206616ec1f190131c821f143e48c948fab030c308860915960e4462e47cb824e3e123e1c38b17e11e860618bd90c12184406192848eef0fcc50a4749a66e0b32188c38f1721030e061889b0621030e30880c30e9204ac3ed47498c221e8a38ac3f1062e3902188c6110c1e030c62a838f16be04ac188418183021dda371c9331b4610a47d6467d8a3e1324968467b99a2156465b413b83c2162a061c0c3113604ea19bc025047b08f41c3839114d508f6540838b179904ee09d80c302cb091c451413b8c22293c95140c38212030c30786111966323c8f98baa8187030c308860f0d3a394c19b8c550da6184430781091756404c3e587a10e2a26fc64786a519ba14dc11e81f30aae165c21584310dc6059409d8ccc866f1844003867d023a4042061cac50c1e2994511869d0212001c3088c8f1756404c3e18749018631543ea8ccd15560c461c98e1e818704245d5867b000e2fcc18883a301860cdc31982530bee2f748084ac58c1e18446814a658c1e18447294a238c1e18448e449f7816a098454c498394ca0e445e34743958a0e2c5f9467d86ca0c5482a8235048a044455791f489e32abc2fb4109800e288c278869b021219f42dc912d255a0fe465c8677270e133a12ac0fd04a919f6511810926f619f444d8bd90486176c1fc92ad241a001c9188c848cfb13c4369867d14464dec3a1466987e248c20a6c5d126d50426278869b1446001c0a685b90cd245dc896927b270e091c4c1831f0cee04244fb931e930716e49e0414d94464dec0a642cba2aa4c7a0a6c4f10da619f4511898309e22fe41d583b11446481c0a682cb193e0b4404c929292d702dc18542cb829a288c2ed84f117f20eac1d8920713a20b2c1848d7085970b2c1a0414d944613c45fc83ab0762481c0a6867d026641c44b54d719cfe0b425fcca230cfa05342ea85db0ce6472c9c88bf8993f19f44b5414d89e21b4c0a649f787562fe20a6c67d144605344c1c2430e87260c5ec414d8cfa288c35287430a5a17545ae814d096a288c2ed9293008e1fc20a6ca2309e219f42ea8bd906be1a6c9a9814d2122499c12f83ab240e27da33eca230b6e13c434d87430cf932669e391150c8e114a645cc0b0261321e2db908f079e4c521a0c28906820a0a642c38f072e18445074a678aee489252ec4d5268d27de4b5907113ed260e3048a668d4f0fc452e44f1930613c4511937b0d4e2f6630893c4930718444c14a158bb6045c9c749838c124a142788a230d4f16dc64292ad257113c63088a2326f6288c3a184f1278a1a7c2db867d84c6423c9b692b889e3184451184f10b7249ec33e83950c122b2a33eca23225a16e43a1869f04c6423c1e792b889e3288c35384f1071e19f462e44f18d4e1d0c64a8c9f19324adc64390170f86030c278839b1916308c1c9839f142a35c45ec46a78d4e057c3a18a230d3e16dc13193d11136423c250939b063607da353c9830d4d4f2e4f5854c93071d0c51180070d3e16dc13193d1211e4d8c9ae84a101960bbc9e5939b0636260a9e5c69f04c6) (ReplayFast.packedGroup 6 0x35449ca93d892ab04c408180ff152200bc29785370d264e0479493270a3240d497a80450db1208618a8e81130e34b23a7c955103a42241228235096a4f8c82088210e9e4d4420c80ff1daf091c1228d272082091c41787c101823b5c3578f6b0cf520868448245103a25549f18821208208d434993e51d024d4426a80ff1e524c9c68053e3a1122554122881d046a14bc34993e327ca3a049a8938109aa03fc4e88f29925e031c7068f28a7cf204c3018818a64f105c9238aef01924c9a9f2c2450e9d4f8e196820a9043082c07e86750cde19cc18a8e8102b220841eb88ec92ab08148448247103a091411a8d27096a255429b89691aa24b449cac2470f8209e41378a9f27c535466a88e81270135462698ff312d1255629b820b1d0235445f9495192a225526b8cf95084a3e5a40ed089046a091472085c5005e133c6b889d1062a19dc40e87c101660304019915c903b00bc26793e508a22074019858b232a127c2518c2127294f96017820522ba03144fa931d133a1a44109499d805e056429a88f51ff626729f1c53527b726bc5e98b97172a182c5c741a7805e069a9ecc3b70a6a4d2647a8721218935c68448235048a39042e284cf048e274418a8d710cee1a4c4b4531d818a02cc185515d835224ba85cd0d921720dfa87ec1f1131543162c187611fb1422682a89d085af106c86282d684c33bcc1308f4e9d6b4d248c349c79382271c30089ca9a5b19cc66a8e80815b286c05693508cf719ec48a4ce78556221a0d3c451034d07460e88eb49987160c6614cdf845620da66dc5c525f2414c3294cd5888e18ba669ccd319d92d7e31a8b5e99a7337c3008ce6998b42242a74c85970243f434e9381190a250a661ca331f7932ee48a8fbc9947113c8ae4c939a5a4c746c6491d99a6480c64b467b992624743008ca30cf5247648e8cd50ab232ea649cc930c023312649c91d19d110fe21f83e09467324c5198cdb0ab2330a927d24f07c132be6578ad4a3cf32fc67691e719ad4f368a08514a78b08e47904ff3805e1a747f953c1958e0e2c5fa52d1a5a22fca41cd0b110714ece223911499a301ec04080af017a33423d8c4c50f614d4e602841726a6144a9cdd39b0a314e560c093950fe14e761fd8180a73705bc28752d1a5a2100239ad06115ae00bc39a4ad395a600bc22c539589d24dd271dc5d5114638ea9c8cfd3085a3f1a9c7c3cf20b54e062df91f4a6ef1a742df936d8a0217ea9b5c4b507f62fca9b4caef248e467a0c7c18f1a3d4d5e2df801e9c7719c433585bb22fa38ec6805353818e42729a4c2eb0511379609583fa988737946218e00a66f12d4827849308f6025425e4dbf87d242025f9cdbf085610bc6e8433997e6340c4df8bab067232ca99ad1cd0c5d4cce25a8e62933b160c2548761200512a64ce89bb0952266216bd04f05ad4cb682791d1233d4c7622580ca9d834c746bb4e23939618344e0499d894e12b44ce4dc78102111c5e64d4f8cda0f82693c4010e9f00bc09846ed93ea381c85e91608c6318c42f085e31f6518c679b85df1e810986779826122c2113406544658972125c85e80bd08c90b5e8e8863081a71bb47118ec11a9e371c6938d991a6e375406982d70e9d3b062138fae9c473e2c6e88e8d1fe23b0480182d71c461d3a597cc7718fe32745978ceca63b3cdc2138f3a910f221c315530585ea0aaa981d2f92072221c2e29052a5f318ac31680811fd536fe7f384311b7d322e0288c8a9ea717b48a04df9806210526c0c0cf01ae37e2376cd811e96109c7a9430581b20c143768066a5a30f3c3f852cb805e007409852b7862a4e640288f6ca547370c18a8c36a527124c69e5279882a20ba939c3130d3e4c723e1c6070c1a1f0a92cc49f1d713d8613693149cc73d84218842b1b3923a6474860d196a333c2b08d0491d332fc66b85611a251b6636c88e91cc6368a92bc3f3096924862778fb2922b248448a51b58ce60f828a6d14d1f4933be512838d17e932be1c58c00926f129c63f4915995e33bc2b08914924324dc490891491d323a420f8d9c84170cc4027820aa29b36942118fae9ec3368c2178fa29cd313a48da4d1ba36a092c4fd465b9cf239cc32d8e6897e3456465c922690a347648a68f610ad2346c4288bf0a4ab392c5578ca6a44b34fc838922385d2219a907c2951fba11140ce9350a40f34fc90b88d51902085403f805307a20a5c8769167260547ce1c489e8a27714b479e4a638a3e44ea517ca2f070e298a826c24720992f662db8bd8a3e302d443d51db823e3c3c7088321053e39be737838294f3226c9ed4a2f945e29e28ebc391071e2582593c38f164d469e0f68a0e9fe7104429b8ad6870b469c0948117070a45626a0c8d51e2a320250ccff314322b72525c115024e292a53dca7b0261297e1f484e09497350452546a58d4a0e1c1c88a5e9c53160471447cba41e1f2a7f9c38f1fe50bae175826895cb024c0654963872a258a4a8c39307222542188c31115c9287e16682d320164da22ded1a7070a16f2507ca0f03e6287a4dad20f255a4834720495792ae26d493c8c44a38b10641ec84ea8f8b1f144e74bbf862a2efa8bec5b724a932961758ca4a2bf0ea48e2514f86b2488a800c91b20012c0628d8b008e0b033c3824be780522f9a87ac4e72739168607985a09b0b00bc6c24f918b76)) (q (ReplayFast.packedGroup 6 0x42c40aa80b3157502b60568ac511d102b647486110c1e2eac7b88c5480230044056904d20fe1e8c30689d68d1312d4327c64f1fce10947ef45858d261df2130c45107c102b64e887e10ce649ec4e887e10cde261435789d10fc202b44ea8010815b0984008812113a226741da8bcd0fc20c5c11f89850daa02b459e83b72082385c0bd817f02de161416682d1050a07a46e5840f090a34d43714261802204844e8899d076a2f343f08317047e261436a80ad167a04948b5866f0ce60c3433a83b71b8e3354610829d04c227e468f900d09464e6c4df8f9910321b9440985b10c0224547a888970d110986820826102f605bc2c281e8933b00444e8823f0fc20c5c090899d12a20acc05a80c5019249a494d499d802204844e8823f12a21f8433a866f0ce604944c283b5179a26744ec86ae93f319cc33a8625228a194a4ecc7e113ab0c5c11f89bf82fe0baa4ced0411bbe05fc1fd8285249e413c80f8628930b030c4aaccef0c1a40424a9cbfb070e317a4a8d43905991c56296858314663f621f3c3e70e2a32423b8c5690ee11196232939c920b17048308c9485d70a241758284815b02b450d802721dd223631793050c511c561f283e918f50f9e1f383e918e116667e984251f9d06a633d8fbc834f275c3d1860113b101a6515839318d1018e64e8ced197e207c6894011834e1f0405980690022448c11f8598802300440d390590f8203bc0d485ad016e2a7c03480b3015e03b4031824704de1b5484e93da80c70cc482a81190cea19bc38a8e8109d63fec031895515ae16320d4c1a70f8201a40d49123047e069c3e080b300d206a42cc4879884a10847e2459993a20c547b6892e8353069c3e080ef153e1d4403480b3016a02bc07690590022146c2938a210b320c5482a892f06fa1f8411a82471c82046427284e903520ab445e85c5201e114435187e387c2450c3f18950900b201471147e38fc6275448288770c1a3a5c62b81ed144921de5db8141197d1f8e307861118f22eac76a8cb28b33069c3e0875101da274411f82d2834f004436a81a7062a42e482a8245048e370c00885990fc604c49658e5301fe24bc1bf80c71c1a07642d68879082a45323f1c1a70232370c82a8235062a00442cc8245099e13ac72083cf1ff6091c3f893f522ba167c8c64599834e0c5482a8245046a1f846e18599026214cc07f9065125e4e04062931d042516660d384e900221f8c2cc8e628fc713a428d87e30b4a1b623f1c1191b86415411a8e41062a1f841eb914122fe1a8c2f9915d263a0a1a0d3c1a7076a27420d3c3b700221f8c0d389d11a361b5443b8f9890f34f4c82285170f8e3c6489e46a99f8e10bc6d941a78fc600444e885a900221b5411f89fb1a3600441db85a5034e1aa443bc8190f2e182c80841a7834e14ca40ec7971a0e3e72402c6110c1e26fa3f1c9d10fc208fc33a8317025a39043f184eb1ff6018c4028fa11af60b4c89487f0900b27443f187e10cea19bc09684eb00c6340454788f512a51f8e00885a90fc51fae4c8838713091f8e293851b151e0edc06187970d530b744a941039fa636cc2138fce81a74fd425c80c905561192008c20501a602bc6e18d450f82004440280bd017208142c4810305ba21648fb887910ee2232081c7eb071a1f8a069c6a9047e040c89180490fc20c543a780d3202612d44fd899d0db22bbc40e499d8fc20c5418b823f239227e2081c6a90fc208fc33a83150e9e0c5c0698205025a390408187151ff625544ce9041143e0c1ca1b89f985660b424cec6751ff612d418b8eb5035a26724aad38b1dc506b63378cc882071aa43f083171c8208fc18a874f076e13a436b851d035a1b641eb8ee30b06040c3b087211faa3f242168db4820739a427486d70a3a1f8418a82050632056436c83d71dc6160c08141ad8fc208fc33a874f0ce606b4144481d88be27e2354c0d30d52274418a8c9e8d53034c4e8831520aa182411a8247048a046472080c50192133c8ae86a91ff622fc8c688530b161a4c36b46a9903a48fc35486d6903b45fc2c5851d0dad1c5633a871509d51bb605a8268887f03244b541ad896a4a4c21f8d3c82070edc42c82dd122a183440c40d381a61f8411f86750cde0c6418a874f0206448c4fd801d00920b44169829d061206b44aa820511ea1c841db866f0cea1bb440e8ad70db2431469184b4903b106460293d28ddb1bb440e4955a13a27d48e9481da72236ca0d6c52f035a4ccc40e8955207e44f428c495588ee2bbc36c481d8dda11f20d6d09d13ea14bc0d3c5030db1040e06987e1062a19d418b8e41034e08fc337874f076e0c643398205020606b40ac93488e9f1f043a8851181da0b4a0d6cd0107ae10342088d1e8207034c3f08319062a19d418b812d1c82069c0d6823f0dae14740ac8583230e29ac08187870511040e18b83070612098413440d3a11209143a78821103a04c408180ff152200bc1058247046a349c10289550a224104696892f05ee02cc0638e0d13ea4c748508045082e23d40694d2da082091409880ff020600bc10283b7264e34b476b926d269134b63498d008a23422411a8247048a2074693874f1042082c4aa813101fe040c0178d2d125e02cc0638e0d13ea428402284770a2249e2696c81d211208d412382450e9e20841058131020603fc548820512d2) (q (ReplayFast.packedGroup 6 0x3f12008c01120aa018403182470daa25a2008c0630daa0184008864b01860edc40e401180c61b540088331048e01844b4401180220cb408e801100c219cc1158a23003a029618b82eb230e1bb43e0406180c6004405f86d5035a0c5409590550fc204748bd8a8f159201840618609016a14cc022853f11ea2702030c011035a370c5118063062a4154122811d0fc202fc23280ad184212ec56485f904de2a3c2c781b1014a0182056c1ad20aa0c548bd8011023a370c511812b00c61b5405f8f530c1602b2030c37f03720182052ca9f1526029497140ad8c6614cc19b8a9f215e0114056933a88cb00440d68dc31446182c82a831522f6047409580630daa02fc1cd8533066e30841fd8465097718848b04465a792244219bc53306fe06d40cb8a8f0c8616342d6926d11ea20120d6c0630daa00440618797025602fc08e81ac86330e2c1c88bce835b0edc2998f9880c3366c7708e6d00c2389a0d4c651066d02fe00880bf1b860c5482a8a23048a04548f540bf80c6004409586d503521f84198811d22f608d4122811519f208745119053017e01ec05780bb037a0c2c18c8a990e7a06b218cc0bb017202bc03f869d107219c456185fb241609bc232421d8056104464241ad8c2e030c19b41a98022047400881a9000e288a0d4c01100c61a7433a8319128610440d68d9705f22fe410e902b0351087600e802b1042111c2d28c80835300740d684110cea1a7409585a5273a166c381821d0a31018e00880631b86288c18a87e1004a182c82a82470e9e1d9c25d860b0b0606a2305c19f09ae11442a944bb8e9e004403183150ece1f840128dc314461a9461085830c162a7c3a191350976142465d460b8022018c18a811d02561d9c82087e1004a370c51186a51842415412390b906fe06d430583d90bde4dac13c93da8c1741042fc826f04d623d44d78991131e182c4c447678e9e004408e812b0a5d1d3e03183150022370c51187e1004a171438a9055048e1a944a189688e870324987471589a64d52352c01100c6370c51183150fc200942e29055048a08d408e812b0dae1c542c287c10d491c5682091f50a5d0cde03f83b7128a20a4444894f12921e5c46f40638022018c3be422d870e304a09dcc0723c5018e09d822d1842004401885cf00c60cdc1db823d1f390cde008813b045a308406187971f1a00c42e78063066d173e11f8f5c866f20644098601066d018e09d8943045a059400880c3076e173c3cb80630c420f3c9be8caf0c1a4f02031c5f9090a0cc408e826b0a6a04ac7c08fdb0cb2018a2e7c5c1257a18841e7933708e908b62e7822d07b60f3c4218011025600c49f3874f076e1c543e187428e2b12d4306860318fa31bc67284a71f89173e11683cf002204ac1db8411096a030c38a852d0b9d08f611e8a7f0c6a28c22e7c797165e3f4a1efc2270b9d08c62f085df1e8508b61db8011111a030c09d823107aa0f7c3b3812b1f1a04743cb8d0704591d9e0088de504610f7e95e86d684630f7c4468011025608c43f08331044e091c2e742318cea46d2116c5371fb50016116800504610f7e09d83df0ece4af47c683d110f11d3e11f811d0e9e0baa43cc4b5076e4f9c43c476780220f441ef888d0276030c3cb83b7096a1d9c6838fd11fae107c7e5488d8276171431484b500220f44095845108660604446823f023a1d3a446c4b5111a0edc4a0887990f23f0c2158fcc9283206437287e507d20e2c1c88bd1145e29dc5e1490598d2225e1c38c008ecf04ac2fa88430d3a14b43b3413b802204ec3beca2307c304749e7413b87c20044250813b0efa192c32882ef023a27da3bec3db0c42128468f871582561044820811d0a5d04ee00883e102560f6431083b70efa030c3258797082204ec38a477d87c20f3c3be888d848e21fa3bec011023a0f84018873d07b200748c38969065a450a310c08107ae288a1f0c62107c2004436b8f8d0efa192c348812b111a0144200801107c2188436b877d0c961a444469041025600bc1e983d51c9a032408e8bf90a5d2236325934f08ea288c24b85c11c991df67c6877d00a204ac20087a3806200bc1ea888d047e35047038d3e8efb4d3c9be86dd944617144c38cd48c430f8400880811446111c222864b0dae1a44482413b8a9a154c251813a87c3004408e83e0873b2fbc627839d174d0f8636e8f8d0c4200446f293cf144600c4017801d07c2410435786231a9d0f8609583e1128214ba2c2c0b5016e194a1f0c64b025614bc1f08331046a091408a86230456161451146238c963fac31180bb19b50f8633a867307c11b76008811d0db91d9e25a8de50c9d0f861f0822b14451b7600886dd025612d432787f107f61f04123917726c51b7687980108d4b2904329896b04251a2613786e28c43004408e86210022020451184b5047e1d3c1e881808c4300440408a2307a204ac310852f0d11173e4c1876714fe173c35243a387461b72310c62100220204511877d247e04ac3d1869d0a6e1274329864b018a114484e90cf0a2d1e8e1e885848efb00440408a230efa0f44344477d8c421df40088081144612743d186530c96031422890ce8f4719bc0408a23093a393422890cf25ea0cb498e87c105111df6008812b0efa14ba1d1ca4907462dec5e0477d8cde00440408a2307ba0074017851921b2) (ReplayFast.packedGroup 6 0x58e46f86810f061dec38b879d02c610f45cd491d904a198437680c306ce0cbc3e588979072225c8e147cba2ee1f2c01248df8c02325a30fcc9118f632d467e8cf7199e10d442085b50efe1de43d6874b0c3e2c2c81048258cc20cbc1b380c3104a1f2c2f488df120919861b383650cc225a44da9375206523c61508950907320e463448e98bd218044a948df90720e1c3008bfa917b030c1c6489787222b343008ac690ef030c1cc466181861982421c32b170d20e662b860118bd0a3e147880e904b0d9c30b482184e20b4a3d1c2a1024e3c8461084470f464df240ed351170203f42894805a34206e44bc457d8afa40723f9d43b009225e23f1c7d70fe51f667f0834e86b704441ad426193d609821adc12106260d6c49f8d4504b63fac41b47c3a602496c2a747bda5f201fc7f588f126a11e5605c8d450456055c933477da282508a3a7c1ad05110b2e34d8a95277e0eac84282ca8e7b1f34907472f8946347a36ec3e10db91c7e34c8a668ddb0d64373c6d301a51aa62e286970c8245042fa40158d96067c00a86768d4b09b457c439d873a1c7c3ca4681a40613841f58c748cc30d9c1cc42239cde088c321d39916220314156872287331bb41c883988c43182c3b486810e7a1a92305c9910e7a2a0a069c01106ce030c0698c69112e190c00883670c42030c0698c691a262edc6878d071a124ba42da87d90f52470c559860a81a71984069824700220d9c37387cb0c2d198606986e70256198431080c300220d9c32186a91a1a3444650839115b2182c1458fff2332292a354c621018600441b386e70c86341c0698247024e370c08a915902560c542ec86a90c162aac397818505163c847a287d7037219e41bf839b0d6e1f643bd87a9149624747ff8c9a8d5300441b386430c0e1aa2373c66100220d9c32186070dcd1cbe14f860a8dcf030c1c98a268d53030c8e34661818600441b386430c0e317a321c16501a5188681580d28c2f030c18c460b847e0c5480b8307059917ce632838717fd17a65fa838718ad16662e18b90896345bc80b438d89620e1c1c68a10896327fc1c98bce88ef03d430543d99b860f6479041e983d225021ecc5bf11bd0e6650883991505034e008836701a625a219cc4e90c2d087657790c10c5106a6064826881a7190c008836506ce034c13e827b04ea06a410e80c30ea2010c397812b00de02bc9b18bdd0bf22b8c8b8900d0a6611dc2848c7f0cc2327210ec75100864164195872f0256045403781bd0f8616b410e8de517ce48f423c421da126193c91c916122860f64573850709b506a6008836706ca190c069827d04f609d40d4875100860cac03780af016a02cc05b8a9f26c60b4c2fc80c312aa24bc1be8f6d055a2de46fc41a98ea20b4c3a8804320b20cac397806f015e02cc54f89d1213a16fc678892f23ea3db458880ff1c822af401988bd08a2155c0d4882109d217e4319821d0b3225244028ea11e0a18343a7421d8dce2b120d4ce410b7e1f8a069c1a9047e034c321884300220d941b3832b0256049c08a8e5307f64034018802b07a6170469f9071013e35048fa8271060e16ac0de84b10b4a167c25985f924de46740cb933b067223a20d4c0d3108600441b28367065e0cac0958127022a394c5f3900d043a14cc06181a9076e1e5c65441a98efa00441b28367108604ac093811506560cbc0698be71ca6087429983d3201a0fec61092d10bd22092069c0d3047e210c095864300220d941b3832b024e06a406185f3076e001c3cb8bdd0c4220e43de849323ea0974112926f15c517ce42180110c86034c0d48127065608fc095836506ce370c5558bdd17223c848fa85330f7a2444249906122824df42f993f5128106a6195823f02560d941b385bf223e1ef42d2891103523c848a083d70bda18a20d4c5bf04ba3cc2069c84301a6030c095801106ca0d9c1958127022a1df41db81a90f2e188441c86a909ee2ada3bec84300220d9c3be47b581ea44d43da830a8efb030c29fc53f154d034e0088367108604ac1b2832b12d6034c299887712220f641eb881c81a70454093832b065e16fc095869d0cee134c3be898304ba3c84057920b01a5260e1418dcf15c51df62df832b0d3a19dc2698dc30efa09748a4496b80220cac1b38843025616fc1b287bc929f413c8b0494998ae2eb41d08d049283464c141493b84ba0a0a46fc25d19e1223618a8dc30b7e08fc473917905460c243918ef290c30b4c138886090f330941c38bda90ef14cc8128910908700441b3860f81864e8c3068068867318443078338907314cc35448258506373c2fc4821a09e20768a191608f7b2fcc0c085010a651df66e1832b065e0d941b382830efa0bbc3e1891117e61ef46e782a30e451f0e9bb85328efb16fc5a99179087d1d9e43b89ca8e9f07b4634473d988624ec15f8e6a8e070f4431446ed93ba0e4c54146a593820fa44d2464380220d9c36b4623965e0f9c7f3431986322092310c6211b5610a47e14621885e10846d64617a596394a0ebc1d7223902fe2e380be8c1745941854609a47e4d422c6d0d918723c020d4c0c3017602f40d444bb9f32169c16e44658b7e3b6499a4337a0ea43fa198d31708f508b6863926d08f906b69d2830b01ea11f205fcfeb0c4601fc97c40ad845a2f52031c91b13d6153a030c42f0862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1834742897a824b00840028697199902b606180050042370c18a80d3025a046470f82350b320e62010c005004202b41b386d51bbe4104368851d01a60c4c131934b06ba082c9e78cdc815b0014010869d015a0d641898263069e058c09287cd1a89058e00280ad062600841ac8a550186058c1148a2282c702b41ac8313000a098c9a581af0042054c34e834f127e24d4061812500fe02040578d45101e20a444488b30ffe2404833820303da062c8fc8944824b26040024111825a46c2056c163015a001401080c30c2e1f8433a83b30dce22f41148ff3144502b60698005004202b426887cd0da60cac55893a71c8242aa056c0d3000a008434e80c30dce0cac55881110c2e226c1c680ad17763d24311411181a6008400280c309920464096812b274e0a3c70f40ad81a600141ef906e8043001401083670d22410436880d30626098c9a580fd02de4292010c005015a008406983130d3e098c9a5834f03c635141dd80c905f604442ff8aac82230c4c9a5869f0249008600286970042044405680c3076622f41f08a23006200bc00e84d70c2e08fc44d8165244a24720b2c6410f7900860108163823a22f2010c0ad000a008406983130d3e058a092c125069d00860618661076604440568005018622f41148a2302ca0c6444d9013004217a20b2c005018640ac3208c210c45058e131834f269604960f1927282230d6c37340ad800a030c1ac80d30d2e22f408881650dda17a409588790c2e08fc69f907107be4894138828b0be6130433885f70b6618cc7be861a804321e405683eb2672137483d802082231bb445e800506ca030c30b889b0256188a010c7eb00420e1c5f28be917da20545c14021972e304c61a8bcf18823194612868d06e500460268f2e800b00141b381110daa04941f08a2300220c5438a8b4d0f290046002836702221a4c09286d50022008449a86dd048e3e341ae83e114460474189801d02561f645dd91410c9608f490a4125800a04443498367045a370c18a9055046a09145c08021024a2efc292877c824b001411681110d260c546e1836720aa08d41228b810cee04945a68f8d002229ec7b683830d5e189c19c88aa824b00141b381110daa004428e84c902323fec40487c6822300141b38021022204ac08e88de822300141b38f8d0022008449a83130d2a0494110812102221abc0bf8bbb229e058a110c021024a095c1108004824b001434a8313126a0d9c0088119025a0494852825b0d5e13a40b142578daa0012123c6d1000908b64128020844314bc1084021800a1b44069400581860ed46e18315000a24d49bd9417046a09141168837044200847f5853e845b0ed40029417048a0d649bd8935062a370c00880c304420474095802114460b2c29f8feb1842111c36b8d1f0946125c299921d037616b2110c0c3000a24d41cc40a5854639ba002c96901a60ed40088247209a0b5c36985371c760ed412380d30da61f2c81583b5048e41548268315002242e406986d305ae14dc2e580c3064e2fdc96582f7083208b48b58005014a0b4c04e8f6d1b0e3d7c363854e800b00144c88b97186a3134612822118810016737829b05160ad410285372172117421e933909be1dfc3c187ad0eaa173c72f8ec91d9e1d9c00282570e56027402186f71c021ee46b042579eda01bc1bf839b075e42dc23f83c51ac23a6c06c8a29039201d47ff82568b9f3a140f88fff12b510f61c98a16845b413410282d701862fdc12390550a6e0c549cc843d256e3db4052822d105e012423d860b088212f405a82ad1c121da21dac0c3076a198406945bd93d611142a9854d185206e48ca8478876b22f400880c30b7a185c11f85cf076a006c4828f8511d116f645e80110da6185c1efc3e1047e1e8c83843b3825622f216bc2470b79069e91f847a830b032c71483b325f5058e455934f0c11029613e818520661fc4338846d11ee1532008c163034e02946e1831520aa04ac51187e1023a08d412282d707be004446f86d526811e562e2802487bf1b4416bc0a5062a058c3f090550186091c44b40a582c6029400881a7282e1e5449a937b02561b5416b83de8fb309bc3ec806e91bf1a5436a8a4290734c045c581bc8f2b058c052801106b724d430b42d7834e058c16b8839014a00441ad8313282e049c08a823519be4f3c7f540a5834e058c3ca823f0fc20474093816301491e5636886168c470fec25a85370c45198649a831885af069c0b186611072237c008893526f60474a0b8127022a08d43ca8feb07f612d429782d70c9d237e46f88390cc2030c48ec6d10d95237e41c81a702c6030c7c6811d0a6a241425a8c771f6d20e60b180c30da6004449a86d50631198609581a78cc2058c82a83150fc2091c0d3466182c619840088825926a2742402c66b0cda3da43e1471784b6097c673426184c24d42365c3fb0a5a12d4311468199320f4488a46618da222f2052c3130149058e1ac836706ca034c0b18699123a08fc4128dc3062a42e4330812702561b4c3408f21170214dc9e64681853e0e0c0dc82d08c3f4c8450a422384464f5421ecbf70c85058e1ac80d306ca0d9c0618661065e0cac0958127104a370c37687cb123a201421e89c71072334c0f98162887b1b2c0cf838327be0a7c61b416399a6271c30f816318fe335c687843523cd) (ReplayFast.packedGroup 6 0x16222dec09f26fa16f40de8907247d21f69069351049a439a41ac671250e133a334c55b12d915c63348243113615c4797809d22b220d49a846698cd216e47c1928923fd1ee635087b88fb31f6494e8afe90f317cc46a47cb8c8a1f2a20ec41d1fde2a7423a46dd89a21b7243bc5b9110d1b762dc86dc90b727a41f1912c90a316e4406483f8aba20a241ccb5d153a174a414c59310fa4b023afd2b10fbd15c600c802f02a213542b8875e904b2c340f9897290471a5436f88a30b6e098c8478d8b079e4b321fbc3ef07ee32e240ac63919fd203e8b293028c431a7c31047ff88a216642bd47eb9e9a4a5a3f1c8d519020f8c2198a768fc31b5405e80bb0172020403e85250da21dac09e8edc86630cc425a43a7a79e4412165c31b22ea0eac8d083a70f8e0b2c18490088fb30e1c1c48b148f971a541319041069a2e4c45090eb0bee140c9ae81568f8f17140cd8feb142602644bc47bf84c6001439790cb27d60a123dcc31f267d1e8e0a981db11fe46b23cacd8b26a11dfe91f84588efb1a7c2ff82630a6a0d6c392872f26a106de0db82ce8cd30c743344769972620fa3b3d15519891d5634a874d8ce219d492141e5a2aa079432442618252045c7f582608c8b1a5413185bf0bee1914921831b0cea48ec25080052572413c00e893111da44848c382c3058e011441c80b323491cce1ad925e8e5f0c7c07e86268e4b0064a0e867521491be64f68aff072e27fa1c5c6f9148a0e2c57f46f9872a29b2376d04f1afe11ea373c5c510b51b7622488ec8d9731a41c78b728d53161489746a598ee24dc676468da3da25421d5c31b075645d2334c2331e8d19868ce880d116e2a4406081e11401195629490408c93132c66246478a520842321d19d08921662313c2632695188e02782508c434d2c07e90a48c3f0c6c92a4617a56627a2305d2f90c5e12743df4609854215ea2b8cea30ae1008e14f80228ae30eec92d80c71e1501ae13186a10a46053c63391bd2046144c3ac85711d7a01aa2ffc02d063a096c8524401808e10022f9c09f262606f22f4c2a120e1173e68e847c8b83066c1c145998e5e18a2223c44726a11606087811b26a115ee8b380328a7f132c29f41118b7e044229fc57b26cd074686c8512839b14cc03740e181c2074472840e18392073473b40d981c203646d14537a6ba21cc9638c808a6703bc8494531984218ac154935082233bcc315862900120442260c4c121d9137e1bf832308d1039e15180e707be0d741918a1288870a8c4bc809d012e0d7403d93e10faa1c8c65680ad088618b2073c2a311ce25e41ae807b013a4f843ea874301cd13764e786330c72434c56544db872e0e3c4f944cd8546405a260c2a90fa910f631990d287c31124460905f0ce206aa1efc2a321a6191480b43d98726277a1b9c32106e504b60968f2e878b158439243b58b7e329a1d9c99b07ca268a1d6d41d15f613aa1ccc02b19250dce2e38cf086cf146c428432b8b860caa1b2c02f14b9003e19a800e845b170c116435d8b8a33521adc4cd1ff50d666e18aaa831b0bbc0c642e7800a43220e9c2e703a50cae1908b90863301fc8024033923600ca0d5ce2503550b8e06489e685af1a146b7400f85c6003a073c0e71ead0b2e15191790e463bcc44342a7a3fa132c653428f9e2a4f2a12bc0050f8904b6024812c84530ee4114424781b61952122cfa10ade16b424b8efa847f03243a6423d89920fc49a3823587f20fc45f8422d863a354a111c4c9283a088a114cd910992146c111c931268e04ba0f2c1e51e01088600281f684174a1c334420385461be20d6d0df2255062ea1d804d12f10596002910482c73bcc3de412d92a249a405a82b2824f46e41bf412581264b72090d23f26f904764d88435133d045657792470c59044622180ca81a7304c6328435188102b632486470195017e36187bc80431a6414a85770c3d005625a8fb6800b030c00280211b860c5400a893506b21a7c131934b282e03f466e90a5023a05bc8208398802b034c36880d3015a008418a8dc3000a00545588111022a017c11f85991e41017e0028021062a034c05680151562044408a812107b2017a090c0211b86288c18a8005152e1a94411411181a602b400a8fdd01a602b400a8021062a134498c8577000a370c86c81a50da604448484115800a008418a80d3015a00545588dc3018642e408a823f111a166472086d3024242442c08b110d8e0dfa090c59915621a5c8a48c8b0092226c9888622822b008418a8e6f000a2ac405686971b86030c111902b0b7e4d5c369864105520a9c8a48c8b1ede091402493250a02081431181ad0c4102b6002869700420c546e1907f177e047409080310b821aa49518642802b0014069869700420c546e180ad17ba049c08a8015186e08d42cc805e822b008400280d30d2e0c546e180ad17ba19dc08a812b01861f8c26d923f024a226c9be86d30d950496092805f0041049601083150d520012056c0d3015a001434b812d0da621dc092802102ca226c18a823f01862fdc96586cb02c645ac0248f6d1b0e259c1d64125800a226c34b812d024905961d7873282c71b2c23d82d308fa110469e412d80420c546e18005025a04645e340ad800a034c34b8021062a030c05692cb17ee411c33b85b70b7e190c11f86e7024a14c410285b72746)) (q (ReplayFast.packedGroup 6 0x37407a8f2d05b603bc6bb80e91c1600dc03980f31d96033424781c724261c440e1c0ef01e602dc059815f22323362047c6eb0dea1ba406e8f3501ea3cb416d80ef1aee01540748e0b006e01cc0798ecb019a0cb40e286fd1e66070c7328105011e118c79c85490fee06bc0d8870506f23c9a047c08f011a0ae40d891dd1e4d0cb605980b5015e12342448f371e7248e4426854909664bd457c8aee8383302c6bc40dd9e7a18b479b848d01ea3cb416d80ef1aee03a4705803700e603cc06680b301ba0704388815f1f1e33620e0c0f31d96071c0e081c31e7e3a7c732816f191103760798ecb01ba071c0e18f3f09fe399206ec62d1e6e123407a8f2d05b603bc6bb805501d2382c01b807301e63b2c06680b3015e1bfc37e86f50e761c440af8cd90c12037427c850502a23c34274905110a60cb48e5462d81ea3cb416d80ef1aee03a4705803700e603cc76580cd1c7e3cf488885031e7e336424781c70e21182684e8cd883ff027c9108609089220347ba862d0ce219cc335829d152207fc42982d290fb067c15189048c13067426c8a908afb01442ec45378bee17ec250926e89330b4c16680990c110bbe24c82ef0a6d126669f8d6d242d0fbe7c892cd21cd05660ac895c83df07bc87e4355800a4b22100ccb906a907fe64090950a9907ee0fd8fed00fa03fc12190e683f72d2c10081fb03fe2024087887c854b090c797420187de16ec93f41fb854a07ec018802f003a16ac6a041fb854a16ac04f8479054a4a0c6f181fb0932080403785a90fe107ee10081fb1caa168c8b39001049a4a6a152c809180e244448e82a508b60834941920d10fa27ac0ce91670afa1b1c68b8209020247c490b42a5813e00c4017801d07de35041528330923b1b5c60389111f222472488cc8101e6244248ec80910fa301c22d8c0709b2459c0fe85a103b6040434988d51a2e19dc2e88d3e922312f464042039632080a483d1650e91241655f925c92034dc40028b6891ff11b4441910927de48f2474cfc1124239e245ed11f1de522ce32582f92016221a3e8c55d0fa121fe1c7800513d11fae01b80cf0fd521b61e584630fd72e8c550808c8f9713a48e5477d803650221a4cd2f069235da06dc0d701b639723b4c5390b051c8e2cc854c87c31fac9c643df8a4a14d2101c5b925120f84151917911824ecc3ea93e12866468439183df202a0ed20c5c5b916320a8c43f8203116e062a3aac4c90a3a1a4c3a7d3ad07e24d4c68043ab8b6e1a447b042fb87560bea396c5bf129e4af232ac36b0ca91c9690c8b8883673dec7cc8f651c623ba40d98eb2849b093411d9350860319dc828810b052d037606e82bf0db607b418041f1837a03fc9f541ef82be25640f881ef188d056650781ef234e312a029c50302b1004602980108c3f04f430f42af804a0aba364cda11b4e14ec6a1467b97e644f44884251809e09421a8c351084210bc6ad4251842a00141284645a34219cc46045eba22a0b8c8e645cf89920fc41fc85ea85f70f842dc8f5505464a241ae87d527c20bec8d08723099a405436445bd966a105229ac6930d5d114e1bb9162881f301c2c292990ca50f9e14e82d080c301846d8842b1b550d4677b84291ab109fe21884251b5909868d9837e84b748fc229420d980e43fa0f2c41b083202dc43640a5891e12347d84015821202940f286d10a6a00543be872f184e4bf49f5914d204a474a0f2c74f014b0294199825b04c2177434f90410bfe3cf4661874d0e5e18846ba831b0362079461381352196119c7d280351e3a38c41f3845d041a4fac6d2420d841a033c60b872c83cb50740f2937284c325a412d80a50d2a1d542ff827f0266098419cc75127d641645b7426184c21a542ff88e904ff1a5439284eb04fe1ccc08b90a50636079419c875120b21f040de80b322c507960f2828f211a0d3219cc4b5117909fe498812f1972491212dc0a50a6a1a5412d86450f96188433985671e9e4c54207940c84b7029429a86950a5e09fc19c8043022e01bc85280b501660c6c12d433984fe14d434a80a51b6e010c498919084ff029429a875504c2347413f8287050a0c2416483310dc509fe34a85ff0c4609fc98e87691f1e4f0c86d426196ba106c9c180c9018e096e1dd8768814b098c4b482610da20d44131896904222404131896904b6084419c80a506a309cc1378786867314bc4b486950252045c68e93511a8227d486685bc814b098c4b482110a5e1a5412f8931067213942e789f5232a3e3c33d8a1320c622cc1a883bb1676029233dc9f504c6097c144916b1c0e42f41988049058a04bc31688b28b9f24c420c86e284c3098c4b4825b11fe173c108852f120a1d4433d90590252045c68e84e5037a01bc05980b70836241c13087c4920f1a544839265213519ee29789690d2a12d44988db7067213940218cb906a24c340378fe107521924060867b1f4e10ac7dc490584c625a41088901896a347473148ff84c61d3e36889688b9f098c4b482110e9e1d4493685ce8e9f098c4b4821104be096c3a786231a3a0a2418580f5212523a6613914c8e9f097c12d82110c460ce43a748df892e194a45eca9d1a3a3232459c31f20ed005635280148e9b19b43a646f981861be2455d18921b60b3a44bc26b059d028605084b4845b0a7c116488d89a6470428c88898936) (ReplayFast.packedGroup 6 0xa22033c31f02a246ac113802d004e00bc708815f01fe135407c833309da148c380852502f605fc834845d0682019c6978d551a86051c38586f501a234846c78471274a0b142a9838302861b1c2b8406788ba03fc0a880f9066613b401c80db1b02019c37486eb0e121bd40a38e5b1ca203446ee40db844e0c7c0a891ab004e00b41a085cb01fe03e41998d8f274a0b1415a8383048e15c4363820f01c2036a0a1cda11b4e3a4c6a181090a76332a06dc039045e1c9c39487090dd6050c06d8066848f0ccc7b18ea51b12091c733457787ee174441b45018aee1f34002804f0cfa1cf428048779eee3e541e18ee490db38cc1674853a5ee14fa426c023004920fe34e89329047455ca0e930a901b02d487247f789a240523f0c7f1153a2fca3d1c63524e106a620c841b006206a23cac931082904c607f914b036a04c2246c4c91a010ae62468e5905723b4476984ef1cad1d7e1c7853e8eab16e431588770b0a241a39fc00516511cee51e8ce28e3b4bbc5b04719800a07c2362c19b06ba3fac3ea86c50c550db6002836c8e23001453e42fb86c2001428e801484070bec1014705889207048ce46ef8b724cb438a93688dcf12b441f423da75a08f43aa46e189460702333c1d90f4519062df86e68c5b0d8c3f0432b83924ffa119c2330655114e0618b7283bf077c229428f92360a3a05fc5bf017d1886370866709e517ae9c383610d2a16e4a1e8b4b22ee44b424488230e2e17ac1e887948c132e9467483a1188d17f62da92048a7f2d542fe8b511476226c3068b4e887b4afc974843d13d10166265853f277e4ef499181a503460a6c02c80ca8bfb181c5aa45ed870e159217dc1fb05f5179e1b088228b4f511c8424565978a00141c78af48ac747b4168455f8c6e1f42056c0ad20e515261c782aa8a5b0e3c00282aa8a0b4fb491b45018996153c027930a855725dc4b8839112c2181c30682aa896740a402285da895f176c2e985bb2599123e26591a8865f0cbc7c3448d9c0637f42778dda823b04744e44489a262175223fc7971f31049e18d812688c74b949bf41dd82de0772230d1551912454a21dc35b25d90dd633e893086e30014574436f9de6434a181c51d0a690b7e3a881f084ff09fc7e684291b610b563af93ae857f012407f81b9025d0aae4b9889b12e9095604c82ce849f306c0028b26842f0de485941c1a55e160a0cac53908b5064e15f82db0cb20c0a0a2c539204d04de002812e826304cc098804f20a9043e85d85ac80a7014c79e408f91363012029c0531e76023c6eb84311aed014e2d2808f1e7a375c79e80531e6a023c0e09213205a3cea029c08f1e7a014c0bf88c480a712240288193201a0f3c1fe845d04aa3a7c0878137005a03e408080fd1cca014c2db8f1918161a4489d405383920f3c0298aef0832105c60290c126d23ce427680c908fe3cfc6b9853b0e161c643b1819508760dbc1599210826f001409b410f832601441e783fd1012064c028900d079e023c0a2810f0f8235dc10b85d11816416c24984311e75085e047810f0f820a120a2c19300a240341e7824f26a2456409a8f3d0326014480681b104aa3a7c029808f2222375c0b7817b1e7e35dc7328ecb01ae051415582170a022a742968691190d0aae37780d700a61cfc786425583260144806807d01fe45641e783fd04aa06e49da944884ab0144806800513c1064e79e84e91e6a064c79d81c1811e375c0e041939e7a023c4bf84e9205a484a029cf3d00a63b2c0c98f3b02be072e2d3820c8327057c0c98f35039602e40638f3d00a213a412a83cf1d72394c82d841709ee16dc52d8c0b0f95095612a84a51d8109560c98f3502be023c46241cb9e7a072c0298ecb02be16a468b41e38da61d0a0eec0fd0f95072e0af808f1531064e0c981c1885a35da029c0531aee064e0af808f0f81014e0f5815f00ca336479e80fd03260704281805302ae1884063841a8387001409941c180ca07ac79e8cd901fa057c12a419380ca07ac79e81c31e7e336406b815f0326382c0e0831301fa1f2c79a803700ca484c2168503209e3cec81291551e7224c474f81b110d9070603281eb1e7a336407e815f00a609520c9c06503d63cf40e18cd901fa035c02a815f0382064c0298ec1242611cc9fa419383ba3a7c0f18f33018a012403d8f3f038e03f4199831b063a0c4c65c8153025e04d40d8806309d20aac79382df06e2064c5ef853b1e720f5c909419386e201d42af837100ea064c0e5871d0ac50aae98482aa83830124339866f19b203f40af8609020e0c4c281813509d2484a047cf3d011e3cec05b80af038210c42158d771e6a03b407180eb008e0f3c75c91111e5a382c765841709da140c27b8f3f0cba16440e38e6500ae118416c82db05aa3ccc7a08f270bce450c1ba8ca708c511860478f3b090601cc06684af0aca11742308539206e3ce2231c2d905aa3ccc793909f0c82385a0e0c08f1e76109479b408f811e3d040778d77015e3cf4244846309d240bc1e78e3f00a217b42f38fe509ee0702244cd7708523cda231c42f1e690cb60b78f8e84ab484c06ec4e9000a472a047c0ef01ba023c90941c382be336427f8254811f3cf41968f3f01ba3cd407a8f2d05b603bc6bb805501d2382c01b80f31d9613ec0e1904f1e72122423185fd1d3e023c895432d9e7a))) (q (q (ReplayFast.packedGroup 6 0xfd403540498032004406886a1099247ec02c80f90036007402482d31e5e4e4c2e481270bde104c1ab830925c9049e07c801b01a2012479782d305a20a6c021805100b247ec3508ce122be421c0c040f981f2049c8fd9351022e39040a1817a824f004491380190286170c4b440f98022016435080f9244e0f6c91f806b23b200140f4893080d747ec00886a1099213a428a8739079e301402ec4c9244e49544c6805c80b347ec00c80110d4213240a8805900a21f5c1ff935123da41c400280da80b3061c0a880d10d42132402c806b09d6206c825813680d701ac09640598022489c0c3815123f600640688059226e1df409789d300920b448ec814301a2132427584ff024e352c36b41279e02085c99e40598022489c0a8801901a21a8426483450686049c926837d117e11848f68503247e4cbc2fc8b5900b236520c3d1d9099213ac094850309fe03e40c381af03d34df425a8180835f004406886a1035e027c3bf41af82a2006406886a109920b4416992232726187c14f932e830f04a40a981510032004406886a109924bcc8008cf90a9a3c0499792350ac505ee06192c88033090c8fd817b00320fe4257417b8022132468c92270b76090c8fd8bf106ca13a42ed411d852a04747da414380221a842648143029e18b41b1835321323c5a0a1c36100221a849d687d7244e1474264941d000a036c08b86d50da203849e7821923da087c10082cd05a24e8417682bf02a6449a06dc05d025d01ae00d868c802319cc008927f00d600449d6406b8022132403580db028604a418e831f1d5a4d440bd825f1b2e25a20bdc0db028604a418e831f1d5a4d440bd8187063603447198b1b028605ec06880db0022476409483131d5a0c740d782bf063e4d440378187063638cc90b84b50dae06142068180835f0c6c18e831f1d5a4d444368187863609dc13582c9060e0c240de839903be06bc1a6417b86361a840a180d10992489400891d902520c7418f831301b63ab49a8910d096a05ec3a882bf1cc6060419f833d067613ec20681e882f70c6c18e8f2e82870c4c18d86f880d7147c27540118286004418e831f00d601ec9a883ed079e36bc3a8823506261a8468e864d045d050e008831d063e01ac03d9351079e36bc3a883ed046a0c4c35084c90a36143c1d6864d0ade024c25c8c8c80d7004406d831f06360c4c06884c90286146c3ac8367245e04bc1af806b0451050e35084e90992004418e831f02f64d441e78515067e034418d81431b5e088c117818700dd08be25a8c8c84471a8427484c900220c7418f817b26a20f3c28a833f028612d46d7830900de32320bdc17b063a0c7c27481431e2105ee18e831b01a20a920a1c4c9101210ea008c31d0636034400840db81b60c6c0a1851d062605ea0a1c4c92839036e26480db0a3647642d1921f079e001c65c40db81b61c9465c40db863a00ac78b80db0636034410281430376088c062815303b238cc44b834c8447082468b8187816a21b20a1c31d00563c5c102831b01a21a84264814281b70c7c18e831b01a21a84264872526a23c5c06d820502873cbc9128ace81b7050c015831f0d42036c1f6823509d2193206dc31b22961d4c18e802b1e2e08140dd833b0ce6034435084c9238213ac9d6904304ee0b3c94a80da82870c740158f1704f60cfc18f86a109923c541eb85190b420602068c00501a219cc18e831f030e088c11780811e2a4d448ec83d7089a050c82c87cf0301050e0688673099208bc0c3831d063e02049a883d708a2050c0028daf025e06f41118f1523b2113404984b70ea20602117c00501a219cc18e831f030e088c350862f00fe08bc11a84e90c9a1abc18d81090fb108be0c380d1063a0c7c339862f00fe4d448e08411275a3e0c4b44223841e18bc03f93510cfa24c41f6937c841f0204223418780a24eb400280d1063605ee09486f8828f18ac76f862e82870c7c18d890b1832426a07cc7510a2201ba07bccc70dad038614c935081a31a8400292270b8e171406880e101ee03e49a880bf23f61b4c13b826b2432320c09740f982524412070c4c92412384482b812901c1034691381510c824d5c06840f789923c3c8d082a31c2203fc15f8d7905a1038690489311af24bac09740d189d244b406840db8d9e1b5a068c51d12d1019e2bf86d680bb017403384e90385019e06881510d421d5c1b280db04ee019a06dc6a1005e009c00c802d103a0344070805d01b6168c10240e182a20c7c350931e81b703440a886a10eae0d9400c8005004e00bc26a802d103a127c07f831f01b6363c68c82e722864fbc04b82c708c614243c240db81a201740998019004e00bc26a86a106ca0ed4016881d0d9a036c00c802f06ca4f441ff40db8d4200bc0138019005a20740f381510eae127c1f98a8d0e5e0844167827b0d8e42fc07b859f0dad034602e8005026613a4111872f01a209f43a889b681a30c7c0028133044605443508757005e009c00c802d103a127c131835703ce0a0c8c989ce80cf135418f85ef0f7101760168027005e384483490fb00ce01740af80ff02a20ccc451835f06ca398474e817b02fe3b146b480d70fa600dc70284311b1e3c6a033c019004e00b42bb405d86be089c033831f02a246ac3dc802f00323a8c01680270d421d5c40e849f00ba079c0c380cb01e2) (ReplayFast.packedGroup 6 0x230a0a1c07500f2244c456894b11fa05948c7855b0f221e4c3d687df24d6219418d924d070646841cd82c712461ae4451846a826f06e404f8245048e04dc45688c71296129c0a1839b07420e7c432924d1109050e04f82470126026403a807900ee3afc7538eb7058e0b1417981432002126c0f387068287061492d8498826f026404f807500f201dc09b81e904be050c75f8ea71d6e0b1c16282f32312496c3e180c709322c220a1c4ab0285097e04f825f09560a26466839f10dd097e03a807900ee3afc75382c51b2a3aac32c8ec2848f11bc4b2919683d321ac1c48005106104de038887d200236149ef85570032135c9c1835903d2223c4548137116907a60f4807900ee091c46188550d0e0e849454247a2da04dc3b692a710c509160dc8099013e01e403b889d1226246412281af10fa40049ef890d0a8a18dc30e93830f5a21743ee92e8848b2274038855309b2135c00c85ec840345a4100414f829e22641c38874829f1d2c03a8079231e053a11ec07500f201cc8b481370eda435c47c423580ea01e4039894b120623448b49173237d08be03a88bb121a244c48c854111dd08a605f88c084471e4c46b85430092093a10fc07500f201cc4a5890311d645a48b990dc8433087c10c88ac843f01e40399169026e1db43a588e0843301d447e8865149a2392105c147033e0612100c143111d07a61c7884e835f17b444e405d8126026404f887d032e066c15188e706de017405f880e831f01e403b889d121a244c48c861d0f5a1f741c392bf0aca21740cf869506361dfa0c3c147030b05440b2c8ad070e22120a8c15102ab22041c388a882a304dc0a7c88b070e22d20a3c079111e231c46688c30cca22e40cf8143870e21ba09bc07900e601dc8cd9168825b0014425412197820e24089c005160d043e1c7873e81a71264027857a811f188c144407f80fe020405d80bd086d0086010801f0a3647646c880d311e60fc404785b9021e50fc08081131e321dc4122818e821f50f412688f126a1023e06991d907e2146c00f8021002213240618367011e04b42d6810f2162144c09093d30d3a3e843a184a123b6341c3cb8fda825b023c00880210a36034c47991d906ce030c1f88d91003e2bb49fa8b01162242740b68137025a43a423f4137913640ba047c0d30022008428d88f323b20d9c1f88d91003e15cc2cf8b11011e030c09b812d21d20e3209bc0c300f601047ac90e90f2e040a096c743153e1f2485f8891059d049e1e792368243145c9c7851281a7183c00fc049023e008400880d3003e030c1b68120803f132406984eb022e007c094811f004200440428019079e2b5c337837f0f9224ba090c3b708fd02c67f580b10031047604f833111a9034e28d804901a503de82c806f01c606f2024d3ad023e004426486930a3a34041e781170256007c09486d5279e038400c8d7923da41c428288a30479007e08f8011099201f486c8129022e06e400f851d0d264eb428a83cf26a235e42b1401f8256045c094807d004200440248aaf003e03dc08ac0c30fb103de03e8129022e2abc34e811f21b2067c0cb93e11266104428d84e91119012602491d901a7008436b40d181ea0cc2024c129023e004486c84e90092034489280d315de0f3c8178c8107fd034e28b87f10b3e23da068c11700fa0fc4126935a809313a40dc811f0022436403e896922fa0b4c11d820a8043012407b811f0da600849e7801101a2034c34c8005099204a408b82bf01c235e4783404981ee047c3698021279e004406880d30d32001426481291fba045c0708d790bd2012207cc129022e0afc04b80e081ef03440b240d3800a169a068c0210546406c36886d30d32004426480d101ee110c1ae9051009e1f5408a88090cfa48c436380f919c1034601080d10da2406c58c896881a3008480d86d100221fcc068851f01a6418c5be896881f30a8c96791a107020c8c1d7815481a7147c2c6871e81a31a6426480210fe641440688fdd21aa0a52068c021054613242758e6f0d0248dc33980b187a22302010c6d101861a6400884c906aa047c0688021016204a491290510e7903461aa811f03621b4c34c801109920db40688c07041a034c3528ad31f6a03e42758fa3114e2b3c82c83cb1d6238bc22f8da30db21fac27d8fb881f313a47db40d3813e11e446a83ed08b50346068835501a603e43698699099227d425a8fed242e34fc08b8d7921360fb41bd812081f30d5436986990992034c25a88f7252603d404f850f09d20cc2069c355023e1b4c34c8011099203e4352869915a600141b68ee7023a3ed406981f316ad03e608f80110992027c23c88d509d21cd2068c355023e1b4c9e74097a1c20b4a035c029004e0382033c0050e390176018804880b30a4490440498b8e0a840a34019a6a24f84a144011803200440a189688023012412082630022050c03580f9004e045c02e91d900b2104c03392aa80b31a84008815106ae01648ec82050092132407f80271c9641440a186d70092034428083b12622025c0c2411984ee0b3a07cc06b002201648d88de3101216ac002836880d713240088e4b0d42012402c8019251a01ac6bc93cf026d01ae0a18119022e0424964405980220ee46d784c90bde1e92024c05914c6012202cc059009200648848f111e2d0166024814f14c6)) (q (ReplayFast.packedGroup 6 0x37ac3788dd90d6613bc475404980ea01cc9c18de925be05e46034023826e01cc03b802306f2384c3568e1a8047008c0cd81370002002c368800d009202d40049071052e0472024c19b026e0004005804911aa01446a040498da200342368491217a14cc0688d3f242e3dcc027837b1e924b7c086923f27061a443558212801b07ec038807900e601dc23c8e191be23fd414f829b042e29cc71a8e49206a391c359894b0c1a24aa005c13700f201cc005800d00920d8c7164049826e01cc03c800d00ee386414f82a31be2085c71a8197000202a42ab86d10b12160c11784950092051c7218235095622b41d088648153003403c8073026e391c03b8e19053e0a8c6f882170da238d41bd81970016000403880ab015214942c08715081a4b52054c001122a088c0b2889d07422172006c001026e01d40399037001a0a8c54487e7129a4ee422c845707ba031c9c18b1f015237bc6f6841f1be502a636880be801b002c000813718e6065c06980a9001a1b445448459163e02fa054c1df01521b443a140d380e601dc1b18e128153115c12d8f730d2a1a3c448400d80e23dcc151939f18e61274006400b800204dc03c807300ee002c70c8df106f20a8c0cb8e3501521b44055c07300f201dc70c926f0b12392472386b30446252a054c1371be201e4039800100ee38641bc819b032e0a7c151837b00e202dc36880a921da010c0288d25085e38e2054c07300f201dc70c8071003a02a455783db08d6192c2f28e0f20160d8471640a980f201cc6f888a71bfe1c540ab85831bc2391c3b081611c8a375c692400b800204dc00580a9018e1b4424d80ab129a11641ee8b1f270606f405fc001031e051c10c821e815701c41518f890f8e31ca054c07108ae3dcc1518c73001b065c8c9400b80ea01cc03b88a7180e379c1518456800304dc038807500e601dc000819f10fa37c40de8de7053e0a6c0548d850156301c00686d100150036038819f1be201d403b80731bce0a7c14d80a9000a01c40cf8df1037a01d403b80731bce0a7c14d8d8501564bf45a3800c815707e408d844b20a502a60cf81bd0da207ec220844503f23c84005800d03b642b43838e53212500360cf81bd22ce153c865867505a642d41bf400b809206e2000c0010256053a000c00500021b4409b80ab03320034005882a801b1b44038807900e601dc224922103fe11e470c82f5092e237c87c88730542032c2f980d31bbe0302005c0010da204dc0558199115601c403c807305de02a40058e35001a3922005c0010da202a44298137015636e42a58445001502a68f9888080171b4403882ef015606644558073001638dc31b878480171b4403882ef01560674039800b0c6e393c2ae80a90d26284c91240ab80ea01cc03b8df11bce11246ca921b1bee37ac4158155001b18dc005c00b11590006368813700ea01cc03b81e90bda00040de8de7243637ac00582891be201d403981510956113c3e78df28017252c1cf8884800301e40f485ed001a04dc039819900ee38648c48e350002452c6ff400183d2000448c839f0ac900060f483c303d6067407c813700f201cc0068e2d0d56002c0008186801b36e40b1820a8017134403c807300ee38642a68e2d1c4247b413e82e91a4a0acc03c80731bfe01c403b8e19053a3634150800b001a4d44790811b0612197a006c01d0b8a39fc3ff400b89da003400580ab00e201e40398051017e4d442cc83cf0bba38f4205875d0e1e1eec6f084ff1c89058e00084d10d26067409b807122b611440b18d311af20f9a0b1c00122b6114465184d1026e067407c807103e9000600080c1016e067407c813700e2058c2a6845103eb07d40d782a10612034a0d7c1af05a107d62a68451023615ec04b82a11eea40e411e82d082c704dc0cc88ab00e201e403980770cda19d42a58e191c6a391c15089eb0152058c08d8f8e82c701e40398de109de2ff471e40a9912623ac1cf8870800304dc0cc807100f201cc03b80010ce2151c2a58e191c8e35f4314829d1c7a22f446f8e43015245541048de11bfe13bc85140a980e601e41b58e2c800301c409b80a902360002054c19d033202fc0549351012e0a847ba9165117a221a054c19d017e066401881630ffd00060ce819901f204dc0d880710ece082438c80012196013c0d7823900661ef422886e080030004054807100f201cc1f380cb089e37846ff8d2502c207d41c387e8835f4f1486540f9826e01c402484cb023e1b440dc8199033a06bc100854d08a2113c122812b01f1091602482010372067405a84cb0a9a11440948033017e0a841688887047b1a446bc40f9819604a407c80bf22c908060dc819d0996238c0e084a31eea04a43de41af8332132c03c807300ee06bc70c917f05e2030450081c1093e383c2f280c908d61a4443341b9837a3c040ed8648835f082c0c74185800a053e9298831070e20b209bc6d1026d050e8d082a306460e041d780ac826f06e404f81370286088c0c281af00f201cc0a7876d0401088e03a80791232240c466821f22da01243b692a111a106160dc81370286024c04c809f00ea01e403b8185113a23bc11e890d045e18742b082230f5d08f68d083150ebd0616038807500ee05948d08645054619cc191846f25f23a9c1c0860b20923a542c88ea882cb01e411e88b90cca) (q (ReplayFast.packedGroup 6 0x2a0c5cf01001505e68dd800a815b02b44bc415187ea48c209fc13d063606645f5412189ce394a08dce530f9616e4605411382fa4faa084cd470a7636ea069c7d7246d029e05380d31859029e08980a702122c640904109822628143d083970316092c58340a78242029c6198109112a046c09f8607038904fe2db88a30dbe12240cd910b1ac9046e053811b096a30246198c2b095630c408981091136071431a8fbb0da2192a08dc6d50211029e053811394ea0e5408940a781a630b40fd80a6821b027c15189791ee60b2c1ae8241060e4f842664109818630d2069c60d1865029e5028005072e2c1a052c3b704020e8c1ce88130ab22002038c13f14d1018e37684932521017e0cb838902a1010602782e68067002c0319387014e123c02080330b7212248968f150e4500ce2dc848900e2017c0194071a2ee4b5c82886bd278d0106053848f0b7244b410e9177091250f4309802d005e41a472080d30a9a153c8b381d30602041403886b10da61af44dc869b0d8212d43158e83239e014c31886e3038a010447480d5014a0b9431f89fd0f32196c0bc8a1c80e3029c24780d30a9e04142dc854d22ee44b4180802d20d2435424481d3005e01c4084810d121220149cb410d80e21b5a084c5b91d0649ec38b40d3805a16e4896821d014e45dc06981091d0609bc9c2810d0dc50426069943d0b721224017912d014e41a40168109119e16141438e1100dd0426069912d014e41a4017802d0b7208740388489287a1b5c72085691c2248c4a0086310d46042448040d3969644b40539069005e50f42dc8489005a39043638d8703ed029e2dc848922ee50f42248851116e08544f5919d09461b0c68f40638016226c2dc81ab02364ab424482a722ee50f49c392cd01a61194998904f1a9245dc2dc84890356046c95682a7270e50f496680d308ca413c03181a1014e23641df40a78356046c247943d22ee4ab49668063033a029c082912d0b721224153938701a611949fd90d5209e01c436b85a51c2216a4371827913ee47346b887210f2e0e8c4f887e5057218440f690f680c745dc2dc84890356046c95682a7270e50f496680d308ca413c0388c0b00c6043440286d700c6166c70885a30fe201bc8928bcb016a47340d940d3a87a4f8499581a517b2034a0d5c5b9091245dca1e8f91089211949c38d8713d606aa08dc5b9091244b4a1e848f236e0ff48858d2b05c6467c88a854d0aa6078455c8ef30d3a13f408687f1000a01b497e410d8b3e4792069cd871c1a3d62038c6d10daa16e4244943d270e27ac038830301a6190c8db872280e3043436886d501a61b542dc943d09124e1c4f58661096a2d2c8968723043a114478a91b7023601c42f58ce70e420edc05a806f04fd043636a810c8237361c9959383025904360af943d0b7212249c389eb16961b4489680d30c861c8c10e84b51e2a46dc371830300de02d4060932b19cd034ea1e85b909124e1c4f58b4b0da244b48bb8691208207a4069851d01523e449f086dc815302a425a910b0d11034e37d912d22ee1c146438eb9096a1a22038c451287a3842005c00b187e01c43038c3c80e3002c038800511361e2a038c00b187e002c3068c3a80170014005810d042e01c43488a5280170e3c5a2800b0432034a005c38f00162ccc0388b490dce046a10cc6d100e1043610b838f00162ccc038821f15c214ac294853f164a0b54086421780e20e3c08d838f0016087c57082ab00e2163c3688216801701c4086807114ae0e3c03882ab0daa0e3c29f81f304322d0c5a484ad043e2b84358859707221e6c51c838720322bcc974843d0016185a10fc00504320e3c5a18b49107601c42f38607168908661c780050c1a2d2210bc0d307420e3c59982650c4101c606180708417079c47d8f588407080c31d86351a05081e6798b5f19e9080e40a8cfa8047156c011419b8b6e1a441f885cf27c20eac0a69040801701fc58c800a832f051c29f414398164b32056c07b012602640a1819b032e02b2054c5b70152442c2e941a78fae069a100c3a5038a07fe1188dc483f3372474481611e0507d60ec889083d316dc3488c3683bf02e405e858a83a74cac14741cfa07a41d415b820704c20ea41bf41c5985e001459c41b98372307c3038c228373308c0dc860d183906e60028a78833320d411d822c831f07dc0fd9104830f134c1eb9422830b414431140018002074a0bcc001039d05d600081c4802700040094165800247820b1c0010dfd055600086fc82a318142b2414f8b0a192c46f8497110627920a3c4ad163904de4248c6a825b1d0c464411b8daa14fa086c6d101a503e642690ec81a7001449c40d189f2209a05fc0f1218502ae0ba90d881531a74847407985be04ca03bc0771efe19747dd40778cae19647bc40758bc63ec2039c695234501c60028aa4809314b44c8402394b21f8c3ce9180801b03fc3e5400b8546080c3aa40018186002c00080051005002e1cb8807000300040968001071e22c2000c6d5000a0004005839124a22042005c001102e00141ca883080030614000813700161b4400680491112008a024c6d1001a01d403980770166031c0cb8de70546116c1e8811c804704dc000800b0da2003403a807300ee008c6f38df51fda0a8c14d8d9520c2412c6fb8def063201241de892f2162) (ReplayFast.packedGroup 6 0x61e08b80510a3a1a8400884c91e263fac0c388ec834f4e0c7f58024834b1b540cec01104b60044061823c8313141c27a882e819700b401885c7019505b604082ee827f062497f819e81974d4415492f90c5e127470e40c3804208c203dc6710ce64174177406780f62b92027c09f053e4f5c7f6804f06f6069c87640218042019a00cc1e900160b2c00c4093858e06140054021827e1b5c44d8093027e00141528b19018607ec12f8239051216d41c78203078a0a9c05380210371024e09f8085033e05b436b82df05c6168c5d081bd0126032c14d82950706456433a832105de3c5493f4185859e0b54383413f8da6001415281fb163206140ce824303da1a6c18d93bd25b20a2c0d2825f1e1204fc89f41a58c66030c2da861b04960e3c12287af043a06943ba843505fa4ca48b441ed9632001406182a5030a07ec14486d3071e226c12f85b5043e088c10b8635253e18640dc801f014d01a60348fb4833b1b4c0028b19018607ec2ab927d07c6067490c8207045d067693e81ed033a0862103c4350496091c89c8791048a1dcc3d9419d8aae001458c80c3033a092c14684c5048d07b63698b1907f20fc4363884d2461061600282a51632030c0fd819f02da1b1c36186bf07020dfc1458675061a19cc177843326424de496985d904be089c19485b5245505b60cf816d03d2002c040867107ba06120d2c1a50bfa1ea43db824b268a09120d2c635049506760fd800505120a920c2c019049a15f20b6c19f05e10346068800a82b726541d94145858e066209cc1391dfe10a46af4139884a10c46ad40699f7214ec758404980921b5492b815b009204e4034814505f61a440f186d5000e38fc853851d0256007c3999293030a24ea0adc13905f6001c4c68049027201a40a282fb0d221b5400385fb213248c41f684b4828b0bec0248691000e13242678e3f14a104e60a2849500d2012417d86910daa001c36889f5096a23fc2c582f507da1dac264815b02710516034804905f61a4436a8007028a0f3c71f851d0a6a132440e903113ea360c0b6909c828b012436a8337028a0674024865505f5067602486d502b1051602492db033a012417d869103c6062c0a281a483c740a42948a52834b06940f184291dfa14ec74c41e39a7614ec6ae419d80921b544fa819d01fe4fda0d2cd6308523c0a0cec0490daa27d455e88ff03321b448ca415b834a3a420acc9570c1a0562034c0490daa0fd425a404980a2019c17d85b707e2001c024869f1972251c33b404980ce0bec1f88007009203d4077815b1c2201a20adc237127501a6034836d0605012603383f305f6226c2db83f100d2001c44184b90da6124c24b85f9090a4c948cf825d1b7a38440ad9029033a0df4024823506da12ea0cec1e300d1019e033860d061101a60ce925700ce18340028453040e007c034419d83da12f425a847307ea11b41f690ff24ae019c11d860d05f612940038e3f138608b4177819901821a5c5289351033a01a2116c22d00d24bc497f41ed85f6124c24b85f904c6124c063925700ce0bec18980492052139c274909d1a6618340f6831504590c4e17d8493092e17e42748007096a097495a430389d20c0a17dc2fb0626495c4b442fb862627d492b82fb06660c64817833d067e1b441888341063a465488e83a506750d0617d83190626495c983868711fe27d425284e30a3a14a48ca833b0332131c2b08d6709e626ea19fc3190626495c19e82fb07421b44983433d98ba180c62a433b838a180c6594311953e1d0c25e42fb86320c4c17d92571756180c17d800506210bee18980070c8e084425a83f305f50c7652b869309190c6618984b507e61834303800527622d6a18ac1411d0e10a469b43138daa0c4a103c395040d0c4e12f860706130014125415b87e61a9c0ad4303a052001c36a80491b4a10a47d78493079e38fc82d8d91099216ac47a850b01fa20746bc909923050c060ed87fc85eb14e42c442f38a72426a005c54f00150bc62a8800a85df154c00542e98892002a0d1c1a300150b96228800a85c715ac00542df8ada002a16ac57500150b3e2bc800a834b0694005419f833e002a165c4d700150b2626c800a858f134400540db80a2036a0c9c38f07b100f601e8192851f00ac14742b9a23e0dba090c3d302410ace26e9104845708ac2984187830e245a152c453054a114c44d860704bd0a9e2da86830bfa10d426287ab10be4b0c85442a58c1a019a0bcc5570ab605e2150c0ef09650a7615085df05390a865a08ff8853b17847a54231800a08c214ccd15082d0a5619185c0822b001408a417b800a05ea148c17727d10a3e0188374833b06740054289871e087213fd24b001509961d082d68433226c12f40c390fe0862033c0c300cd0126061804880d3030c034425f8186240212dc0c30715092e06186ca848f030c9ee424581862d5a11ec0c307c108ee06189268473030c683423581861e5a118c0c326c908be06188ca845b030c65f42238186313210fc0c318d108760618c128433030c632421781862e5a103c0c315a9080e0618c6c83db030c5db41e9a2ce002a0f0c203040d074e265800a8367007c0fb41ab9962002a0d0c98d0ced047608e8d3e833711ec23e84912636169469e411da0e20a7c399815111aa169407a811c82a30fb40a841998a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee40008f9680af00841378525000e09bc0d4820e809b013412982851f6e05fc001404d80063edc029817f0042368c0018fb70a4a14a4003820f085e06a47d188a307f6403402686ec805f128432940039f6e0084001802f0da2015c008852709d2413c7d1842f1b461d446eb847508be03044d08999132e15747dc4057804200bc001800502664bf402b86d50a5e13dc0348fa30dbe10bc0ad8da308fa026c0e640698f9634740808d1880af00bc0028bd715de00fc20c80b71bae368c21781451f460034034403f8836105c00892fc805f3eb400280c30842010c7d184e9005e1f2a001c0031b4600fc02b904f041d015e01080571dce3edc0af806f0a4e1674098806905e101be01f80571dce3edc0af852f040a301c2728163036a0c04177403f8042000c00280571dce1b54008803f0376057c60392fd02621a4c7db8da3041e10bc27d84f7082e3e8c005812308f2046c0ca4057800a000c0af92a51f6e077407e86d921c6140c8279155065a01a4063818b25fa105201fc005007b057c0994003804200140218fb702be000c29393eb005f04cc07f80f680070084002815f0ea238bc7db8003007a01bc29784e91f4600fc2728043224a3de43e080cd016e02cc2aa8e7300ae3b9c368858b08423ee47d6841508361e54827802f0d2206840d8819d08be3ed403482f3011a121c1bb86f302ea3e5a037c0050006057c0088078807b00140af801381fa4fac0088f8f01661f02001c0210daa057c3a8815f01d6000c01a806e8007008471781711ce6015c0af93e903b23e5c0ed8fb9180e03ac8f782b71d6206fc10281b10da2004c029826f04e63c6c7bc80d50db600f416c80030de63eec7b18155081e17c46ca848080273edc0b88e7302be4fa40ec8f97180e03ac8f782b71d6203ec0df91031f46004c0228f1a80270cd40098869078e0f243988fad0e1e1054276814a848f12b460a41158022496408a4245800a234a11ec011153a471211dc55d162612b410e87d10b26157c58786330f3a27a48b0878d0866401c174423986c2008211ac433231508c62ab855b00d508be3418685038906960d28769033e0dfc33a82ee845b2f9c41e4223a05203bc198421f8ab60b1a10ec4ad1051066601086930aae156c28c8aef033105ae368802082130864084821d085e05ac6a6421d9fc614ec75d4109886210ac0844219843210c42158dc08433374c2178fe8842f40fc57886d8840f081c107c0c30fdd081e6cf8049018502b60cf837e80bb4f5c05682a312f201741c04203800a4a1430181f9a5761f6c1c78c5524fa49ec0fd924083db00149dd41e780421a4464386de836706cc4d689bc836715840d941e1838a2e942ae8bb2838f0e1c60141c1836a08120d9c55b135106b636a8020835710242b081f880430084118416d80fa05b208ad04f033900860108114834f3e3c42c41a5818a24a20d1c01103a60ba40e082e9033b074c0cc40c5818a422a0c6c4330289061e1f584050f6505ee2ab855b0355058e27281b500d20662097d04f00c611d202dc6c9084e3ec4757853b1f55001e1b183df0c8e001c02d80c302c6367c6d1904f085636741e7812f1539058e003836307be191c21784311f463eb41e78419209e04be0918479009a179c8064123a236228c1fd405b8daa0d8c1ef815f096a117402d80631b3e10bc7cf84731c5600dc09180c9016e125c7d9812f1eee196416d81ad07220c12097c30b056a06b2091c4b5085e3e7c2398e2b08ba34f47bb82c10359018e03184b480b71b541b186d107be27d48ca800700e610842148d9d1b4e016c06d81c509de0cb469740db8bbe178c6d4805305f2237a02dc4b508da36846d384070da21a5402d85bf1a6a4b9a02dc5dd079a122c02d8407096a11744fa85fb0bea094c133849710e629cc87884bd1b26184c6aa80cd0872071c3b2876302c61d6c16c8baf0692366a061c429084a368a051c09d1b3a109c7cf409d883e10b46cf40918ce619bc2fb84a10acd02261638d18803b0a8c1be832106464e7c82f849d070201fc04480910346007404e820e803b028c00e8e1c81230a8c1be8323273e417c24e838105724fdc81c82e90e910226151837d06460e0482f80b301224fdc17293e0804300840bd406b833e002a020cf9308463e5200fcd9b003e10b421380c71f26161c7ca401fa13a0b72008c01102f6007c09581b2803f030c008c06b0d26147400880db091a4eb409386d109921474a0e835b09d6004434980db091a001403580890a2603f484e812f0172031405980c7003e48c4185806f0b0e010449d40898a3a0d6c36a84c9283a13ac008869301b61234035849f180a0224091801f24622634020825d23da2d4c0c691210ca236e45b282e9037a076c17a41238d2614741ad86d50022036c246849f01121324a0e80051046048c0f38f58824743a488240db8daa195409184c9023e0014349851d01b60a3c9a191330a6905ae6e6853b1ba5036e25a84c900d61a4c28e836b275a049c28a816b191901c640c81e11fb501ae0358a570d26147400884c90e9d01ae52b8f250d26147400890410b6e20fc36a92330ba61754421806b0a190046002819d275a014428e86a1002213240d2836120821b441dc836501b64f3c0d381870562192c7b28fbf00e227a43d182e080e30e541c4807114dd) (ReplayFast.packedGroup 6 0x59c252803302aa05ac7d28ee9083e3ebc20d8af109421d0c7de85ad20da164412240879f3e23146cf40839f623ecc3598f9480e700440eb40718a7e12b45b34069820603cc07883a280bf2a7c8a34033835a00cc60390ff035a00cc60381a102aa1f8420d80eb118a193a019c0fb02b605ac0d6816701f619bc019805f02aa0dfc1be81d520160a44161405f876e2a7c3a190d103ea09840db81ce806703ec3358167035a05ac02f8033076e2a7c3a190d116fe3d9a019c0fb0cde059c019815504420df41bf900b03aa0944140843f017d017e02f80fb0cd6059c0aa816b0d5222cc0bb828680bf06b4603815523de059c81d800501f619bc10980eb228e0adc1bf81f680674e1c0aa816701f619bc02f82f7034206b4034837f17c200cc03989f51c1a01c2019c1a101f619bc02f806906fe055441c8f0f270e19ac2e983e324f6175433c81ad02d600140a786a90c961f84019905901fe445c0418877014e06e4078907c810710940004079804a1c0c876407382ce03ec337805f00d20dfc9c3866b0ba649ec2ea816b00e60324258862901fe0a5a039c1a102ce03ec337805f00d20dfc5f0938702aa0bdc335927b035a05ac2c580710f6a48b425e4071834220e40008425034206b40b58ff917a63fdc7a585e103c101a607d866b0baa06840aa8839035a05ac0b383110ba62a7c000927b226a1d0c883812d0cde017c9c382f7091219b4034800b084a3fe42848ff71e96178448740699e1e001449e93c7004a03fc88b927480bf03ec335927b044100c61db8096805301e45758b16803700c4014801b010d00b6034805f000a00b4089806900be03bc05b80310342105432781dd080101a602f800502d6020c039811f0022017c07780e5035a059c01880b7082a076c059802d02ae074c27580e301da02d42c58653153e09fc0ce809500d2068c90382af00e2025c05083a5258a2a8c1378e148143180c40940978402204c1d1829d10010256018802d00524b348bb91ae80e74e1c0399109016e017c07781ad016600443fe8031082a038c05a802d08f2065404a817d02d609ec0ab81db02ce09d41b986530149025605b803100be03bc039910901c611e40ca81ad002210540b5801b005200b47f580b701661ff405a815501f6194c44381230456086c0ae80a4810701b43be4073816e017c077801100621054327405f80be01cc3f080310cf6020c17d82ba81071f84018867b05f60772039c03100be19ec0088be7046e0aea02fc029005a006c5578101016e02cc05a803102d605540d680731b06426433b91ed20a24c542fd84f1062e4f8489085d501a20044328808323aa0bd417484b500be0732041c0b322a101ce0b5810100e6025433a81ad005200b400d8aaf016e02cc04182c705ea028410d82150bf613c429b80d11e56189404b40a18106004433a807302aa00a4016801b155e09741978224812f02840844083816e00c40414095816e02cc01887f7010501ce05b803100e6020e20a81da80e700c40728101005200b400d8aaf010606b40598011058e0bcc0028095096a03d40748097004a04d415480730d890256059802d05e606b4014801b012a0aa406586c5212601cc87a409584660092041c675016e06f40748095170e20bc20a85070106078e08482c681e71fec80140f18ab2158412240e581e603ac01880b701ca004420a81db0fc1039607280f301d603c405b80b5006200b4014801b03ba0aec417841720b6105412e84f102d60a0c328847d142608541738a3f086d077611b822c83b7040452841d9905e13ac0c4c49f0cea06245fe41cd9fce0edc7e986e507d22062010ce5300a204c47f285b718162ed2003c007004107260f1802080e701cc01041bf8dde00820dac5eb004106961d58020834314d4010418f8caa00820bac5e7004105c695e802082cf08440104163a70600820adc7f90041055682080208297149401041458a420082098c6ab0041048e34a802082371a4c01041018d22008207dc6af004103e6356802081ef14a401040d9924a330206accb70ab632aa068c3cf21823a3c0088fe4818f45240c740ab86d60082043c4c1109901be0108001000a02ac010806f000a021c2c786b10002057c97e813306c203341db8a9f0e86067c0429147174211a4a13820b03d101be010800106c20014063815f0266021c00080cd01a201e47e9806f1cf603548a582bf1de207c40b08db081ab001406880790002031c0af8133010e03347e9806f1cf60b5c0d88eb7039203ec195871b0e1a052c34387ed0aae07a400587cb176a19c41638fc50bae3c7c2e68b3681a30014063815f0266021c0668ab525fa1ac404290ed00a2067c5d081eb0b2e1e743cf877b0e26059c0688077085e1382068c42f1f8903363348adf00ee35aa063c021000a0004055c36b0555026e0cf8380811b130407c4087800a06b429f407995b62caa03bc1b907422b7a037c02106c20dac0558c3901a101a60e9808680af1cb4010405598d6183462c40038182067c0d284de8003000c7db817f0001013601086910bf223648894001809a0004143404d8042000402680031f6e149429482791b46083c2178fa3153a0f3c0f392a88003008402680031f6e14941378da300aa015c2ee826304d63de406c86d1041e10bc39b8fa31f7601dc75c92590e86)) (q (ReplayFast.packedGroup 6 0x3c00281df0029004e0078005123e0052007c00f00660114281814b028a004c02780b313ea021a027c00f006601140a5909c808b00cc007816f151e003a009c00f006605cc0028012803f1b641068350801f024c00f81ad001e04042db8045096a3e444048142808b007c0d6804f09da003c022904f0126079c39b919f0486095a022c01f001e024c02784ed0d12079a007c01f0126092402781ad006601140af808304f209bc0c1809d00da2034000809700a601d4241800e813b13b441c406d808a020c0368033003e024c124818304de09e40af8243009e06b4029809d000201d42418097001f028420494131ce2037c0078164814306b400280a4812f024c041826f035a05ac0028743220e18c40524075809e13b40b581ad00ea04b42128fb080eb00cc00f80930492020c0c1826f04f2013c276816b035a01d404b86310142109443b40758126020c137805302d606b47cd8075017d02760b5800513ea42f446f919f0f89020e04e86e3003e024c12181ad0145011600f8093048606b40228083013a021c051c80d01d9027600f80930486013c27681a9083610fc14340878186000404e820f010d020e022804f09da00cc0d6852f003e024c12180b5016e084c20d91010002081c0514045809e13b401981ad0a5e024c00f816b03ca01143a880ef0b0a2a7c0608f5b000203fc21280828127007c45193870bb60bac06380932305031e00f88a3270e0bac04ac17f0065013e00f804f014e031c4518094818f007c02780a70066052c0d68243018e03a4000880d054203b6880821281d3031c02781ad0142181c00f8243019300143ed40c7803e092402780a7023600440ee81ad000a16dc06380a98dbe0044054404f803e013c2db85d3006613a400f804f0b6e04040d680050192040c00084b51012302c1f740c9803e16dc2e988a3046e122408081ad000a02a4063cf911012031a027c01f009e071404a8243000a323a04ac01f00220774019814b0bb6460c175809384d202d44624071a6c207ec4f7404f803e06b400280710c0e024c1c787db009e14fa038c01f035a00141c78393136628dc4f1804f83f603ea00fc033000a013c074814b003e0714303867e803f06b404a801f009e00cc074814b045e0014064875f0192157403886e7081241f49d583e90f122eac3ef93ae80e301c467a8ba9095a0992038c00507d242041c78070819303b406480a11b7e3142064c55d0dce10240648c5481db311c62280ed171903261f4907c803f025400f81ad049e013c01980e90296001458280c90dce2bf2074c0e9009e043c4c581131311043e002854901d306b4002811d0ebe047c08e8095021e007c02781f301d216543ce877b024a08745ce8a5f175104965cf8a5f1755047e08e810f012a013c34383a1023e07cc07488a4823f047400281ad0ebd04760d6804f023a311c62286011895047600f8095021e013c08e80e9040608743068c50823b00145878b0d02231804589410f835a007c07bc52f0065007e00f803301ee013c08781111316044e300898e8223007c01980f70a59043e002803301ee49dc00fc03301ee004402781ad000a007c603841b021e347482c86d8821f00cc07b8041835a083200fc033003e25fc008804f006603dc00f81e500021094215803309d23e7a00fc005006603dc00880950d62013c68e81910082000436c842d17ae106c8e88da71b521d0c359801e80830044019804f1fde001407b8d1d012a1ac40d689f5101a0c4446f9195008234e435981a682070e3c12c409582d6025207fc245096a091c0004095812a0e3c07f800516c618045ba40ff812a013c002816b16d50256027809502d63182076c4c3000a16c41f4860120d62c4c3458778812700cc047c0110296070a027c0050126013c3068a4e809f05ac0d680ed012612b4000831113ea013c07d8809000a023c0d680ed012612b4027800501fe183457b40ff806603ec00080ff101a20240b58005021a29cc0cf813f0206063c0a58b2300462cfa081c8090066001410680eb131a3474008812f02e103fe04f8b71041a3fb2049c1ad01da013c07d816b000a4aec1b88b130f0a2dd434383a1012612941888d670fda02b433a8230812700143ed92bb013e024c01940fb800a12d40a38000809f03b4080816b035a00cc002838f01f64aec3c287db172a08cc187804f096a30442538000809f31ac5ca868718aa22bc086809f18c616cc027809388fa32041e88700809f027c4068311009e0fa401182bd033e029c092809281f70e3c076816b035a00cc00284ad000212d4404860d149e1e3c57b8c59021a314c2af80a70022052c07ac20d01d5023e0fb87c5003616fc23b811101de023a027c1b901ee04740a8819b041a013c90b40ed835a001429f838f150e4d62075c09f0be647a474540e9843e0662072c03301ee12d425480008197032c12240e39f3e10a46ce40418082366a065c73b0c7233aa064c10f037103161c78b3e8067059c019409582d631643008c6a806706840198095000205540b580a7035a27d48ca80c5188e39d463040c58066029c2048095000205547f78fae806705ac0d6809500020c440198ee907823e6204ac1a1012902fe0508609095a342c1d08bb0814b01c41c780a198ba12b46234097818a202a04ac155012a2a742128fae812b) (ReplayFast.packedGroup 6 0x74c10c80f100a3035430680d8809f0124003804d007600440098015151e0114002816b035a0d6c02783f500a23ae408a910f0dda1d0c0298e7d057e43a41ce83a30ab23754218900280a7001415581b31fb225f43068b2c80a301240d688090026013401d8015008a00d409c8a510e660562027c1ad002604bc4174049809a00ec0088013002a01140d68035096a018c4048a510e6601240ac8350809b004400981ad0fc212d41ad82fb0cf501160d680130022003c00a820d20b21f8201dc01111464ab401d403f800a011401f86391625011631986390c7600fc00283330d6227a43ed8193108e21149cf82a322f20a543398feb099a0bb412a403f8c0600fa020c39b18c62a049cf8136807f0e5431d8639071e31546318b4b1501000602c800080770694000403784ea000201ac131000100ce13e8000805709c4000402784ee0002010c27b0001007e1368000803706b407880f28033040446e40178556475c4b1400f801e004e07c8000801f00040558013000a06b410293cf001e06ec09481170032005c0708a131e0d005e00c8013020206b41028117025207040b58c07002207f4007889b000a4f3c003835b002e02c476d4019820206b41028013025207040dd816b180e00440fe93cf131a00148f7800f0ca2393400f83cf002d004e000800f1136001402081ad040a4f3c0b5800700be301c8f780130376070455a92fd0806006400d8651003e19cc130887b02323cba00fc0010202302c2fb8a131041006e32792fd156a04042df905f18163dbc192867717fa06240f140198002001497e810108aa16fc6058a1310c206ba00bc041020206b410293cf000e003c3278d1507ae41640848018802706b48f7820511aa32041e88005035a4f3c028801720e24bf40d693cf0202004c09a40178002040413b82411426485c009c08d1a52302a007c0010472004c0d68015040a04ac0b58011180e07f400781c10315003e0808013002200540d6820502d6301c0fe805f041a416400b802500ae006c00787250252045c5b6910d01a203cc2ad8a3a802f16f4034400f82d606b4009801500e6004460381fd23de40ec102800f00222a14560896f15520e1c00b8a6e801f01cc0d6816b0022301c0fe8205048a083482c800f003e029c4c98b9918d605042568e8c803f004417f89cd1772071c6608141002f480413f401581560002009c001035a004c055820c802741640028013000202ac0008dd1085e10a47f38ff1079e0082009c1ad0fb612b451d400f9b3210c47c5400d89562ef2003c239000305ac0d6800f001a001c0068001001e098c1498285194a004c1a68627269a0c7c7a7856701223f841dd91cf225e448405c83d71425004e007800104c6004c0068285052600cc00a801721b60d2c1a3813d264616fc7919155020a140c509843f0099005600780050172054c0ba8014802f003c0918033069a0d3c450928f020d004e00780330e9a13e431e400d800200cc0bf800d001e00142aa801300220052009c7bf001d00360078123006616dc45184890ba609bc0f3814b26da02a42aa83f68003009c01980130296001400080171b3e1b8c210801f096a036c6ce8d5503de11cc00681bc802f00cc009814b0022001419c8033011e004a000c02b00660f6c20b80b71bae00cc00983db227a000420b814b180e491c33984fb004e004400b81bf0856367487d80dd006500ae019801309ee003c0b1802b002600cc27d814b016e124c2508c07047e375c0138da71d2636a46cd86b3048900ae0198013000a052c01f4027804e00cc009802b227a0044002814b25f900ae2188000804f019400980270dc6003c01b803b007200d4019814b0022001425a802b08e638144048ab50aee3472015c06501c5009e214801309da003c1998033004e13fc738802b003e3b9406b814902c2276a015c0650dc5009e0138013001e4aac019814b000a1f2c03286d9096a33441f740278026009c2178f9e804f00cc0a580051a39007e019814b001e199c8664013801e004c00380950025005e74980cb1b51004e00f80010026172c0078123000a17fc0228015009e01f400b8027005602042aa924900b5007e00985cb001e001425a88090029004e019801300a601b4297801f095a00047f781cb096a27d440688df1f1e465447480830eee257c31c81ee81073b9477584ef1cb5007e019852f00da014c0098087010631ac68580ff03e6102420e83f31dca007c10294310709020e0298083081207b2041c05300da157404380330a5e004c0078123010612d400084a718220e1c0f98605063629847d8813b1dc9020e0418032810f00cc297806d00a6004c4e289cd01ca10242ae8083883a0fcc7d880c11bae085a03ac4ab15a101b6019852f002601d4009800f0246192c06588391f6610a421284211b5200040e48fa880a7004c02980051365014e0538005018a07140538033045e03dc02981f300da01d43258cbd0c76215c1c38eed17c6081409d827e80eb003c0918033036a45dc896831b029901b601984ad0c7200040e5880d11be3bb2029c1c50c0e26aa009c0130fea003c00280148027003c0028013125a0052009c013001e048c00285ff008a013c00a8017004e00ac05780b9017602f42aa88db249248a410481aa809f00cc297800f000a062c03e8014808b))) (q (q (ReplayFast.packedGroup 5 0x40068019000e2e54003838909b62ddc00d8025073602b4339927b0c1a2e3a012c0110372207c05382c7046212b484b87ed0cc61e7200dc0110372008c33484ab170900660008327000e2862006c38f0002001c5c6400b871e002a000c38f0002002e0af81ad02d60c9c9af89ef001200440b589ef25fa002c0388c2711a9002e008816b26de49f402a4009802203d425a400180021d043bc879b00220e3c0dc8841014e06b49708227072e057c19383332406138416383e9001605b4006855705aa0b3c84b8008801b0b1c00c400990a6281c51d9193059a0b4c00480668017004419381f8800306b4008838f03720c9c0af8395005a3ff4053811b000249843ed81f7004a002c163819f00f60bbc60593a908660ba43c7818714e1002e00889a703710006008838f037200b47fe80a7071240643438333064e057c00091050f0a0e9c0058023001a19a2005c011058e004c005855705aa0b3c96086b523262f24319800f0a1203ac25a40198026002a000c011071e06e40168ffd014e0e541cb901902be0c9c187816b0002006c0bc8011010a406434381b921061ad41cd8633003200fc0208c5d001e250c0468099006214f430a87b0803300440dc90792582316c007889b1286314c04680990062008c00c8c0e8063067c0de401b8f4e406495d8a0d0c6e41e42ab855b031a498c54d8a0b1136293a000c011072e1a1c0dc83271696000495d8a0905661ad435b817b0736280c82f8433030d000600082a3052a006c1208a13045208d4172402d80220e2480c8687071e06e4193816b1896227c9408a3b0aca00b46248b4b021a4d6460683eb0c021384623878321a61d1c31992e10d6e089c1cd805c805b00441c48565064e28ec94087a720321a1c0dc876f073600b4113824325c24d643a281690f020a2c901809a805b28ec3d3874b005a0a2ca0d81690b5e17549ac402d802206e4838809b07021aec606401b80220a8c4bc829508cd002e08d81d1001500661f58074802306b400a801b0ea2004411180188023005400d85550ea20044009823d0dda00ec02181270f8200b488640198036008401980150ea20b4c2aa80370022001c0098a8f02d606b401a864f118a011c05a80b7153e030401684cf222600640188049008a4ab48bb82ad0fa90126009835b08f2435487440458026005400d88c5005a155402384cf000e05ac54f802100661d441698005035a0ffc1d683d500f1006e0088007002a0114002816b035a00d4026803b0092013c0298139030214149c4812101a6056424286e102d606b4009801101e609fc00d805080a705ac0d680350026004409384eb03b2) (ReplayFast.packedGroup 4 0x9c00d800b02be34fc04f801f006a197c0078c07003a103c0124027802200f200dc1ad0016009c015803305fa001c002800102d6003401483b7056a057c29f801b058a00b401781010b7e17dc319803703e62c4c58b8add0d0e12b425f403780223b346ab8dfb1d8e04cc01c80cf23be06c439586f7011500be0068005000229940af80010016001c0028b4b02d60034183802b005a14fc01483b7005e20940f98110805f05ac76685e10bc63bd40178eee805b05ac01483b7001e301c2078035003a009614c81fe803b003c532401b800a009c005815f003641c41688acf0022002c01382d1013200cc0038005000205ac0068029076e057c09a80fd002639f200dc01102650036008800b02d60014003815f001a0c1c01384cd12f200661918466801b06b400588e700423dcc02582a302d601fc002800d00320a54509822907a20f5c237818080333dcc151807f000e007454f87430e92039c883400d8022239c7b9804b0546057c97c82950265002e064800b000a18343c7400b800a05ac00080c9000e002c0d680110a7e12b48c2879d0f361dec80c8391145a28d452392bf10b61382005c011000e00040b580c910662c5c0d6853f095a01bc06684b507de08ec053800b0c0e2c3a005c2c901121b7c085846d05dd00060d6838f0016)) (q (ReplayFast.packedGroup 3 0x14fc2cb80cd0f3a29645984003802202b404d819f0cea0c8c14d806b05de11a400182cf030a168424d923d001e4fa497e84170301004e008853f02be07ac0f98b13162e004c01880190159004e00881b90a7e4edc0118b02801300440af800702d6002402f800500160c4400988790265004e0088001000a14fc0af816b032e4bf4037936f16622c5c59081f307ca3be2004c001000a002c0af80270036004c0048fd280370044252819711aa07ec613400d802200040b58005000e002c5a5800d076e00a400d81ad003a00841fd801e8043057c0108786803f12d4030401d80220004002816b000e00341db8029035a) (q (ReplayFast.packedGroup 2 0xaac1c780030002263c003889b0c0e262a003c001000a005a001c00500020aac001838f0c1a2622001c711000306b4008816b000200140068009001600f4002853f000e0064014839b13d2057c426801300062a2c0078b748033004403b8b30801f057c0038005073600a4426800313d2004c29f84ad0022) (ReplayFast.packedGroup 0 0xa80050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29977 : (runProg 6 (evenMask 217) (s29977,get4 s29977 0) p29977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h52 h64 h74 h84 h96 h100 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s29977 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4046,Z7841,(R u1 Z4 1)⟩,⟨Z799,Z4978,Z799,Z799⟩,⟨(R Z1762 u100 100),(R Z5584 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2667 52),(R Z6942 u44 44),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4407,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5244 u96 96) u120 120),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z5751 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z7265,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4644,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1203 u20 20),Z5339,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2223,(R Z5860 u120 120),Z2223,Z2223⟩,⟨Z3385,(R Z7470 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u74 Z588 74),(R Z4813 u96 96),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5426,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2446,(R Z6814 u44 44),Z2446,Z2446⟩,⟨Z3713,(R Z7701 u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4240,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z5041,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5613 u96 96),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2757,Z6986,Z2757,Z2757⟩⟩,⟨⟨Z294,(R Z4448 u96 96),Z294,Z294⟩,⟨Z1056,Z5277,Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z5788,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),Z7325,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 Z480 74),Z4680,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u121 Z1279 121),Z5372,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,(R Z6721 u28 28),Z2274,Z2274⟩,⟨Z3449,(R Z7542 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z638,Z4858,Z638,Z638⟩,⟨Z1560,Z5472,Z1560,Z1560⟩,⟨Z2489,(R Z6842 u28 28),Z2489,Z2489⟩,⟨Z3762,(R Z7742 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4295,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),Z5204,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1899,(R Z5630 u96 96),Z1899,Z1899⟩,⟨Z2862,Z7021,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z328 71),Z4536,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1090 30),Z5297,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2083,(R Z5815 u120 120),Z2083,Z2083⟩,⟨(R u128 Z3244 128),(R Z7388 u44 44),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z503,(R Z4711 u120 120),Z503,Z503⟩,⟨Z1372,Z5390,Z1372,Z1372⟩,⟨(R (R Z2319 u46 46) u61 61),Z6768,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3563,(R Z7596 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),Z4892,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u30 Z1609 30),(R Z5512 u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2547 121),Z6860,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,(R Z7767 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4352,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),Z5225,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,(R Z5646 u96 96),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z7205 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4607,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5319,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),Z5842,(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3333,(R Z7444 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z551,Z4768,Z551,Z551⟩,⟨(R u84 Z1429 84),Z5406,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2413,(R Z6789 u44 44),Z2413,Z2413⟩,⟨Z3661,(R Z7639 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z746 71),(R Z4939 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5554,Z1706,Z1706⟩,⟨(R u52 Z2620 52),Z6911,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3955,Z7800,Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4072 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z809 u96 96),(R Z4985 u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1773 36),(R Z5599 u96 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),(R Z6955 u44 44),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨Z265,Z4416,Z265,Z265⟩,⟨(R (R u84 Z1022 84) u116 116),Z5260,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1993 7),Z5760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z7275,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4655,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),(R Z5344 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2230,(R Z5866 u120 120),Z2230,Z2230⟩,⟨Z3422,Z7482,Z3422,Z3422⟩⟩,⟨⟨Z599,(R Z4832 u96 96),Z599,Z599⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5434 u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2451,(R Z6819 u28 28),Z2451,Z2451⟩,⟨Z3722,Z7717,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,Z5052,Z882,Z882⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5617 u96 96),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6993 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4455 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1067,Z5284,Z1067,Z1067⟩,⟨(R u36 Z2042 36),Z5794,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u128 Z3103 128),Z7340,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u74 Z484 74),Z4688,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5377,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2284,Z6748,Z2284,Z2284⟩,⟨Z3489,Z7571,Z3489,Z3489⟩⟩,⟨⟨Z647,Z4869,Z647,Z647⟩,⟨Z1591,Z5494,Z1591,Z1591⟩,⟨(R u128 Z2499 128),(R Z6847 u28 28),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3803,(R Z7747 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4306,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z906 84),Z5208,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1905,(R Z5634 u96 96),Z1905,Z1905⟩,⟨Z2866,Z7026,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z332 71),(R Z4544 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5302,Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R Z5820 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3255,(R Z7407 u44 44),Z3255,Z3255⟩⟩,⟨⟨Z518,(R Z4724 u120 120),Z518,Z518⟩,⟨Z1384,(R Z5394 u120 120),Z1384,Z1384⟩,⟨Z2336,Z6772,Z2336,Z2336⟩,⟨Z3572,Z7613,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),Z4899,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5516 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z6866,Z2556,Z2556⟩,⟨Z3861,Z7773,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4368,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z969,Z5231,Z969,Z969⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5650 u96 96) u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7238 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4618,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5324 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u74 Z2177 74),Z5846,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3351,(R (R Z7449 u28 28) u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u74 Z573 74),Z4776,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1436,Z5410,Z1436,Z1436⟩,⟨Z2428,(R Z6796 u28 28),Z2428,Z2428⟩,⟨Z3668,Z7653,Z3668,Z3668⟩⟩,⟨⟨Z754,Z4948,Z754,Z754⟩,⟨(R u36 Z1726 36),Z5564,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2652,(R Z6922 u28 28),Z2652,Z2652⟩,⟨Z3995,Z7809,Z3995,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4191,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z4989 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,(R (R Z5605 u96 96) u120 120),Z1805,Z1805⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6970,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨Z285,(R Z4430 u96 96),Z285,Z285⟩,⟨Z1041,Z5266,Z1041,Z1041⟩,⟨(R u71 Z2007 71),Z5777,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R Z7287 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4662 u120 120),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u57 Z1248 57),(R Z5348 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z5871,Z2237,Z2237⟩,⟨Z3428,Z7503,Z3428,Z3428⟩⟩,⟨⟨Z621,(R Z4836 u96 96),Z621,Z621⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5438 u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2463,Z6826,Z2463,Z2463⟩,⟨Z3738,Z7731,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4263 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z890 u20 20),(R Z5195 u96 96),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5621 u96 96),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R Z2771 u125 125),(R (R Z6997 u28 28) u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4463 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1074,(R Z5289 u120 120),Z1074,Z1074⟩,⟨Z2058,Z5800,Z2058,Z2058⟩,⟨Z3211,(R Z7357 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u74 Z488 74),Z4696,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5381,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2291,Z6755,Z2291,Z2291⟩,⟨Z3503,Z7587,Z3503,Z3503⟩⟩,⟨⟨Z652,Z4881,Z652,Z652⟩,⟨Z1597,(R Z5500 u120 120),Z1597,Z1597⟩,⟨(R u57 Z2509 57),Z6851,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3823,(R Z7751 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4316,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z915,Z5214,Z915,Z915⟩,⟨Z1914,(R Z5638 u96 96),Z1914,Z1914⟩,⟨(R Z2875 u120 120),(R Z7178 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4587,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5308,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),Z5827,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7427,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z535,Z4734,Z535,Z535⟩,⟨Z1390,Z5398,Z1390,Z1390⟩,⟨(R (R Z2345 u110 110) u125 125),Z6776,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3610,Z7622,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),Z4923,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5520 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z6874 u44 44),Z2596,Z2596⟩,⟨Z3868,Z7781,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z194,Z4387,Z194,Z194⟩,⟨(R u84 Z1001 84),(R Z5236 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1957,Z5715,Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R Z7250 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4624,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z5331,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u44 44),Z5852,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3357,Z7456,Z3357,Z3357⟩⟩,⟨⟨Z577,(R Z4786 u96 96),Z577,Z577⟩,⟨Z1461,Z5414,Z1461,Z1461⟩,⟨Z2433,(R Z6802 u44 44),Z2433,Z2433⟩,⟨Z3674,Z7672,Z3674,Z3674⟩⟩,⟨⟨Z774,Z4952,Z774,Z774⟩,⟨Z1746,Z5572,Z1746,Z1746⟩,⟨Z2658,Z6926,Z2658,Z2658⟩,⟨Z4022,(R Z7823 u44 44),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4204 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5036,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u100 100),(R Z5609 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6976,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R Z4439 u96 96),Z290,Z290⟩,⟨Z1049,Z5271,Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z5783 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3056 121),Z7300,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u74 Z476 74),Z4671,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u121 Z1271 121),Z5363,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z6717,Z2241,Z2241⟩,⟨Z3443,(R Z7518 u44 44),Z3443,Z3443⟩⟩,⟨⟨Z629,Z4852,Z629,Z629⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5442 u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2485,(R Z6835 u44 44),Z2485,Z2485⟩,⟨Z3756,(R (R Z7737 u28 28) u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4280,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z5200,Z895,Z895⟩,⟨Z1894,(R Z5625 u96 96),Z1894,Z1894⟩,⟨Z2830,Z7010,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z324 71),Z4523,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,Z5293,Z1079,Z1079⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5808 u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7367,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u74 Z492 74),Z4704,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1364 u28 28),Z5385,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z6761,Z2295,Z2295⟩,⟨Z3524,(R Z7591 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u74 Z683 74),Z4885,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1602 u96 96),(R Z5507 u120 120),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2538 121),Z6856,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3830,(R Z7760 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4334,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),(R Z5219 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1922,(R Z5642 u96 96),Z1922,Z1922⟩,⟨(R u52 Z2885 52),Z7191,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4596,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5312,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z5836 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z7439,Z3319,Z3319⟩⟩,⟨⟨Z543,Z4746,Z543,Z543⟩,⟨(R u84 Z1422 84),Z5402,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2402,Z6785,Z2402,Z2402⟩,⟨Z3644,Z7631,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z739 71),Z4932,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z5548 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6901,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3882,(R Z7791 u44 44),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4396,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5240 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5740 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3018,(R Z7256 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z387,Z4635,Z387,Z387⟩,⟨(R u71 Z1174 71),Z5335,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2219,Z5856,Z2219,Z2219⟩,⟨Z3376,Z7463,Z3376,Z3376⟩⟩,⟨⟨(R u74 Z584 74),Z4799,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1487,Z5421,Z1487,Z1487⟩,⟨Z2440,Z6809,Z2440,Z2440⟩,⟨Z3707,(R Z7692 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z785,Z4968,Z785,Z785⟩,⟨Z1758,(R Z5578 u120 120),Z1758,Z1758⟩,⟨(R Z2662 u116 116),(R Z6936 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4031,(R Z7829 u44 44),Z4031,Z4031⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4059,(R Z7843 u44 44),(R u1 Z5 1)⟩,⟨(R Z805 u96 96),(R Z4980 u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1763,(R Z5585 u120 120),Z1763,Z1763⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6943,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨Z247,Z4408,Z247,Z247⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5245 u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1986 7),Z5753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),Z7266,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4647,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1205 u20 20),(R Z5341 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2224,(R Z5861 u120 120),Z2224,Z2224⟩,⟨Z3386,Z7471,Z3386,Z3386⟩⟩,⟨⟨Z590,(R Z4823 u120 120),Z590,Z590⟩,⟨(R (R Z1498 u94 94) u125 125),Z5429,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2448,Z6815,Z2448,Z2448⟩,⟨Z3715,Z7702,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4242 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z5044 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1822 36),(R (R Z5614 u96 96) u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2758,Z6987,Z2758,Z2758⟩⟩,⟨⟨Z295,(R Z4450 u96 96),Z295,Z295⟩,⟨Z1058,Z5278,Z1058,Z1058⟩,⟨(R u71 Z2023 71),Z5790,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3069,Z7331,Z3069,Z3069⟩⟩,⟨⟨(R u74 Z481 74),(R Z4683 u120 120),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u121 Z1280 121),Z5373,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2275,Z6722,Z2275,Z2275⟩,⟨Z3471,(R Z7548 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z641,Z4862,Z641,Z641⟩,⟨Z1566,Z5480,Z1566,Z1566⟩,⟨(R u128 Z2490 128),(R Z6843 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3763,(R Z7743 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4300,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z903 84),(R Z5205 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1900,(R Z5631 u96 96),Z1900,Z1900⟩,⟨Z2863,Z7022,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z329 71),Z4539,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,Z5298,Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z5816,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z3245 128),Z7391,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z514,(R Z4712 u120 120),Z514,Z514⟩,⟨Z1373,Z5391,Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6769 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,Z7598,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),Z4893,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5513 u96 96),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z6863,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3858,Z7769,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4355,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z5228,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,(R (R Z5647 u96 96) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z7211 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4610 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z5320,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z5843,Z2164,Z2164⟩,⟨Z3337,(R Z7445 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4771 u96 96),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1430,Z5407,Z1430,Z1430⟩,⟨Z2418,Z6790,Z2418,Z2418⟩,⟨Z3663,(R Z7647 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z748 71),Z4943,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z5556 u120 120),Z1712,Z1712⟩,⟨(R u52 Z2623 52),Z6912,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3976,Z7803,Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4103,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z810 u96 96),(R Z4986 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1791,(R Z5600 u96 96),Z1791,Z1791⟩,⟨(R u52 Z2677 52),(R Z6961 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z268,Z4419,Z268,Z268⟩,⟨Z1023,Z5261,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5765 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z7278,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4656,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5345 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2233,(R Z5867 u120 120),Z2233,Z2233⟩,⟨Z3424,(R Z7483 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z609,(R Z4833 u96 96),Z609,Z609⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5435 u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2452,Z6820,Z2452,Z2452⟩,⟨Z3733,(R Z7723 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4252,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z885 u20 20),(R Z5054 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5618 u96 96),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6994 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4456 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1070,Z5285,Z1070,Z1070⟩,⟨Z2044,Z5796,Z2044,Z2044⟩,⟨(R u128 Z3104 128),Z7348,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u74 Z485 74),Z4691,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u74 Z1317 74),Z5378,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2287,Z6751,Z2287,Z2287⟩,⟨Z3491,Z7577,Z3491,Z3491⟩⟩,⟨⟨Z649,(R Z4873 u120 120),Z649,Z649⟩,⟨Z1592,(R Z5496 u120 120),Z1592,Z1592⟩,⟨(R u128 Z2500 128),Z6848,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3805,(R Z7748 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4307,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R Z5209 u96 96),Z908,Z908⟩,⟨Z1908,(R (R Z5635 u96 96) u120 120),Z1908,Z1908⟩,⟨(R Z2872 u120 120),(R Z7027 u44 44),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4548,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1123 u94 94),(R Z5304 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3256,(R Z7413 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z519,(R Z4727 u120 120),Z519,Z519⟩,⟨Z1386,Z5395,Z1386,Z1386⟩,⟨Z2339,Z6773,Z2339,Z2339⟩,⟨Z3575,(R Z7614 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R Z4901 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5517 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6868,Z2560,Z2560⟩,⟨Z3863,Z7775,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4371 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),(R Z5232 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5651 u96 96) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R Z7244 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4619,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z5326,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5847 u120 120),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3352,(R Z7450 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z574 74),Z4778,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1440 84),Z5411,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2429,Z6797,Z2429,Z2429⟩,⟨Z3670,Z7659,Z3670,Z3670⟩⟩,⟨⟨Z758,(R Z4949 u120 120),Z758,Z758⟩,⟨Z1729,Z5567,Z1729,Z1729⟩,⟨Z2655,Z6923,Z2655,Z2655⟩,⟨Z3996,Z7818,Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4200,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4990 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,(R Z5606 u96 96),Z1808,Z1808⟩,⟨Z2719,(R Z6972 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z287,(R Z4435 u96 96),Z287,Z287⟩,⟨Z1044,Z5267,Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z5778,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3047 121),(R Z7289 u44 44),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u74 Z470 74),(R Z4663 u120 120),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u121 Z1265 121),(R (R Z5349 u96 96) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,(R Z5872 u120 120),Z2238,Z2238⟩,⟨Z3434,Z7505,Z3434,Z3434⟩⟩,⟨⟨Z623,(R Z4837 u96 96),Z623,Z623⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5439 u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6829 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3739,(R Z7733 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4264 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z891 84),Z5197,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R (R Z5622 u96 96) u120 120),Z1871,Z1871⟩,⟨Z2825,(R Z7000 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R Z4464 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1075,Z5290,Z1075,Z1075⟩,⟨Z2071,(R Z5804 u120 120),Z2071,Z2071⟩,⟨Z3231,(R (R Z7358 u28 28) u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u74 Z489 74),(R Z4699 u120 120),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1341,Z5382,Z1341,Z1341⟩,⟨(R Z2292 u100 100),Z6756,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3505,(R Z7588 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z654,Z4882,Z654,Z654⟩,⟨Z1598,Z5502,Z1598,Z1598⟩,⟨(R u57 Z2512 57),(R Z6852 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3824,(R Z7753 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4320 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z5215,Z917,Z917⟩,⟨Z1919,(R Z5639 u96 96),Z1919,Z1919⟩,⟨(R Z2876 u120 120),Z7179,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4592,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5309,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z5830,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7431,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z538,Z4737,Z538,Z538⟩,⟨Z1391,Z5399,Z1391,Z1391⟩,⟨(R (R Z2346 u110 110) u125 125),Z6780,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3613,(R Z7623 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),(R Z4924 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5539 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6875,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3875,(R Z7787 u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4388,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5237 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1963,Z5723,Z1963,Z1963⟩,⟨(R u121 Z2962 121),(R Z7252 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4628,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z5332,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u44 44),Z5853,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3372,(R Z7457 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z581,Z4793,Z581,Z581⟩,⟨Z1464,(R Z5415 u120 120),Z1464,Z1464⟩,⟨Z2434,Z6806,Z2434,Z2434⟩,⟨Z3675,Z7681,Z3675,Z3675⟩⟩,⟨⟨Z777,(R Z4953 u96 96),Z777,Z777⟩,⟨Z1755,(R Z5574 u120 120),Z1755,Z1755⟩,⟨Z2659,Z6927,Z2659,Z2659⟩,⟨Z4026,Z7824,Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4224,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5037,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u100 100),(R Z5610 u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6978 u44 44),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R Z4440 u96 96),Z291,Z291⟩,⟨Z1051,Z5273,Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z5784,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3057 121),(R Z7303 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u74 Z477 74),Z4672,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u121 Z1274 121),Z5366,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2269,Z6718,Z2269,Z2269⟩,⟨Z3445,(R Z7526 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z631,Z4853,Z631,Z631⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨(R u128 Z2486 128),(R Z6839 u28 28),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3758,(R Z7738 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4284,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z5201,Z897,Z897⟩,⟨Z1895,(R Z5626 u96 96),Z1895,Z1895⟩,⟨Z2836,(R Z7012 u44 44),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z325 71),Z4527,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,Z5294,Z1082,Z1082⟩,⟨(R Z2080 u120 120),Z5810,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7372,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4706,Z493,Z493⟩,⟨Z1368,Z5386,Z1368,Z1368⟩,⟨Z2310,Z6764,Z2310,Z2310⟩,⟨Z3545,(R Z7592 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u74 Z689 74),(R Z4886 u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1603 u96 96),Z5508,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2541 121),Z6857,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3833,(R Z7762 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4342,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z5221,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1923,(R Z5643 u96 96),Z1923,Z1923⟩,⟨Z2888,(R Z7192 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),Z4600,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5313,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,Z5837,Z2131,Z2131⟩,⟨Z3325,(R Z7440 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z544,Z4747,Z544,Z544⟩,⟨Z1423,Z5403,Z1423,Z1423⟩,⟨Z2404,Z6786,Z2404,Z2404⟩,⟨Z3645,(R Z7633 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z740 71),(R Z4934 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z5549,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6902,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3883,(R Z7793 u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4400,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5241 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5741,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z7260,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4636,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5336,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2220,(R Z5857 u120 120),Z2220,Z2220⟩,⟨Z3378,(R Z7464 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u74 Z585 74),(R Z4800 u96 96),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨Z1490,Z5422,Z1490,Z1490⟩,⟨Z2441,Z6810,Z2441,Z2441⟩,⟨Z3708,(R (R Z7693 u28 28) u44 44),Z3708,Z3708⟩⟩,⟨⟨Z788,Z4970,Z788,Z788⟩,⟨(R Z1759 u100 100),Z5579,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2663 u116 116),Z6937,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4038 u120 120),Z7831,(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4068,(R Z7845 u44 44),(R u1 Z6 1)⟩,⟨(R Z807 u96 96),(R Z4982 u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1764 u100 100),Z5586,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u52 Z2671 52),(R Z6949 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z261,(R Z4411 u120 120),Z261,Z261⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5246 u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1990 7),Z5757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),Z7267,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4648,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R Z5342 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2225,Z5862,Z2225,Z2225⟩,⟨Z3388,(R Z7479 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z591,Z4824,Z591,Z591⟩,⟨(R Z1499 u125 125),(R Z5432 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2449,Z6817,Z2449,Z2449⟩,⟨Z3716,(R Z7708 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4244 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,Z5045,Z859,Z859⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5615 u96 96),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2761,(R Z6988 u44 44),Z2761,Z2761⟩⟩,⟨⟨Z296,(R Z4451 u96 96),Z296,Z296⟩,⟨Z1060,Z5279,Z1060,Z1060⟩,⟨Z2030,Z5791,Z2030,Z2030⟩,⟨Z3071,(R Z7333 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u74 Z482 74),(R Z4684 u120 120),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1282,Z5374,Z1282,Z1282⟩,⟨Z2278,Z6725,Z2278,Z2278⟩,⟨Z3472,Z7549,Z3472,Z3472⟩⟩,⟨⟨Z644,Z4866,Z644,Z644⟩,⟨Z1579,Z5489,Z1579,Z1579⟩,⟨(R u128 Z2497 128),(R (R Z6844 u28 28) u44 44),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3782,(R (R Z7744 u28 28) u44 44),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4302 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z5206,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,(R Z5632 u96 96),Z1902,Z1902⟩,⟨Z2864,(R Z7023 u44 44),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z330 71),(R Z4542 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R Z5300 u120 120),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z3246 128),(R Z7401 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z515,Z4716,Z515,Z515⟩,⟨Z1375,Z5392,Z1375,Z1375⟩,⟨Z2332,Z6770,Z2332,Z2332⟩,⟨Z3569,Z7604,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),(R Z4895 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5514 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2550 121),Z6864,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3859,Z7771,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,(R Z4359 u120 120),Z141,Z141⟩,⟨Z958,Z5229,Z958,Z958⟩,⟨Z1937,(R Z5648 u96 96),Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z7217 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4611 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5322,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u74 Z2166 74),(R Z5844 u120 120),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3339,(R Z7446 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4773,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1434 84),Z5408,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2423,Z6794,Z2423,Z2423⟩,⟨Z3665,(R (R Z7648 u28 28) u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z749 71),Z4946,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1723 36),Z5557,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2632,(R Z6913 u44 44),Z2632,Z2632⟩,⟨Z3986,(R Z7804 u44 44),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4110 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4987 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,(R Z5601 u96 96),Z1802,Z1802⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6964,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨Z269,Z4420,Z269,Z269⟩,⟨Z1032,Z5262,Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z5774,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),(R Z7283 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4659,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5346 u96 96),Z1235,Z1235⟩,⟨Z2235,Z5868,Z2235,Z2235⟩,⟨Z3425,(R Z7491 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z615,(R Z4834 u96 96),Z615,Z615⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5436 u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2453,Z6822,Z2453,Z2453⟩,⟨Z3735,Z7724,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4259,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z886 u20 20),Z5193,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u36 Z1831 36),(R Z5619 u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6995 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4459 u96 96) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1072,Z5286,Z1072,Z1072⟩,⟨(R u36 Z2047 36),Z5797,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u128 Z3116 128),(R Z7353 u28 28),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R u74 Z486 74),Z4692,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u74 Z1322 74),(R Z5379 u120 120),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2289 u100 100),Z6752,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3500,(R Z7578 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z650,Z4875,Z650,Z650⟩,⟨Z1594,Z5497,Z1594,Z1594⟩,⟨(R Z2502 u110 110),Z6849,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3806,(R Z7749 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,Z5211,Z909,Z909⟩,⟨Z1909,(R Z5636 u96 96),Z1909,Z1909⟩,⟨(R Z2873 u120 120),Z7028,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z334,Z4551,Z334,Z334⟩,⟨(R (R Z1124 u94 94) u118 118),Z5305,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z5825 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,Z7414,Z3257,Z3257⟩⟩,⟨⟨Z522,(R Z4728 u120 120),Z522,Z522⟩,⟨Z1388,Z5396,Z1388,Z1388⟩,⟨(R (R Z2342 u110 110) u125 125),Z6774,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3579,Z7615,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R Z4902 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5518 u96 96) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2576 52),Z6869,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3864,Z7777,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4372 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z998 84),Z5233,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1951,(R Z5652 u96 96),Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z7248 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4620,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z5327 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R Z5850 u120 120),Z2189,Z2189⟩,⟨Z3353,(R Z7452 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u74 Z575 74),(R Z4781 u120 120),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R Z1443 u96 96),(R Z5412 u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2431,Z6799,Z2431,Z2431⟩,⟨Z3671,Z7667,Z3671,Z3671⟩⟩,⟨⟨Z770,Z4950,Z770,Z770⟩,⟨Z1743,Z5570,Z1743,Z1743⟩,⟨Z2656,Z6924,Z2656,Z2656⟩,⟨(R Z3998 u96 96),Z7820,(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4202 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z5018 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u100 100),(R Z5607 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2731,Z6973,Z2731,Z2731⟩⟩,⟨⟨Z288,(R Z4436 u96 96),Z288,Z288⟩,⟨Z1046,Z5269,Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5780 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),Z7295,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z472 74),(R Z4664 u120 120),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u121 Z1268 121),(R Z5350 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z6714,Z2239,Z2239⟩,⟨Z3437,(R Z7508 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z625,Z4849,Z625,Z625⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5440 u96 96) u120 120),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6830,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3752,(R Z7734 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z35,Z4272,Z35,Z35⟩,⟨(R u84 Z892 84),Z5198,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,(R Z5623 u96 96),Z1879,Z1879⟩,⟨Z2826,Z7003,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),(R Z4467 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,Z5291,Z1076,Z1076⟩,⟨(R (R Z2077 u100 100) u120 120),Z5805,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7359 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u74 Z490 74),(R Z4700 u120 120),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1358,Z5383,Z1358,Z1358⟩,⟨(R Z2293 u100 100),Z6758,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3517,(R Z7589 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u74 Z679 74),Z4883,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1600 u96 96),Z5505,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2518 57),Z6853,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3826,(R Z7754 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z5216,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1920,(R (R Z5640 u96 96) u120 120),Z1920,Z1920⟩,⟨Z2877,Z7185,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z338 7),Z4594,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R Z5310 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z5831,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7434 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z540,(R Z4738 u96 96),Z540,Z540⟩,⟨Z1392,(R Z5400 u120 120),Z1392,Z1392⟩,⟨(R Z2347 u125 125),(R Z6783 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3619,Z7626,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z733 71),Z4926,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z5540,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6878 u44 44),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3880,Z7788,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4391,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5238 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5730,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),(R (R Z7253 u28 28) u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4631,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),Z5333,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2216,(R Z5854 u120 120),Z2216,Z2216⟩,⟨Z3373,Z7460,Z3373,Z3373⟩⟩,⟨⟨Z582,Z4794,Z582,Z582⟩,⟨Z1484,(R Z5416 u120 120),Z1484,Z1484⟩,⟨Z2438,Z6807,Z2438,Z2438⟩,⟨Z3677,(R Z7688 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z779,Z4965,Z779,Z779⟩,⟨Z1756,Z5575,Z1756,Z1756⟩,⟨(R Z2660 u116 116),Z6929,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4028,Z7826,Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4228,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z5038,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,(R Z5611 u96 96),Z1817,Z1817⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6982 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z292,(R Z4443 u96 96),Z292,Z292⟩,⟨Z1053,(R Z5274 u120 120),Z1053,Z1053⟩,⟨(R u71 Z2019 71),(R Z5786 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),(R Z7310 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u74 Z478 74),Z4675,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u121 Z1276 121),(R Z5370 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,Z6719,Z2271,Z2271⟩,⟨Z3446,(R (R Z7527 u28 28) u44 44),Z3446,Z3446⟩⟩,⟨⟨Z632,(R Z4856 u120 120),Z632,Z632⟩,⟨Z1554,Z5468,Z1554,Z1554⟩,⟨Z2487,(R Z6840 u28 28),Z2487,Z2487⟩,⟨Z3759,(R Z7740 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4286,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,Z5202,Z899,Z899⟩,⟨Z1897,(R Z5627 u96 96),Z1897,Z1897⟩,⟨Z2850,Z7016,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z326 71),Z4532,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 Z1084 30),(R Z5295 u120 120),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5811 u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u128 Z3242 128),Z7382,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z496,Z4707,Z496,Z496⟩,⟨Z1369,(R Z5387 u120 120),Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),Z6766,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,(R (R Z7593 u28 28) u44 44),Z3546,Z3546⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4888,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1604 u96 96),(R Z5510 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2542 121),Z6858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3837,(R (R Z7763 u28 28) u44 44),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4343,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R Z5222 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,(R (R Z5644 u96 96) u120 120),Z1924,Z1924⟩,⟨(R u52 Z2897 52),Z7197,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4602,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R Z5314 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5840 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3326,Z7441,Z3326,Z3326⟩⟩,⟨⟨Z545,(R Z4748 u120 120),Z545,Z545⟩,⟨Z1424,Z5404,Z1424,Z1424⟩,⟨Z2407,Z6787,Z2407,Z2407⟩,⟨Z3647,Z7634,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),Z4935,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5550,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6907 u28 28),Z2613,Z2613⟩,⟨Z3884,Z7798,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4403,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5242 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5744 u120 120),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),(R Z7261 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4639 u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1182,(R Z5337 u120 120),Z1182,Z1182⟩,⟨Z2221,Z5858,Z2221,Z2221⟩,⟨Z3382,Z7468,Z3382,Z3382⟩⟩,⟨⟨(R u74 Z586 74),Z4807,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5424,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2443,Z6812,Z2443,Z2443⟩,⟨Z3710,(R Z7694 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z795,(R Z4976 u120 120),Z795,Z795⟩,⟨(R Z1760 u100 100),Z5580,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2664 u116 116),Z6939,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4042,(R Z7833 u44 44),Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4071 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u96 96),(R Z4984 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1765,(R Z5598 u96 96),Z1765,Z1765⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6950,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨Z262,(R Z4412 u120 120),Z262,Z262⟩,⟨(R (R u84 Z1021 84) u116 116),Z5258,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1992 7),(R Z5758 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),(R Z7274 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4652,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),(R Z5343 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2226,Z5864,Z2226,Z2226⟩,⟨Z3390,Z7480,Z3390,Z3390⟩⟩,⟨⟨Z597,Z4825,Z597,Z597⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5433 u96 96),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2450,Z6818,Z2450,Z2450⟩,⟨Z3719,(R Z7714 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4246,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,Z5049,Z864,Z864⟩,⟨(R u36 Z1825 36),(R Z5616 u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2764,(R Z6992 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z298,(R Z4452 u96 96),Z298,Z298⟩,⟨Z1064,Z5283,Z1064,Z1064⟩,⟨(R u36 Z2041 36),(R Z5793 u120 120),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7338,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u74 Z483 74),Z4686,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1288,Z5375,Z1288,Z1288⟩,⟨Z2280,(R Z6727 u44 44),Z2280,Z2280⟩,⟨Z3488,(R Z7568 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z646,Z4868,Z646,Z646⟩,⟨Z1590,Z5493,Z1590,Z1590⟩,⟨Z2498,(R Z6845 u28 28),Z2498,Z2498⟩,⟨Z3801,(R Z7745 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4304 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z5207,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1903,(R Z5633 u96 96),Z1903,Z1903⟩,⟨Z2865,Z7024,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z331 71),(R Z4543 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,Z5301,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z5818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z3247 128),Z7402,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z517,Z4720,Z517,Z517⟩,⟨Z1379,Z5393,Z1379,Z1379⟩,⟨Z2334,Z6771,Z2334,Z2334⟩,⟨Z3570,Z7612,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),Z4896,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5515 u96 96),Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z6865 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3860,(R Z7772 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4364,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z961,Z5230,Z961,Z961⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5649 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7228 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4614,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5323,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u74 Z2171 74),Z5845,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3341,(R Z7448 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4774,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u84 Z1435 84),(R Z5409 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2427,Z6795,Z2427,Z2427⟩,⟨Z3666,(R Z7651 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z751 71),Z4947,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1724 36),Z5558,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2651,Z6920,Z2651,Z2651⟩,⟨Z3990,(R Z7808 u44 44),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z4988 u96 96) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,(R Z5604 u96 96),Z1803,Z1803⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6965,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨Z270,(R Z4427 u96 96),Z270,Z270⟩,⟨Z1038,(R Z5265 u120 120),Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R Z5776 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),Z7284,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u74 Z467 74),Z4660,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u57 Z1239 57),(R Z5347 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,(R Z5869 u120 120),Z2236,Z2236⟩,⟨Z3427,(R Z7502 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z620,(R (R Z4835 u96 96) u120 120),Z620,Z620⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5437 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2454,Z6823,Z2454,Z2454⟩,⟨Z3737,(R Z7729 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4260,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),Z5194,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5620 u96 96),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6996 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4460 u96 96) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1073,Z5287,Z1073,Z1073⟩,⟨Z2054,(R Z5799 u120 120),Z2054,Z2054⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7355 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u74 Z487 74),Z4695,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u74 Z1328 74),Z5380,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R Z2290 u100 100),(R Z6754 u28 28),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3501,Z7581,Z3501,Z3501⟩⟩,⟨⟨Z651,Z4876,Z651,Z651⟩,⟨Z1595,Z5498,Z1595,Z1595⟩,⟨Z2507,Z6850,Z2507,Z2507⟩,⟨Z3808,(R (R Z7750 u28 28) u44 44),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4311,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z910,Z5212,Z910,Z910⟩,⟨Z1911,(R Z5637 u96 96),Z1911,Z1911⟩,⟨(R Z2874 u120 120),Z7035,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4571,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5307 u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),Z5826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3263 u125 125),(R Z7419 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z529,Z4732,Z529,Z529⟩,⟨Z1389,Z5397,Z1389,Z1389⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6775 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3608,Z7617,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),Z4921,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5519 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6871,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3866,(R Z7778 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4379,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z999 84),Z5234,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1954,(R Z5714 u120 120),Z1954,Z1954⟩,⟨(R u121 Z2957 121),(R Z7249 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4623,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),Z5330,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R Z5851 u120 120),Z2207,Z2207⟩,⟨Z3355,Z7454,Z3355,Z3355⟩⟩,⟨⟨(R u74 Z576 74),Z4783,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1447,Z5413,Z1447,Z1447⟩,⟨Z2432,Z6800,Z2432,Z2432⟩,⟨Z3672,Z7668,Z3672,Z3672⟩⟩,⟨⟨Z771,Z4951,Z771,Z771⟩,⟨Z1744,Z5571,Z1744,Z1744⟩,⟨Z2657,Z6925,Z2657,Z2657⟩,⟨Z4014,Z7822,Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4203 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z5019,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u100 100),(R Z5608 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2735,Z6975,Z2735,Z2735⟩⟩,⟨⟨Z289,(R Z4438 u96 96),Z289,Z289⟩,⟨Z1047,Z5270,Z1047,Z1047⟩,⟨(R u71 Z2013 71),Z5781,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3055 121),(R Z7297 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u74 Z473 74),Z4666,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u121 Z1270 121),(R Z5351 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z6715,Z2240,Z2240⟩,⟨Z3439,Z7513,Z3439,Z3439⟩⟩,⟨⟨Z628,Z4850,Z628,Z628⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5441 u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6833,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3754,(R Z7736 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4274,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),Z5199,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1893,(R Z5624 u96 96),Z1893,Z1893⟩,⟨Z2827,Z7008,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z322 71),(R Z4468 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,Z5292,Z1077,Z1077⟩,⟨(R Z2078 u100 100),Z5806,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7365,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u74 Z491 74),Z4703,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1363 u28 28),Z5384,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2294 u100 100),(R Z6760 u44 44),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3519,(R Z7590 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z680,Z4884,Z680,Z680⟩,⟨(R Z1601 u96 96),(R Z5506 u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2535 121),Z6855,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3827,(R (R Z7759 u28 28) u44 44),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4330,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z5218,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1921,(R Z5641 u96 96),Z1921,Z1921⟩,⟨(R u52 Z2884 52),Z7190,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4595,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R Z5311 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z5835 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 (R (R Z3315 u96 96) u120 120) 128),Z7437,(R u128 (R (R Z3315 u96 96) u120 120) 128),(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩⟩,⟨⟨Z541,Z4745,Z541,Z541⟩,⟨Z1393,Z5401,Z1393,Z1393⟩,⟨Z2401,Z6784,Z2401,Z2401⟩,⟨Z3620,(R Z7627 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z736 71),Z4931,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z5546,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6882,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3881,Z7790,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4392,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5239 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1973 u118 118),Z5736,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7254 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z386,Z4632,Z386,Z386⟩,⟨(R u71 Z1172 71),Z5334,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2217,Z5855,Z2217,Z2217⟩,⟨Z3375,Z7461,Z3375,Z3375⟩⟩,⟨⟨(R u74 Z583 74),(R Z4796 u120 120),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1485,(R Z5418 u96 96),Z1485,Z1485⟩,⟨Z2439,(R Z6808 u28 28),Z2439,Z2439⟩,⟨Z3696,(R Z7690 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z780,(R Z4966 u96 96),Z780,Z780⟩,⟨Z1757,Z5576,Z1757,Z1757⟩,⟨(R Z2661 u116 116),Z6931,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4030,(R Z7827 u44 44),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4235,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R Z5039 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1819 36),(R Z5612 u96 96),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6983,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4444 u96 96),Z293,Z293⟩,⟨Z1054,Z5275,Z1054,Z1054⟩,⟨(R u71 Z2021 71),(R Z5787 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),(R Z7322 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z479 74),Z4676,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u121 Z1277 121),Z5371,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2272,Z6720,Z2272,Z2272⟩,⟨Z3447,Z7534,Z3447,Z3447⟩⟩,⟨⟨Z635,Z4857,Z635,Z635⟩,⟨Z1557,(R Z5470 u120 120),Z1557,Z1557⟩,⟨(R u128 Z2488 128),(R Z6841 u28 28),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3760,(R Z7741 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4288,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z5203,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1898,(R (R Z5629 u96 96) u120 120),Z1898,Z1898⟩,⟨Z2851,(R Z7018 u44 44),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z327 71),Z4535,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,Z5296,Z1088,Z1088⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5814 u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u128 Z3243 128),Z7383,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z499,Z4708,Z499,Z499⟩,⟨Z1370,Z5389,Z1370,Z1370⟩,⟨(R (R Z2318 u46 46) u61 61),Z6767,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z705,(R Z4891 u120 120),Z705,Z705⟩,⟨Z1605,(R Z5511 u96 96),Z1605,Z1605⟩,⟨(R u121 Z2544 121),(R Z6859 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3840,(R (R Z7765 u28 28) u44 44),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4350,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),Z5224,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1925,(R Z5645 u96 96),Z1925,Z1925⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7198 u44 44),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4603,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z5317,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),Z5841,(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3328,Z7443,Z3328,Z3328⟩⟩,⟨⟨Z546,Z4750,Z546,Z546⟩,⟨(R u84 Z1428 84),(R Z5405 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2412,Z6788,Z2412,Z2412⟩,⟨Z3649,Z7636,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),Z4938,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5551,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2619 52),Z6909,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3885,(R Z7799 u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4404,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5243 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1977,(R Z5750 u120 120),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7262,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4640 u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1197,Z5338,Z1197,Z1197⟩,⟨Z2222,Z5859,Z2222,Z2222⟩,⟨Z3384,Z7469,Z3384,Z3384⟩⟩,⟨⟨(R u74 Z587 74),Z4812,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5425,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2444,Z6813,Z2444,Z2444⟩,⟨Z3712,(R Z7696 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z797,Z4977,Z797,Z797⟩,⟨(R Z1761 u100 100),Z5582,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2665,Z6940,Z2665,Z2665⟩,⟨Z4044,Z7834,Z4044,Z4044⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29977 ok29977)
