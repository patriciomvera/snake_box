import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s21138 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125356405981236) (lf 155653) (lf 155653)) (node (lf 16040468655) (lf 108858631045140) (lf 16040468655) (lf 16040468655)) (lf 1679505) (lf 16577847487)) (node (node (lf 113261375897744) (lf 8855401024664405458996) (lf 113261375897744) (lf 113261375897744)) (node (lf 9076653869361651925158) (lf 7453367399271520305184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1117012018962530504) (lf 3211569)) (node (node (lf 18143888236557) (lf 909801896485748744) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222547104) (lf 7305766438277950718008) (lf 104466222547104) (lf 104466222547104)) (lf 131407143526599) (lf 3441003)) (node (node (lf 810742502000967812) (lf 7453205258689818394636) (lf 810742502000967812) (lf 810742502000967812)) (lf 48933166948361) (lf 16175194287) (lf 131953610063926))) (node (node (node (lf 2483101701) (lf 131954818023496) (lf 2483101701) (lf 2483101701)) (node (lf 16174686353) (lf 7305739397988488773654) (lf 16174686353) (lf 16174686353)) (lf 14295916739) (lf 3227913)) (node (node (lf 1319057) (lf 8855392020763685584954) (lf 1319057) (lf 1319057)) (node (lf 105016045559979) (lf 7969786163542802956324) (lf 105016045559979) (lf 105016045559979)) (lf 1810645) (lf 3522875)) (node (node (lf 6375596059) (lf 747672311913824264) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 972885278631592004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500755017) (lf 3375481)) (node (node (lf 1035927981531652258) (lf 828739304229896204) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12175256455500821782594) (lf 811091) (lf 117661971955796))) (node (node (node (lf 145140366778372) (lf 126459138850916) (lf 145140366778372) (lf 145140366778372)) (node (lf 1482805) (lf 7305631313796454940698) (lf 1482805) (lf 1482805)) (lf 9003002018649834406084) (lf 3195157)) (node (node (lf 1237015) (lf 8486484176279750525014) (lf 1237015) (lf 1237015)) (node (lf 1548461) (lf 7453340380972290916390) (lf 1548461) (lf 1548461)) (lf 6913040483) (lf 3408201)) (node (node (lf 10805829789) (lf 8781559980984648679432) (lf 10805829789) (lf 10805829789)) (lf 125908377182341) (lf 131407546245291) (lf 116558702215196)) (node (node (lf 26941055082509) (lf 882790193923571732) (lf 26941055082509) (lf 26941055082509)) (lf 15906480331) (lf 2007269) (lf 136354743648356))) (node (node (node (lf 918828891648401540) (lf 8855491092258906521644) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424767508519) (lf 909811793433018394) (lf 65424767508519) (lf 65424767508519)) (lf 972895731106496662) (lf 3293473)) (node (node (lf 32437673615379) (lf 1103492971728814136) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564847) (lf 7969903260431649685546) (lf 1564847) (lf 1564847)) (lf 1603336999258325028) (lf 3473755)) (node (node (lf 15235080355) (lf 76972122341388) (lf 15235080355) (lf 15235080355)) (lf 12027736550504451858498) (lf 16175177901) (lf 1785946)) (node (node (lf 8707709974640019669132) (lf 891806189405683732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7449862223) (lf 2023607) (lf 8412526031313100505116)))) (node (node (node (node (lf 548899) (lf 109963377180726) (lf 548899) (lf 548899)) (node (lf 12819226791) (lf 6980091924) (lf 12819226791) (lf 12819226791)) (lf 16174882961) (lf 1949886)) (node (node (lf 3288473613) (lf 8855274924974350483510) (lf 3288473613) (lf 3288473613)) (node (lf 171527639580724) (lf 891800693458386976) (lf 171527639580724) (lf 171527639580724)) (lf 1558295504352788506) (lf 3391797)) (node (node (lf 121506840682637) (lf 7453160220494521352200) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 7453376419664914595896) (lf 4765294659) (lf 4765294659)) (lf 135805726941351) (lf 3244399)) (node (node (lf 1026919682631049348) (lf 7969732107153134878732) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13490512069) (lf 16040911055) (lf 116561655005256))) (node (node (node (lf 4630618117) (lf 131955086458956) (lf 4630618117) (lf 4630618117)) (node (lf 3959857203) (lf 7969849206241004863510) (lf 3959857203) (lf 3959857203)) (lf 14430134419) (lf 3178765)) (node (node (lf 1812111379) (lf 8855355999663247949896) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 7453340379872779288612) (lf 105015911276699) (lf 105015911276699)) (lf 14832803997) (lf 3277119)) (node (node (lf 10805829787) (lf 7453277314084833198088) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128323) (lf 972886378143219782) (lf 46734412128323) (lf 46734412128323)) (lf 66528037642313) (lf 3539321)) (node (node (lf 10994736881380318609451) (lf 7453376395475658784780) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 129207314784459) (lf 2023669) (lf 136353669906516))) (node (node (node (lf 109960827576452) (lf 128658296356966) (lf 109960827576452) (lf 109960827576452)) (node (lf 1387137825643986964) (lf 7453223280784909303834) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1098999269854716100) (lf 3277079)) (node (node (lf 10256777044239291965458) (lf 8855491115348650704982) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12684992669) (lf 909818390502785062) (lf 12684992669) (lf 12684992669)) (lf 15504023779) (lf 3342667)) (node (node (lf 1319057) (lf 693631310173995020) (lf 1319057) (lf 1319057)) (lf 8412670170696942895236) (lf 129207851638955) (lf 126454307012636)) (node (node (lf 103915460059301) (lf 84669374873620) (lf 103915460059301) (lf 103915460059301)) (lf 15906480325) (lf 8121147495) (lf 131957099724906))) (node (node (node (lf 385041) (lf 8043600170231632674868) (lf 385041) (lf 385041)) (node (lf 101717107957927) (lf 7453223284083444187168) (lf 101717107957927) (lf 101717107957927)) (lf 1777753) (lf 3211559)) (node (node (lf 10404369013426501148690) (lf 5682227753418909384712) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12819341497) (lf 972870984980430890) (lf 12819341497) (lf 12819341497)) (lf 1099008066820260036) (lf 3318163)) (node (node (lf 55528357404707) (lf 7305586270103599759372) (lf 55528357404707) (lf 55528357404707)) (lf 1035941177416278210) (lf 8855504637150434525356) (lf 1966192)) (node (node (lf 3288719399) (lf 891813885987192852) (lf 3288719399) (lf 3288719399)) (lf 13893198023) (lf 2039929) (lf 8486322014807327686684)))) (node (node (node (node (lf 1597573) (lf 125356808634426) (lf 1597573) (lf 1597573)) (node (lf 1369121227842879504) (lf 720658410059857942) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6107603027) (lf 3195139)) (node (node (lf 9731940489) (lf 8486466144289054965814) (lf 9731940489) (lf 9731940489)) (node (lf 16711622837) (lf 8781559994178788212768) (lf 16711622837) (lf 16711622837)) (lf 120960977617050) (lf 3408183)) (node (node (lf 990895282853224588) (lf 7305631303900850290696) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13356277955) (lf 882809987549134910) (lf 13356277955) (lf 13356277955)) (lf 1108016365720846502) (lf 3342703)) (node (node (lf 1324114368627269666) (lf 7453250294686092181516) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 13490512009) (lf 62129856913457) (lf 128656283091016))) (node (node (node (lf 13221568645) (lf 136353669906516) (lf 13221568645) (lf 13221568645)) (node (lf 12148170915) (lf 891795195900248086) (lf 12148170915) (lf 12148170915)) (lf 1744981) (lf 3293453)) (node (node (lf 14161207443) (lf 8855401035659521736776) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844155546) (lf 891802893152731172) (lf 855787295844155546) (lf 855787295844155546)) (lf 1576312102422495262) (lf 3457347)) (node (node (lf 12819095707) (lf 7453340364479616499720) (lf 12819095707) (lf 12819095707)) (lf 55531042054213) (lf 13282196226605860028488) (lf 3383707)) (node (node (lf 1053937981860438178) (lf 8781559983183671934988) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1053962173263995074) (lf 2023651) (lf 128657222615126))) (node (node (node (lf 42334217805837) (lf 136355146301546) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098979476296319140) (lf 792718203792261146) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 48934106488855) (lf 3195163)) (node (node (lf 100066162565266) (lf 134699569807372) (lf 100066162565266) (lf 100066162565266)) (node (lf 1432179320012783646) (lf 7453277332776530870314) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 15772475619) (lf 3424597)) (node (node (lf 2886000675) (lf 765688905285664780) (lf 2886000675) (lf 2886000675)) (lf 56629748359235) (lf 1062978719843958954) (lf 1409068)) (node (node (lf 103915728511117) (lf 909815090625380372) (lf 103915728511117) (lf 103915728511117)) (lf 121509793800333) (lf 7986798647) (lf 116558702215196))) (node (node (node (lf 647215) (lf 8633913994989921583156) (lf 647215) (lf 647215)) (node (lf 101717107859607) (lf 7453250305681208459296) (lf 101717107859607) (lf 101717107859607)) (lf 66526426865737) (lf 3326247)) (node (node (lf 120409073868947) (lf 630578721601978376) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308705) (lf 7453367408067613327408) (lf 12819308705) (lf 12819308705)) (lf 1099008066820014244) (lf 3424613)) (node (node (lf 10773348923200854310916) (lf 7010456379322219577356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1646665) (lf 13503521126143666995246) (lf 131952938975276)) (node (node (lf 4228243499) (lf 909831583300042772) (lf 4228243499) (lf 4228243499)) (lf 1695949) (lf 136905708437720) (lf 9150485866255372320796)))) (node (node (node (node (lf 106663500726404) (lf 116561655005256) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702701) (lf 7453232285785140805654) (lf 11879702701) (lf 11879702701)) (lf 5839151123) (lf 3318163)) (node (node (lf 10805715081) (lf 8855473083357955145782) (lf 10805715081) (lf 10805715081)) (node (lf 32439015923739) (lf 7453250307880231714852) (lf 32439015923739) (lf 32439015923739)) (lf 1810651) (lf 3359035)) (node (node (lf 4228128799) (lf 7453223270889304653832) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 8781560010671462629438) (lf 13624729795) (lf 13624729795)) (lf 62129454243941) (lf 3424627)) (node (node (lf 100067236438178) (lf 7969786150348663422988) (lf 100067236438178) (lf 100067236438178)) (lf 119310502109321) (lf 132507124990128) (lf 117661435084876))) (node (node (node (lf 1122313) (lf 126458467762266) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 972859989864153110) (lf 12282388627) (lf 12282388627)) (lf 1531270608053633044) (lf 3260687)) (node (node (lf 46732801187861) (lf 8855491109851092566092) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107381) (lf 7305739406784581795878) (lf 12685107381) (lf 12685107381)) (lf 1810649) (lf 3227975)) (node (node (lf 1297054836638056464) (lf 7453376393276635529224) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 125907840311491) (lf 1630363545429098570) (lf 100066027552796)) (node (node (lf 1417261) (lf 909809593067159572) (lf 1417261) (lf 1417261)) (lf 182524098199620) (lf 1859763) (lf 128657491050586))) (node (node (node (lf 95118293082253) (lf 8855247897879028072492) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772796967) (lf 7969876230037792391194) (lf 31339772796967) (lf 31339772796967)) (lf 119311441649815) (lf 3178785)) (node (node (lf 963870386419851410) (lf 1103492970386636836) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325103) (lf 7453340383171314171946) (lf 12819325103) (lf 12819325103)) (lf 55531981545509) (lf 3277145)) (node (node (lf 11476967587) (lf 882782497342128140) (lf 11476967587) (lf 11476967587)) (lf 47834057990211) (lf 15906726093) (lf 1638472)) (node (node (lf 6936768500368374268044) (lf 909817289648668692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6375989323) (lf 16712130775) (lf 131951865233436))) (node (node (node (lf 1695889) (lf 8855355988668131672116) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 7453313356075991760928) (lf 105015642742935) (lf 105015642742935)) (lf 136903762043081) (lf 3260715)) (node (node (lf 981886983818403986) (lf 747672307484491784) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685025441) (lf 7969903263730184568880) (lf 12685025441) (lf 12685025441)) (lf 65427989127207) (lf 3457383)) (node (node (lf 125906229436579) (lf 7969687071156861091852) (lf 125906229436579) (lf 125906229436579)) (lf 57730333745223) (lf 132507192090855) (lf 126455917625396)) (node (node (lf 7449600047) (lf 107759119400980) (lf 7449600047) (lf 7449600047)) (lf 1974479) (lf 1941725) (lf 125355869110316))))) (node (node (node (node (node (lf 286725) (lf 128654940913716) (lf 286725) (lf 286725)) (node (lf 11745452199) (lf 972888576092618772) (lf 11745452199) (lf 11745452199)) (lf 16174915729) (lf 2015470)) (node (node (lf 1187857) (lf 8412697181293080428596) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 7969876233336327274528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1794139) (lf 3244337)) (node (node (lf 15944730714125) (lf 74773099085832) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465954111648) (lf 7453340390867895566392) (lf 104465954111648) (lf 104465954111648)) (lf 131407143526567) (lf 3457387)) (node (node (lf 1026919682631049378) (lf 7969714092754625363980) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 57729259970569) (lf 16040943847) (lf 136351656640566))) (node (node (node (lf 4630585349) (lf 136352864600136) (lf 4630585349) (lf 4630585349)) (node (lf 1080961229026328720) (lf 7453313350578433622038) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14295916691) (lf 3260681)) (node (node (lf 1450129) (lf 8412679170193105797178) (lf 1450129) (lf 1450129)) (node (lf 103916399648923) (lf 792723701350400036) (lf 103916399648923) (lf 103916399648923)) (lf 1810637) (lf 3162431)) (node (node (lf 4228112407) (lf 7305676339897124077576) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 107759119614020) (lf 1613893) (lf 1613893)) (lf 66528037642341) (lf 3408249)) (node (node (lf 1400875) (lf 7453340366678639755276) (lf 1400875) (lf 1400875)) (lf 12175328519692063703115) (lf 811059) (lf 126458065109076))) (node (node (node (lf 145140366835721) (lf 128658162139236) (lf 145140366835721) (lf 145140366835721)) (node (lf 31339638464533) (lf 7453205266386399789082) (lf 31339638464533) (lf 31339638464533)) (lf 1098999269854716114) (lf 3227925)) (node (node (lf 1252030385236402194) (lf 8855419057754612645974) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1548445) (lf 7969849215037097885734) (lf 1548445) (lf 1548445)) (lf 7181475939) (lf 3457353)) (node (node (lf 1319071) (lf 972852293282758664) (lf 1319071) (lf 1319071)) (lf 8412670172896167502018) (lf 131407411962059) (lf 117658213859356)) (node (node (lf 1351104630041640972) (lf 891797393312530452) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 13758980237) (lf 2007253) (lf 128658296356966))) (node (node (node (lf 918828892453732493) (lf 7379517383576880857140) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 34638307581975) (lf 909811794104107034) (lf 34638307581975) (lf 34638307581975)) (lf 1108004270019068054) (lf 3195173)) (node (node (lf 50031738740763) (lf 134702523285560) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564831) (lf 909820589526040618) (lf 1564831) (lf 1564831)) (lf 1603338648727093284) (lf 3490139)) (node (node (lf 12013887651) (lf 76972793430028) (lf 12013887651) (lf 12013887651)) (lf 12027736550504854519879) (lf 15906676941) (lf 1867876)) (node (node (lf 8707709976289488437388) (lf 909820588183601172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1695947) (lf 16577781975) (lf 6863008536317934354460)))) (node (node (node (node (lf 1161964990027153412) (lf 117659958689846) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040452263) (lf 7453178242589612261398) (lf 16040452263) (lf 16040452263)) (lf 1974417) (lf 991345)) (node (node (lf 2214731785) (lf 7896107283534492270646) (lf 2214731785) (lf 2214731785)) (node (lf 171531867463734) (lf 891800694129475616) (lf 171531867463734) (lf 171531867463734)) (lf 121510733373595) (lf 3473717)) (node (node (lf 846764701413228684) (lf 675614717875765256) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5033730115) (lf 909828286778523704) (lf 5033730115) (lf 5033730115)) (lf 131407143297191) (lf 3260783)) (node (node (lf 30239724199971) (lf 738667311682322444) (lf 30239724199971) (lf 30239724199971)) (lf 119310502125765) (lf 16040911023) (lf 117661166649416))) (node (node (node (lf 2483200005) (lf 136353133035596) (lf 2483200005) (lf 2483200005)) (node (lf 3959873587) (lf 7453367393773962166294) (lf 3959873587) (lf 3959873587)) (lf 14698569923) (lf 3195149)) (node (node (lf 1812127763) (lf 9150503904843137646664) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 7453367401470543560740) (lf 105015911211163) (lf 105015911211163)) (lf 14832738461) (lf 3309887)) (node (node (lf 10805829783) (lf 792708308187611144) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 108858631241798) (lf 55531042021443) (lf 55531042021443)) (lf 13282196226605860044900) (lf 3187075)) (node (node (lf 10994736881380318601250) (lf 891789699013197836) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 981897982156300482) (lf 2007267) (lf 119861129461846))) (node (node (node (lf 13422895236) (lf 131956831289446) (lf 13422895236) (lf 13422895236)) (node (lf 101716973740197) (lf 7453232287984164061210) (lf 101716973740197) (lf 101716973740197)) (lf 1761367) (lf 3293463)) (node (node (lf 100615985488019) (lf 8855491117547673960538) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 909818391173873702) (lf 1564735) (lf 1564735)) (lf 15772459235) (lf 3391821)) (node (node (lf 1335331) (lf 720652908340871180) (lf 1335331) (lf 1335331)) (lf 8412670172896167501956) (lf 1071986469458690250) (lf 128653330300956)) (node (node (lf 130303739125925) (lf 855771894291628052) (lf 130303739125925) (lf 130303739125925)) (lf 13758931085) (lf 8121147479) (lf 136355146301546))) (node (node (node (lf 647185) (lf 8412535051706494795828) (lf 647185) (lf 647185)) (node (lf 101717107957911) (lf 7305658338692754096160) (lf 101717107957911) (lf 101717107957911)) (lf 48934106603593) (lf 3227943)) (node (node (lf 120407194837147) (lf 5903588682303826657288) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819341489) (lf 7453313364872084783152) (lf 12819341489) (lf 12819341489)) (lf 1099008066820260004) (lf 3342687)) (node (node (lf 55528894341157) (lf 7453160222693544607756) (lf 55528894341157) (lf 55528894341157)) (lf 1035945575462789314) (lf 1957999) (lf 2031736)) (node (node (lf 4228259887) (lf 909828284765110292) (lf 4228259887) (lf 4228259887)) (lf 16040714443) (lf 66527500640313) (lf 8855256896282189807644)))) (node (node (node (node (lf 1335443) (lf 128655343566906) (lf 1335443) (lf 1335443)) (node (lf 11216124826914795126800) (lf 720658410730946582) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5704933443) (lf 3227907)) (node (node (lf 10805715085) (lf 8855401025763917086774) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475188) (lf 972865487422292000) (lf 136351858475188) (lf 136351858475188)) (lf 120960977551514) (lf 3424567)) (node (node (lf 1302559) (lf 7453205256490795139080) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 7453376422963449479230) (lf 13624713411) (lf 13624713411)) (lf 1071983720075411622) (lf 3482023)) (node (node (lf 1324114369164197927) (lf 7969759128750899150860) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 119310502125705) (lf 16175194349) (lf 131954818023496))) (node (node (node (lf 11074117765) (lf 125358687682646) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 891795196571336726) (lf 12148170899) (lf 12148170899)) (lf 48933972254741) (lf 3162383)) (node (node (lf 12013756563) (lf 8855419050058031251528) (lf 12013756563) (lf 12013756563)) (node (lf 846779546229620890) (lf 90166933569572) (lf 846779546229620890) (lf 846779546229620890)) (lf 1576312102422429726) (lf 3195205)) (node (node (lf 12819095703) (lf 7453367386077380771848) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 1925227) (lf 1277980)) (node (node (lf 1053944579064430763) (lf 972854492306014220) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1053962173398212802) (lf 2023635) (lf 131955757547606))) (node (node (node (lf 9887652997286160605188) (lf 136355548954736) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1098981675319574692) (lf 7453313352777456877594) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 52232641372183) (lf 3244315)) (node (node (lf 117658348609682) (lf 134703730999316) (lf 117658348609682) (lf 117658348609682)) (node (lf 1432179319744348190) (lf 7969786166841337839658) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 15504007363) (lf 3473749)) (node (node (lf 3422871587) (lf 792710503452540940) (lf 3422871587) (lf 3422871587)) (lf 47834058006599) (lf 1071985919098699946) (lf 1474612)) (node (node (lf 130304007577741) (lf 972865486348091412) (lf 130304007577741) (lf 130304007577741)) (lf 130305886822541) (lf 7986667575) (lf 119857237147676))) (node (node (node (lf 1216014783430770704) (lf 8855274923874838855732) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 135802102669479) (lf 7453277327278972731424) (lf 135802102669479) (lf 135802102669479)) (lf 1549304248486510664) (lf 3162411)) (node (node (lf 837756402579759250) (lf 675614712372822024) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819243169) (lf 7969876242132420296752) (lf 12819243169) (lf 12819243169)) (lf 1892455) (lf 3457381)) (node (node (lf 10773348927598900822020) (lf 7231817308207136849932) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 48933166964805) (lf 110620845065368920025317422) (lf 109963242962996)) (node (node (lf 7449468971) (lf 104460584468500) (lf 7449468971) (lf 7449468971)) (lf 16174932173) (lf 136905708437688) (lf 8855392004271011168284)))) (node (node (node (node (lf 1089541) (lf 117661166649416) (lf 1089541) (lf 1089541)) (node (lf 16174686383) (lf 7969741119849947774998) (lf 16174686383) (lf 16174686383)) (lf 6107586627) (lf 3547567)) (node (node (lf 11879456905) (lf 8855491097756464660534) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814629418) (lf 7969759141945038684196) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 14832853205) (lf 3391803)) (node (node (lf 6375612447) (lf 7231871349203642138632) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 7969885260326791331908) (lf 14161600707) (lf 14161600707)) (lf 66527500755045) (lf 3473779)) (node (node (lf 126455515504802) (lf 792710507210866700) (lf 126455515504802) (lf 126455515504802)) (lf 14564270217) (lf 974947) (lf 126457528238156))) (node (node (node (lf 145136608681988) (lf 128657491050586) (lf 145136608681988) (lf 145136608681988)) (node (lf 12550824099) (lf 82470352175126) (lf 12550824099) (lf 12550824099)) (lf 1531272257522401300) (lf 3293455)) (node (node (lf 10182836931262867980292) (lf 8855401042256591503444) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685107373) (lf 7453313359374526644262) (lf 12685107373) (lf 12685107373)) (lf 1810593) (lf 3260743)) (node (node (lf 158331889238044) (lf 7969885227341442498568) (lf 158331889238044) (lf 158331889238044)) (lf 125908377182403) (lf 1630363545429098538) (lf 102265050841116)) (node (node (lf 26941055131685) (lf 82469680496660) (lf 26941055131685) (lf 26941055131685)) (lf 1495237412451287052) (lf 1728691) (lf 136354072559706))) (node (node (node (lf 95118293049477) (lf 8855256905078282829868) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638441930791) (lf 882790196339834906) (lf 34638441930791) (lf 34638441930791)) (lf 118211661586583) (lf 3211553)) (node (node (lf 1269787) (lf 1103492970520854566) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 7453367404769078444074) (lf 12819325087) (lf 12819325087)) (lf 57731139018789) (lf 3359067)) (node (node (lf 15235063971) (lf 891789696731086860) (lf 15235063971) (lf 15235063971)) (lf 56630151012419) (lf 15906726061) (lf 1671244)) (node (node (lf 8707709976289488486564) (lf 765703198936973332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449731147) (lf 16712130743) (lf 136349911810076))) (node (node (node (lf 1433759) (lf 8412670159695316156468) (lf 1433759) (lf 1433759)) (node (lf 135802505322663) (lf 828750299346173984) (lf 135802505322663) (lf 135802505322663)) (lf 14564368585) (lf 3309867)) (node (node (lf 981886983952621714) (lf 792708304429285384) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416589985) (lf 909823888060923952) (lf 12416589985) (lf 12416589985)) (lf 57731273252903) (lf 3309929)) (node (node (lf 99517413499013) (lf 7010483400919983849484) (lf 99517413499013) (lf 99517413499013)) (lf 48933166964745) (lf 16175194347) (lf 131953475846196)) (node (node (lf 11879702699) (lf 909835981346619412) (lf 11879702699) (lf 11879702699)) (lf 1679561) (lf 1941693) (lf 126455380754476))))) (node (node (node (node (node (lf 548869) (lf 131953475846196) (lf 548869) (lf 548869)) (node (lf 12819226795) (lf 111057654333460) (lf 12819226795) (lf 12819226795)) (lf 1974473) (lf 16510730430)) (node (node (lf 1140957193) (lf 8855419039062914973748) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 882793494874718240) (lf 1515577) (lf 1515577)) (lf 52232909840411) (lf 3309873)) (node (node (lf 18143888187405) (lf 74773770174472) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366442483872) (lf 7969849224932702535736) (lf 103366442483872) (lf 103366442483872)) (lf 127008828350631) (lf 3539307)) (node (node (lf 1026915284114751620) (lf 720652912501719052) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 57730333745161) (lf 16040943823) (lf 128655343566906))) (node (node (node (lf 1409392645) (lf 116561923440716) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 7969822184643240591382) (lf 1466419) (lf 1466419)) (lf 14698602707) (lf 3293449)) (node (node (lf 1204243) (lf 8855401027962940342330) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 7453313358275015016484) (lf 103916399583387) (lf 103916399583387)) (lf 1810589) (lf 3211583)) (node (node (lf 6375596055) (lf 7453250292487068925960) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 1071964470836527172) (lf 42336097181763) (lf 42336097181763)) (lf 62129454227529) (lf 3449251)) (node (node (lf 58827831877675) (lf 855760901994168332) (lf 58827831877675) (lf 58827831877675)) (lf 12175328519692063694914) (lf 679987) (lf 128657088397396))) (node (node (node (lf 9664798852) (lf 131956697071716) (lf 9664798852) (lf 9664798852)) (node (lf 1387139475112869924) (lf 7969714100451206758426) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1098997070630109380) (lf 3162391)) (node (node (lf 1252047977422446610) (lf 8634112172065223917654) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12685058221) (lf 7453367402570055188518) (lf 12685058221) (lf 12685058221)) (lf 7181492323) (lf 3244363)) (node (node (lf 10805813393) (lf 74773770780680) (lf 10805813393) (lf 10805813393)) (lf 7822338331541218279556) (lf 131407411962027) (lf 119857237147676)) (node (node (lf 1351106279510409228) (lf 909811792090447892) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 112713566560397) (lf 2007221) (lf 131956831289446))) (node (node (node (lf 918828892453707908) (lf 7527091336166825705524) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 8781559990880253329434) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1108004270018969750) (lf 3227941)) (node (node (lf 10404224882845128286226) (lf 1103492972131467326) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015911309471) (lf 909820590197129258) (lf 105015911309471) (lf 105015911309471)) (lf 125909316706469) (lf 3162463)) (node (node (lf 15235113123) (lf 1071933684510261260) (lf 15235113123) (lf 15235113123)) (lf 12027736550504854511682) (lf 15906676909) (lf 1884262)) (node (node (lf 1433647) (lf 909823886718533652) (lf 1433647) (lf 1433647)) (lf 1695943) (lf 16577781943) (lf 7822239228152575868956)))) (node (node (node (node (lf 1204357) (lf 131953610063926) (lf 1204357) (lf 1204357)) (node (lf 16040583343) (lf 7305631311597431685142) (lf 16040583343) (lf 16040583343)) (lf 1080977173958426768) (lf 3162371)) (node (node (lf 3288473609) (lf 8855355989767643299894) (lf 3288473609) (lf 3288473609)) (node (lf 12416639157) (lf 909815091967901728) (lf 12416639157) (lf 12416639157)) (lf 120410684874907) (lf 3506485)) (node (node (lf 990895282853224602) (lf 5903651732698609958920) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5033746499) (lf 972878681561825336) (lf 5033746499) (lf 5033746499)) (lf 135805189808295) (lf 3285391)) (node (node (lf 56628540203047) (lf 7453232280287582666764) (lf 56628540203047) (lf 56628540203047)) (lf 110514274869385) (lf 8855513644349823500462) (lf 119860189937736))) (node (node (node (lf 9463472261) (lf 125358553464916) (lf 9463472261) (lf 9463472261)) (node (lf 12282405043) (lf 882787997316579350) (lf 12282405043) (lf 12282405043)) (lf 14698569875) (lf 3244301)) (node (node (lf 10403111059) (lf 8634031099575349706824) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221098) (lf 882795693897973796) (lf 855787295844221098) (lf 855787295844221098)) (lf 52232909938767) (lf 3350935)) (node (node (lf 12819112095) (lf 7305739390291907379208) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 972888577166475338) (lf 46734412161093) (lf 46734412161093)) (lf 13282160193960349040712) (lf 3219847)) (node (node (lf 129205167038635) (lf 7969903243938975268876) (lf 129205167038635) (lf 129205167038635)) (lf 1053955576194228418) (lf 2007251) (lf 125358687682646))) (node (node (node (lf 13422952585) (lf 136354877866086) (lf 13422952585) (lf 13422952585)) (node (lf 9002857885867424759972) (lf 7453250302382673575962) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 52232775721031) (lf 3326231)) (node (node (lf 118209782145171) (lf 8855491124144743727206) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576148511) (lf 8781559997477323096102) (lf 34638576148511) (lf 34638576148511)) (lf 15369789635) (lf 3457357)) (node (node (lf 2617548835) (lf 738667307118788620) (lf 2617548835) (lf 2617548835)) (lf 1630279) (lf 1071986469458690218) (lf 131951865233436)) (node (node (lf 97318390243469) (lf 882793492458504212) (lf 97318390243469) (lf 97318390243469)) (lf 14832738445) (lf 8121147447) (lf 98966515908636))) (node (node (node (lf 385055) (lf 8486322028001467220020) (lf 385055) (lf 385055)) (node (lf 105015777091751) (lf 7453232291282698944544) (lf 105015777091751) (lf 105015777091751)) (lf 66526426882133) (lf 3260711)) (node (node (lf 120407060603027) (lf 7305541231908302716936) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819341473) (lf 828759095439196208) (lf 12819341473) (lf 12819341473)) (lf 1099004218327990436) (lf 3514795)) (node (node (lf 55528357404677) (lf 675616916899020812) (lf 55528357404677) (lf 55528357404677)) (lf 1035945575865450695) (lf 62129856929895) (lf 100067101294636)) (node (node (lf 7449485359) (lf 101162049536020) (lf 7449485359) (lf 7449485359)) (lf 16040714439) (lf 13872496543862660726840) (lf 8412553052910864777244)))) (node (node (node (node (lf 1597587) (lf 131953878499386) (lf 1597587) (lf 1597587)) (node (lf 11216124826914795126800) (lf 7453223278585886048278) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6107619411) (lf 3252619)) (node (node (lf 11879456909) (lf 8855419040162426601526) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 87967910314016) (lf 1531963) (lf 1531963)) (lf 990912328639266970) (lf 3522871)) (node (node (lf 2214846491) (lf 720650714149552136) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 909831584642318398) (lf 14161584323) (lf 14161584323)) (lf 1108012517094375590) (lf 3359091)) (node (node (lf 10847144912193109418018) (lf 765688909446594572) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 14564270277) (lf 16175194289) (lf 136352864600136))) (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (node (lf 12550856883) (lf 909809594409762838) (lf 12550856883) (lf 12550856883)) (lf 1531272257522516036) (lf 3211535)) (node (node (lf 14161240211) (lf 8486466156383682871372) (lf 14161240211) (lf 14161240211)) (node (lf 855786745484361882) (lf 7453250308979743342630) (lf 855786745484361882) (lf 855786745484361882)) (lf 1576312102153994270) (lf 3162439)) (node (node (lf 1318945) (lf 7969876220142187741192) (lf 1318945) (lf 1318945)) (lf 97926681115941660810297348) (lf 61030076604459) (lf 94568469331996)) (node (node (lf 1053944578930204834) (lf 76972794036236) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1679437) (lf 2023603) (lf 136353804124246))) (node (node (node (lf 9887797112474236461060) (lf 6715425585324827770924) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1098981675520925860) (lf 7453340374375221149722) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 119311441748167) (lf 3277083)) (node (node (lf 117659959222418) (lf 1103492969447112726) (lf 117659959222418) (lf 117659959222418)) (node (lf 11732412989545260630046) (lf 792726999885283370) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15504007331) (lf 3490133)) (node (node (lf 6644097059) (lf 828739301008375820) (lf 6644097059) (lf 6644097059)) (lf 56630151028807) (lf 16175177963) (lf 1490998)) (node (node (lf 103915460010125) (lf 87967909806100) (lf 103915460010125) (lf 103915460010125)) (lf 1695823) (lf 2040055) (lf 125354795368476))) (node (node (node (lf 1302673) (lf 8855337974269622157364) (lf 1302673) (lf 1302673)) (node (lf 105015642841255) (lf 792721502327144480) (lf 105015642841255) (lf 105015642841255)) (lf 14564384981) (lf 3195179)) (node (node (lf 981871590655615122) (lf 693629111150739464) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685090993) (lf 882802290967740464) (lf 12685090993) (lf 12685090993)) (lf 61029942616135) (lf 3506533)) (node (node (lf 99517413499043) (lf 7305604284502109274124) (lf 99517413499043) (lf 99517413499043)) (lf 57729259987013) (lf 13503521126143398363182) (lf 112162266251316)) (node (node (lf 4228243495) (lf 909834881834975252) (lf 4228243495) (lf 4228243495)) (lf 1695945) (lf 1121531563521802424) (lf 8855401011470265925660)))) (node (node (node (node (lf 872488965) (lf 125357748158536) (lf 872488965) (lf 872488965)) (node (lf 11879686289) (lf 7453250300183650320406) (lf 11879686289) (lf 11879686289)) (lf 14430150867) (lf 3178761)) (node (node (lf 1187977) (lf 8855337977568157040698) (lf 1187977) (lf 1187977)) (node (lf 1414164371814629402) (lf 765702103586127908) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 14832853197) (lf 3440955)) (node (node (lf 2080595991) (lf 7305658325498614562824) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 891820485338775620) (lf 15235342531) (lf 15235342531)) (lf 57731273498697) (lf 3539315)) (node (node (lf 126456052375714) (lf 7305739392490930634764) (lf 126456052375714) (lf 126456052375714)) (lf 1663051) (lf 974931) (lf 128656551526476))) (node (node (node (lf 1188989885118226436) (lf 131956025983066) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12550824083) (lf 7010483408616565243930) (lf 12550824083) (lf 12550824083)) (lf 119311307530437) (lf 3326223)) (node (node (lf 10182981046450943836164) (lf 8855473099850629562452) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 7969822193439333613606) (lf 12685107357) (lf 12685107357)) (lf 1777825) (lf 3293511)) (node (node (lf 158331889238032) (lf 891787499989942280) (lf 158331889238032) (lf 158331889238032)) (lf 125908377247941) (lf 1630361895557480490) (lf 109961632350236)) (node (node (lf 26941055131661) (lf 82470351585300) (lf 26941055131661) (lf 26941055131661)) (lf 13758980293) (lf 1108019663920054450) (lf 126459138850916))) (node (node (node (lf 774704907479523460) (lf 9150485875051465343020) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 34638441930775) (lf 7453376403172240179226) (lf 34638441930775) (lf 34638441930775)) (lf 135804116066455) (lf 3244321)) (node (node (lf 32437673631771) (lf 1103492970789290026) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564859) (lf 882798992432857130) (lf 1564859) (lf 1564859)) (lf 1603338648727339076) (lf 3391835)) (node (node (lf 11476983971) (lf 909804095509004300) (lf 11476983971) (lf 11476983971)) (lf 12027664488512367419458) (lf 16175177957) (lf 1736788)) (node (node (lf 8707655931444491223180) (lf 891803990382395412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6375989319) (lf 2023655) (lf 8855211860285916020764))) (node (node (node (lf 1695903) (lf 8855392017465150701620) (lf 1695903) (lf 1695903)) (node (lf 135801968320663) (lf 7453340377673756033056) (lf 135801968320663) (lf 135801968320663)) (lf 16711885013) (lf 3375405)) (node (node (lf 1286173) (lf 855758700151996424) (lf 1286173) (lf 1286173)) (node (lf 104466222612656) (lf 909823888732012592) (lf 104466222612656) (lf 104466222612656)) (lf 61029808136231) (lf 3342697)) (node (node (lf 125906229502117) (lf 7231844329804901122060) (lf 125906229502117) (lf 125906229502117)) (lf 57729259986953) (lf 16175194343) (lf 136351522422836)) (node (node (lf 11879702695) (lf 972886377069330452) (lf 11879702695) (lf 11879702695)) (lf 13758963857) (lf 1810621) (lf 131952938975276))))) (node (node (node (node (node (lf 286739) (lf 102266795671606) (lf 286739) (lf 286739)) (node (lf 16040452267) (lf 118754235842580) (lf 16040452267) (lf 16040452267)) (lf 1646737) (lf 2015422)) (node (node (lf 2214731789) (lf 8486529193584326639668) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136309) (lf 7453376406470775062560) (lf 66524279136309) (lf 66524279136309)) (lf 1558297154224275530) (lf 3375413)) (node (node (lf 103914654638221) (lf 7305586267904576503816) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 7453367412465659838520) (lf 1597507) (lf 1597507)) (lf 135805726941383) (lf 3162479)) (node (node (lf 8412526040113556504708) (lf 7453223273088327909388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12101532535098123534404) (lf 16040943791) (lf 112163608428616))) (node (node (node (lf 2483134469) (lf 125358016593996) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 7453340372176197894166) (lf 3691421747) (lf 3691421747)) (lf 14430134467) (lf 3326217)) (node (node (lf 1543675923) (lf 8855491099955487916090) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 828752498369429540) (lf 105015911276715) (lf 105015911276715)) (lf 14832804045) (lf 3244351)) (node (node (lf 6375858207) (lf 765686710423339016) (lf 6375858207) (lf 6375858207)) (node (lf 55530236715075) (lf 909835983359918150) (lf 55530236715075) (lf 55530236715075)) (lf 66527500738633) (lf 3473785)) (node (node (lf 10994736874783114616866) (lf 7453367388276404027404) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 120410416455883) (lf 1666396739890462770) (lf 131955623329876))) (node (node (node (lf 109960827576452) (lf 136354743648356) (lf 109960827576452) (lf 109960827576452)) (node (lf 1387139475112869908) (lf 720660609083113498) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1098999269653364932) (lf 3227927)) (node (node (lf 1252047979033116695) (lf 8855473100950141190230) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058205) (lf 882796793409601574) (lf 12685058205) (lf 12685058205)) (lf 6913024067) (lf 3260747)) (node (node (lf 1319069) (lf 675616911396077580) (lf 1319069) (lf 1319069)) (lf 8412634141899923931268) (lf 131407411765419) (lf 125354795368476)) (node (node (lf 97318390292645) (lf 972862187813158932) (lf 97318390292645) (lf 97318390292645)) (lf 14832738501) (lf 2023543) (lf 136354877866086))) (node (node (node (lf 253969) (lf 7896026217641687826484) (lf 253969) (lf 253969)) (node (lf 105015777091763) (lf 7305649331493499338784) (lf 105015777091763) (lf 105015777091763)) (lf 1108003719927611542) (lf 3162407)) (node (node (lf 10404368998033204142098) (lf 630578715964833800) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325111) (lf 8781559999676346351658) (lf 12819325111) (lf 12819325111)) (lf 130307497435301) (lf 3277151)) (node (node (lf 1351717) (lf 5903633720499123699724) (lf 1351717) (lf 1351717)) (lf 963883583378350274) (lf 15906480301) (lf 1917034)) (node (node (lf 3288719403) (lf 96764002959380) (lf 3288719403) (lf 3288719403)) (lf 1958095) (lf 16577650871) (lf 7896026204447548293148)))) (node (node (node (node (lf 1335429) (lf 136351656640566) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 7453205264187376533526) (lf 1450033) (lf 1450033)) (lf 5839167571) (lf 3187075)) (node (node (lf 3288604689) (lf 8855392018564662329398) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 909815092638990368) (lf 16711622839) (lf 16711622839)) (lf 120960977617098) (lf 3522869)) (node (node (lf 8117414157133615939724) (lf 7453178234893030866952) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97322144410151951708749891) (lf 7453367415764194721854) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1108016365720846534) (lf 3309935)) (node (node (lf 1324087980348203042) (lf 747674510937079820) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14564270279) (lf 1974385) (lf 126457259802696))) (node (node (node (lf 11074084997) (lf 131955623329876) (lf 11074084997) (lf 11074084997)) (node (lf 12550840499) (lf 7453376400973216923670) (lf 12550840499) (lf 12550840499)) (lf 8043744303020015894674) (lf 3260685)) (node (node (lf 12013723795) (lf 8855392028460266979400) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844221082) (lf 7453376408669798318116) (lf 855787295844221082) (lf 855787295844221082)) (lf 12913148743045081579550) (lf 3547567)) (node (node (lf 10671579287) (lf 7453313342881852227592) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 111057654497354) (lf 55530505183301) (lf 55530505183301)) (lf 13282196222757368004680) (lf 3416479)) (node (node (lf 837765199746654370) (lf 909804097522712588) (lf 837765199746654370) (lf 837765199746654370)) (lf 1053962173398221003) (lf 2007219) (lf 126458199326806))) (node (node (node (lf 1155085) (lf 131957099724906) (lf 1155085) (lf 1155085)) (node (lf 1098981675520925874) (lf 7453277323980437848090) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 52232775720983) (lf 3162395)) (node (node (lf 118209782210711) (lf 1103492968507588616) (lf 118209782210711) (lf 118209782210711)) (node (lf 11732412989545260630046) (lf 972868785957175334) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15369789603) (lf 3391829)) (node (node (lf 2885984291) (lf 747674506507747340) (lf 2885984291) (lf 2885984291)) (lf 43435608825923) (lf 1071986469458493610) (lf 136349911810076)) (node (node (lf 130304007577765) (lf 891800691847462932) (lf 130304007577765) (lf 130304007577765)) (lf 15906480269) (lf 7986798679) (lf 100066027552796))) (node (node (node (lf 647199) (lf 8412553066105004310580) (lf 647199) (lf 647199)) (node (lf 105015777091735) (lf 747685506053357600) (lf 105015777091735) (lf 105015777091735)) (lf 66526426882121) (lf 3309863)) (node (node (lf 120409073901723) (lf 7453115184498247565320) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819308721) (lf 7453340386469849055280) (lf 12819308721) (lf 12819308721)) (lf 9003074083391570215076) (lf 3391845)) (node (node (lf 10773132750418740527108) (lf 6051225687487578062860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1035945575865442498) (lf 62129856897103) (lf 109962706092076)) (node (node (lf 3154468903) (lf 891817184522125332) (lf 3154468903) (lf 3154468903)) (lf 13893214409) (lf 136905775325369) (lf 8855274910680699322396)))) (node (node (node (node (lf 1597603) (lf 112163608428616) (lf 1597603) (lf 1597603)) (node (lf 1369155862660497424) (lf 738672809240461334) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 5839151171) (lf 3293443)) (node (node (lf 1187981) (lf 8486529194683838267446) (lf 1187981) (lf 1187981)) (node (lf 34638576050203) (lf 7453232293481722200100) (lf 34638576050203) (lf 34638576050203)) (lf 120410617757850) (lf 3277113)) (node (node (lf 2214846487) (lf 7305649318299359805448) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 909831585313407038) (lf 15235326147) (lf 15235326147)) (lf 1108016365720617126) (lf 3391859)) (node (node (lf 127005875298467) (lf 7453277316283856453644) (lf 127005875298467) (lf 127005875298467)) (lf 13490495625) (lf 16175177905) (lf 116561923440716))) (node (node (node (lf 13221798021) (lf 125358956118106) (lf 13221798021) (lf 13221798021)) (node (lf 12282388643) (lf 909809595080851478) (lf 12282388643) (lf 12282388643)) (lf 1531272257522515988) (lf 3244303)) (node (node (lf 945853788618670227) (lf 8855473095452583051340) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1548475) (lf 7453277330577507614758) (lf 1548475) (lf 1548475)) (lf 12913148743045081579550) (lf 3211591)) (node (node (lf 1297054836638056464) (lf 882780300735184904) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 97926681115943860034904068) (lf 58830516477995) (lf 98966515908636)) (node (node (lf 1053944579064422562) (lf 891795194289242132) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 42336231399437) (lf 1859795) (lf 126458467762266))) (node (node (node (lf 9887797121270329483268) (lf 8412526040109193527340) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1499191) (lf 7453367395972985421850) (lf 1499191) (lf 1499191)) (lf 135804250415303) (lf 3293467)) (node (node (lf 117659959279767) (lf 1103492969715548186) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325111) (lf 7453313361573549899818) (lf 12819325111) (lf 12819325111)) (lf 1876069) (lf 3539285)) (node (node (lf 11208532131) (lf 855760899175251980) (lf 11208532131) (lf 11208532131)) (lf 56630687899719) (lf 15906726117) (lf 1523770)) (node (node (lf 130303739076749) (lf 891802890870751252) (lf 130303739076749) (lf 130303739076749)) (lf 5302214727) (lf 16712130791) (lf 128653330300956))) (node (node (node (lf 1433745) (lf 8412634130898297126964) (lf 1433745) (lf 1433745)) (node (lf 100617327796375) (lf 7305739403486046912544) (lf 100617327796375) (lf 100617327796375)) (lf 16711885015) (lf 3244331)) (node (node (lf 981886983952629915) (lf 720650709317615624) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685090977) (lf 7453376415266868084784) (lf 12685090977) (lf 12685090977)) (lf 61029942616103) (lf 3539301)) (node (node (lf 125905692565667) (lf 7453178237092054122508) (lf 125905692565667) (lf 125905692565667)) (lf 40136939708425) (lf 13503516619794991923246) (lf 117659824472116)) (node (node (lf 7449468967) (lf 972885277557686292) (lf 7449468967) (lf 7449468967)) (lf 16174932169) (lf 2007261) (lf 8855491083462813499420)))) (node (node (node (node (lf 1409359877) (lf 126457259802696) (lf 1409359877) (lf 1409359877)) (node (lf 16174686381) (lf 7453277321781414592534) (lf 16174686381) (lf 16174686381)) (lf 14698586323) (lf 3211529)) (node (node (lf 11879587985) (lf 8412670162993851039802) (lf 11879587985) (lf 11879587985)) (node (lf 1414162721943142426) (lf 7453277329477995986980) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14832853149) (lf 3506491)) (node (node (lf 4228112411) (lf 7453232278088559411208) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 909834883848290372) (lf 15235375299) (lf 15235375299)) (lf 62129454243913) (lf 3252619)) (node (node (lf 126456052433063) (lf 7453313345080875483148) (lf 126456052433063) (lf 126456052433063)) (lf 58829979623499) (lf 974899) (lf 136353133035596))) (node (node (node (lf 1188989885118226436) (lf 136354072559706) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 6863008549520194945170) (lf 7231844337501482516506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 121510599237829) (lf 3178773)) (node (node (lf 10182981059645083369476) (lf 8855491114249139077204) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548469) (lf 7305766428382346068006) (lf 1548469) (lf 1548469)) (lf 14765719712) (lf 3342663)) (node (node (lf 158331889221648) (lf 909801897828368392) (lf 158331889221648) (lf 158331889221648)) (lf 125907840311429) (lf 131407546245323) (lf 112160655638556)) (node (node (lf 24741897609229) (lf 855768595756695572) (lf 24741897609229) (lf 24741897609229)) (lf 14832738507) (lf 2040053) (lf 128658162139236))) (node (node (node (lf 918820095555379332) (lf 8855392013067104190508) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339772698647) (lf 891797395594592282) (lf 31339772698647) (lf 31339772698647)) (lf 1108004270019068102) (lf 3277089)) (node (node (lf 50031738724379) (lf 1103492971191943216) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564855) (lf 7453376411968333201450) (lf 1564855) (lf 1564855)) (lf 1603338648727339044) (lf 3440987)) (node (node (lf 12013854883) (lf 972854491231715340) (lf 12013854883) (lf 12013854883)) (lf 12027736546106405347394) (lf 16175177933) (lf 1753174)) (node (node (lf 8707709976289488486540) (lf 909818389160312852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 7449731143) (lf 2023639) (lf 6715425576528734748700))) (node (node (node (lf 1695919) (lf 8412679166894570913844) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 855771897110446112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16711885001) (lf 3178801)) (node (node (lf 18143888236565) (lf 891787497707831304) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466222612640) (lf 8781560002974881234992) (lf 104466222612640) (lf 104466222612640)) (lf 108203214782563847118798918) (lf 3391851)) (node (node (lf 125906229436549) (lf 7305631306099873546252) (lf 125906229436549) (lf 125906229436549)) (lf 57730333745221) (lf 16175194319) (lf 112162400469046)) (node (node (lf 12819243183) (lf 108857959956500) (lf 12819243183) (lf 12819243183)) (lf 1974477) (lf 134156258083004) (lf 100067638165556))))))
set_option maxRecDepth 524288 in
private def p21138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ac31a800b019206540398c8d860e0d6c22584f307aa0dbc57b432583ea047c1928c3f852e0544355c1ab069f19d439686a505a90c9650e8925011a2b8c05581f5023e0b4c35386ab0e3e1ba4323863b019212b4039405795822bbc52a8ad91262289c4d181e902a2023408e80ab003a06f40d38bed0cee19d433d84f30e3e1cb437486130c4218d4318800b007e01cc02b8325069e30a65878b4d16252e5e6478b971813292c5278977149a07d40de8c08972f323c08f8c8d023e07d45cb8ad1143e0a5c0a880ab01d22fa660f81aa972f07d408f8be9011a2e9c5cb4be9823e24944848297187e02ac61480e8972f07d450e896b052e2e5c0de8be9035132462bd8608991f323c52582631415323e08f8c8b191b2adc55a8a19131a07ac14b80ab037a03a40d48c1f983e1952645c1f504c6287c4848a1d12d6023414b8151037a2d840d54c8997ae321e37486aa990307d46404c27984e19ba642c11d1907097c5d34c81823e0a5c5cb82d50cd61c7c3534c7f8b66181a511c26304b6288a364c6ad0d9131f6395864e98f704ac13880d098f304ac0404bb7976e06aa63bc02f009131d638686e709653046259807318221b9a31cc63900e531ce0168b52975300b45d44c71805e2d4a637c02f16d131b60168b6898d7028c634c3e50101319e007804498cb03440068b5298c7112c25a4c618d6a187262fcbbb0d6d3176050808098b706e41084c4b861a312a5e5cbcb00e531660f78b9698af028c62ac1fb01012f3603986330e56187401f800303111ae60398bcd018918de03986330c6e1cac38f861d0d7200f4002835c98a707f40404c5184c62e9a627c1ab000e0392626cbf70ced312604683dd09f6312260ac021029e30540d5463d8c7a01ca625c535074931261be8614988f18cc039418983120642617cc2f00e51c5e39787170b4d3116322872b0cb204f2621c6210e3e197409e4c41804200ea61fc297059d30f65fb868298770c441b34c39811607a45d34c378e1a197c09c4c35804630ce1c1803c9863044c1694ba797ae1ba4337818f000e000c5d34bd78c4a192c5eb4bcb9796064a617c6390d531c343544baf80e62ebc09e4c2d8dd219ea615c11f18551afe35686be98570b3c0728c298d56309e3748656970f2e1c6034c258c6a01ca611c0fd026d2fe65fc8136984302ac061469b8e5e1a6a60fc70d0cf130760d38c1b80a619ec3748630983302540e68bee982f1e9405c874a982b19ec00586e90c2d304e0fe819898231c3431c4c0f83fa2e4236ec72f0db9303631d80728d9f1cbc3674c0b8452091a5b0c67316c20842604c15117d72fac5cb4c0784520912602c3e70101300e04886189803037c5c24b9982662e625c2c22917092ffe0d38bb780e62edc33a4bfd8e5619ca5fdc71f0cd52fe632e8bf78e3e18825fac073179a03225c2c245170a0a7234cc7310d312f4e33a8bd304252fce00f803a97e31cb431540e38c6619cc03980e303552fbe019805c97db05445ee8beb834e2fa63348be78e5a19d25e5cbcb0cd52f1e0a383048c3300b402e460f8cce19bc30786190c3a1af45e34be58c6e01ca30ac0730c6618dc30786150c3a1ae45e3cbc7007d2f8e38f86b897c3199c5ee4bdf8cde1ba435e4bdd82a206425edc30d08a60d925ecc84f034a20525ebc03b0002030a10ac21500e52f5602982110c562f4e396868097a30f8c0404bc9979201ca5e7c71f0c8d2f363238bcb8e3e18da5e4c63916b2030a10ac63b042a1a1630c8684978f00141af4bc58e5619125e1c02101162e5601d8073172a18725e0c70d0ca92d8e5b1821097472e8c3334bbf823a030a5dec72b0ccd2eae5d5864497771cb432846b58e561ad25dcc0730ca22ede3968634976b2eac3274bb383ce023c5d64bb1831e04dc333872b0cb12ebe5ca8658975b01cc3198bab8c1e196409c4ba981220112324c6490e1a19b25d3c0c300762e963228ba38e5618725d0c13701762e7e32d8b9d8e5a19025cdc6190cdd1bfe39786fe973309bc06841898cde01cc30c863a8307060c007818887330e640254b9782a2063a5cac72b0c652e4e1048b9182ae06625c7c209171b055c0cd4b8b8022005c0c04b898062011a34ac57d0c09186e30d8694970b2e1434c416182be05842de4b878e461a263978688970b1cc434347198e32169a368c7250da12e0e2ea85f38b7e17ca371c5d50be11a7e37186ed0d3d1b6e39886da8be316fc2f8410f894a043a5c0c2af056208ec0d8421b8442086c0404b7f858617fa5bec205035d2dee10181b096f316c42d5847d0be12dde2358b75881e10d25b9c00d002a0d125b8c2af05662dbe0ac8b6d840a06c20e4c159039206ba5b5c2dd055d2da604d804488cb0c642324b6787d20c641d94b6584262d8e3338b618e5619fa351c72b0d452d7e16085fe96bb0da42f1836696b71aec5acc70d0c912d5e1f4836696ab16c42db846296a7026402246e58e561b925a8c5bf0baa17d2232c3e90755118623285b308c12d3e25d85fe969b0f941c48b4b86220da25a4c3e507220da2023c09d072e011a5a3c3e307552d161f2839106cd1bbe39786ee968716b42b38b41894617fa59fc39f09112cf62858b3296770fd42038080967302d407a4b378b6e16cc28a850f0416066259ac42108460062599c15d04060682598c357070d) (ReplayFast.packedGroup 6 0x740de835880e706a45268991156a24944f1812b01a2035c009800d002a01cc0a68a9902062494046801f01522fcc30f872d0c56190402980bb037228aa039c08d023e007c05481eb17e6187431086230e561c7c38686330c1a199c34186d900e611cc10b41a983d606a4525890f12ee054404681bd143106a609581eb023e0a5c0d480d103d60a5c0a881ab0cea1cb431a86770e3e19ac3108613023e0054052866f11b602340398bdd07aa13cc60f8103003e002c01f835b06e20da44d44c1f89e60f544ae801d001600fc1ad837106d227ea46dc901020623ba0d4c98d13be06f405481030352307c072487180ae236c5278ab715a2047c14b81f502a206ac33d86e90cae21c4570ca7313ca02a407f80e490e304ac068800d014a02bc15a887091b7195402b88db149a249408f8ae1192b29c44f18c93811a323e07f8bf917e530a60848107162715642ff4ae182562374068800d028e30ba239c3d50896002c0c8835b09e62b7c22c83690c162b841b8847291b7195446d8c291626322e4878a43138a0464632c08d18862fca627c1eb02a20a5c0d586750e5a18d433b871f0cd61884309811f015219bc07f8913011a007c0398bdd001600fc1ea84f3060e0d441b88369150d30a60f5891f149629b4046811f052e277c07f86518ca204da46dc65500ae30a446d4c3b811a2fca614c151025607ac0688013001a005405280af056a21c44e28c29024e2982614c8d7185e041c084890f003e02340a8809303d630ec0d381b9037601846148a48987f0f3c5a74c3b82a219dc33a871f0e5a184c310866b0c6a002c01f8bdd00e60d441b884f307aa0da452e4c2f8126017c02e8c1b0ace305e16081da90e3024c14b866f01fa017c02e856709460b042ff85c50b8616ac4698551182e21c246dc65500ae247c525812b01a2236c4ef4c29830a30262b185fe91b7007c052800d052e047c04688db012630240a78a97183603f4072865318431c7c310803a9837024c02f805d0ace07545a04c09814a003414b81eb035619bc33a80fd0e5a01743408c5a8cab015c32a8a4f156e2b4408f829703ea05440d5867b0dd2195c5d48997176a2fbc53981010cde02a44f24bef825603425dac0a501ca040c4f2465580ae07ac32a8bb5149a1464538808f175226440808be98c2e006c0178a9903822f525f0c73302170b0c0854bb583d6054428c8ba9162625dc52181bd172f069c33a872d0d022b225b0cb61020203fc4ae4b619302040c4e84b1383d6054414b81ab0cea1cb4352811f05a12b260f58ac8961f29e407f89ea9593023c1084a1996c2069a337c11f052e2fa4072465583d62ad4525811f052e1464536808f175226340de8101035219ec37486310cae2b22328c65f0cb61c3439686790ca2313a28cc12b18c90d6660d81a880af015c1ac8ac115de295456c81e902a2146453e808f1752268c0de8101034e19ec374863100a6006c0148047808e2c3a28ccc731346146430ccc71155114660f48151037a069c33a872d0d0219dc38f86650112009c5f6821302e2146458b435986b2293c55b8ad1143e047c14b81f502a2098c355435983d62ea430c8655149a28744c8811f0156098c1ac8a990c7700bc30bc09d00890d66044814d004e063c33786e90c76185c325807300160324183835908962d1456f465583d6054432a8a0b12d60a5c0d586750e5a1a0450c4ac980a600040724a19837a0224108465582a207ac09182630caa25dc0de81a70cea1cb435282d28cab098c091815103d60a5c355461983d62ad45258a19131a047c14b80ab037a06a433d86e90cae0394256c10313bd0c96048865d0cee04dc0d380fd03721862071c11f04c6308202bc057064a2b045778a5515b224c451384ad01c627c2327c1b90c8b0f2c03040e381560474046815103d2007c5f9861d0e561834322866701c6002c062819107aa0c1c1ad844b0caa2c4a256c11d011a05440f484ad14fa193c07e8ac917da069c27986770cea1c7c39686210c6a00ec021807300460d546144ac9837206ec5548033012e017232ac65506de1874279872b17c1195601d804300460dc461d8b0e8c9f02ac08e8bb501cd12b6055811d011a05440f484ad034e19dc38f862117e627c2256c093011a06e40dd8aa913e200cc5f9805d0c3a03f4395864f01cd0c9602b8325156e2ad448f8a4b14320a5c08f80ab0caa03a407284ad159229b2256c0fd03d6024c2568a35835606a40a781b917de2a5a32ac0ab023e023414b81eb0ca6194432a871f0e5a1c34321865b0cf206ac0d4814b0006053c0dc8a97146a29b409b8ac981fe277a51ac033012601744ef80fd017628ae12081808c8f30bc16a432583ea0c941318a0b143e242450e811f052e05440d586770cea1c7c39686210cd618d40c884f3146a023403983dd145e2d345158023007e0e0c51b432583ea0c944878a4f141602340918ba6864b07d408f8c3f023e07d45688a1d124a02345d3405780ae2e5c1928c09156e2ad448f8a4b143226340f58297023e02ac0de81a9095b19dc33a871f0e5a191c31a8ac9011a07ac03984ad018930261318c8b14150c9602b8c0900ae2e5c08f8325156e2ad44c681eb052e0d3e0de834f03510c9608f81f5064a24a45688a1f132e0a5c0a880ab010a00740d586770cea1c7c39686130c8e)) (q (ReplayFast.packedGroup 6 0x23660198c1f02a2079c4708c1b13d603f45e148cf85e2307c049812d02a2079c46c8aa50ece2f7c46789d9037230ec30e8bbd031e095c068800d185e30a40304c1f811a079c0dd872e981305440f388cf037627645e1c0a91876007c30e861f177a2ff43068b9d031e2f740d584c7017602f42e88299172f301c20986130d0d233e046815103ce1cbc0d389d90cee2fdc61d428380e6054402388cf0506260438ec1bd01121c3a141c1e70e3a020c035808911de2e244d382f1050600bc02489af06e20e445e189a90ce213ec18486bf06bd0a0e4cf89870506257238ec1510e3a2f5447748cf919e2e5a5f9c30909f61a945ee4bed8e3619da467c04701262ea4467890105e224bc14189190066075461781090bfe075c5f4c3cf00c12f7e5708a15050626e25edc98117ab06f4387471f8cda19ac144471d81321c7c38e4bc3813204b45e14bd3933e2b844b54bc397ba13dc27d89b113522efe1068bb587da020238ec15103bb1c7438781bd130d07660ee85fb03b12ec653c8ae1141d2e5e5d4891296c7079c5e981a696af06040ad855095df0e4463b41d58066024c0ea810700b9061e00980af049e061a570c25f18b2192431a472b978a18d2317c053186e18ba039c07314da1cac46d891e959b2fdc0214acb988600ea50cc1e704221c3c34180031841236e39689de90e3189434282108e6330b40d3472f829e00840d38c4d00751cb608a80ff003e1952395c07314da023c5d4898d020206f40f38bd500061c3a392c55b03bd009e013814f18391c760dd871c80e701cc4c68089037a1c9454b89df02060094029862d17ee31c401d891e8e4b02240de871d829e1c3a38ac107021217fa1e9c3d30bfd0c5e18b83150b790f4e01981d707a601821acc1d706b113e601d8ba50c6901ce5d4891f008e277c00f808d0076189434281e7012604b410b807315950d3e2ef8602835306a40eb85fe8353024c0d480608507079c0dd802b02a7053c12181a702de199433b4047808e095c1a781530e29070e081828282a7054c1a7871d09f229c4526872503862492392c99114e2293408081e901122fa238ec047069e13e452681531322095c38e8ad91322249412b801d011207a408f86a38076187435182d28e3b026438e8a990e3f00bc022471d811207a40a681c116c6063a27cc34f03d2054c023825702a213e44bb81bd17d51c6e5fd8c5889f305440f484f90356069c14b81bd1345054e1a7804704ae054c38acaef149e2b440f8829702a218ae0d584f98cee2fec0c7415397520d3c023862b149a24940a98a71038718844f14155812e03f402e415391ba095c4f1871502aa054c0a68a990066306c07e801f0152023456c811f03d2013c61d861d0c3e189463e8bbd173a1a140738193017a104427c867d0386084227cc61309f22b9238ccc3f08191c560f4818f17361894389cc3b13c518ae1a78ba9008e1c4c38a893114aa18ac53e471582a207a412b8c590cd22f9c0d5829719151c4e12b8713126231645cd8625187627c2389c257012605440f48c590cd22f9c0d581a7052e06e40dd8a490066018402e810711ae30fa141c0a90cdd09fe13f85b505051a965ef835e851717ac145434f808e095c5258ac1156a2adc14b81f1023e1a941a7898c8d4b292c560811f156a07c414b804704ae0b3c3528be70356001c61580fd012e28d2388c08f17611c3e0f38a188e1b07a46244707822e2f0a337c1f10cdd1c0e0f582168dfb0f8425b46fb87b22f6a37cc11701891bce08b8c388de307bc5f646ed8e4a1c62349c7250d251bae39286f08d971cbc365400b8e3e002a332c71f0cc9190e38f86428dd31cac623460d8e561832357c72b0e0d1a8635786a08d1f1abc34746d58dda1b52187c713061d1b9e38987028db31c4c37c46cd8e261b32361c7130d851ace38986f28c271cc430946ad8d5a1c42358c6ad0df91a5e35686ea8cf71ba438746758dd21bea339c70d0dcd19ae38686968cbf1c3432f46118e5a1842333c72d0d65198e39686628b4f1c742d346578e36169a309c7150b4d0c3e358830e8017184c00546118c22002a306c60d0015195604584728c830a5c08f81f1059d18d60558bbe89d7170427542518b8a0942129c5c504a5110e2e1844289d3170427444f18b8213c2276c5c109d913be2e084ee8893170c22444458b861112220c5c30881111e2e18446849f171412742558b8a0952126c5c5049917d62df85f48c67175c2f8463186322d5a1acc1d50bfd01ce2c88acd00af0834602404780ae01cc5608aef14aa2b640f4815106b229f40478633134606f408081a70cf61ba43188053003600740148047126118ce577835914fa29545d489310c5727c4310c11519250d6656c815114aa2bbc0f489f106b2268c04481bd004a040c60e435993e22954639893115de024c0958ad911ca0344009800d185e03f40848107003e0234054815103d223945f9861d0c3e1cac39686730c82069c05d81b9037609040308aa9035330240c3407380ae19544388073149e2adc5688997023e07d414b8151035619ec3748657176a2fbc570407383d601cc0d48a4b12ee293452181bd02a22e5a0d4c11f03520d6464a892488e72fe401d435983d60a5c0a88c4f035619d4396868113a225740de8ac8835307ac55a891f14da263414b808d0202) (q (ReplayFast.packedGroup 6 0x7bc1b880890106055457b805715fe13f45ee8b9b0c4a279400f804080af04cc02b415586e207bc1c48afd15e223640118bdd17460102044c37115c2287c099815103de010c30e861f177a2fc45ce8c5917ba098412c89e50152007c30684c70112265c08180bd00aa104c1948657061e13ec57e40898126236457e402980e600a45398ab715a20224041806b010e265c0168049171205545784089956e293c0f78ba9132e022430b456f81a600541b340bf97e2196a014c09900e62b4455b81ef05062bac05f806b18e6265c5c48af10052055402489e5005e2a7c0eec1bf02a505560f7837107222bf45f98af6817f01cc5688ab7149e07bc639899716a6022601789e5153e040c013402b8056090c05d407380e60a0c0aa8ad7149a0224538811503ba249405f8991065700740808654817f07a40478115017e023c04b832b01fa04dc32a866100461a1456d864f04210cae04b805d00be06e41e5821115b61a0c0118c2083bb07745268a710202013c5f041dd97522642084c25f0c6902260aa8109011202344c88c7312490426023807302aa29340ee810913220cac0908ae287a7095c0c9432b83d2249400e803b0c3a1ba41ea812d15c60f84573820d18b904260aa8073149a0a0c0ee8109008d06a61878656821304b40f48ad7124a321450e80bf11ba1c4c617861d0c3e18944f180fd020e04245de8b9d0d0a02a400f80bb0482090c54c832b031e052c0d4432b8482095c62d88ce817f006c01980350076278c54c8adb0c3e02a40a68243173a198c30880bf065605ca0eec28302aa2b5c5268c7313222d4c00d802f13c62a6405481030382090c02980bb0c8618b20aac07302a21c740aa41d5820204e20aac073050605545298977008e07540ee8325823629820eec1dd121e31944e241dd82a2023c38781b903d20244601832501fa2fec5d98711026e2f741ea825f0cc2282c3428133042e02042b7820d14c907560aa8977148601cc1418a53008e31cc4878c1f14920754019812d02a207a44e28c3b0c3a2ef45fe8c59034e095c12f81b91786282a0aac0730506011c0aa83d303ba286447741dd82a2023c0ee8115026a00bc5b08151011e1c3c0dc81dd026a07a45d9813707aa19743308bfb0d0a2f7410b84f30b1e15bc4d8820d0b1a0c142fd82bf16ad0f4e0aa80730506011c5d483d3183e045404781510c421c3c4ec81b90066025c02e806101fa195401183cb13e90f4e497811515c2242409983d30d2303fc480463b8e3e31621e9c08f03d22ecc09b83d50cba19845fd868517ba085c2b78941041a025c0404283808e0a0c3488ab7149e2b444cb82f10c7624a41e989e48c77265c55b81ef149e29cc0808087004e18ec54f4027837e009a1e9c285020602a400e808502a207bc01d861d0c3e2ef45fe860d173a31645ee81a70356174426381bf05320f4a348c28300e61a4446a8a4d12ee05440de808f0e1d1cc60478105004a1cc25b2c01d0202045432a4b6384520a6a50cc62112b9235609a8b6117c11cc60de8c1c8d23011c5b1804702aa0bc45384073949601cc55a4283808e2ea41418ab7149e2b4449482f10d2229ca36ec3e506cd1a4604b808b022a07bc0a882850596234c01d861d0c3e31f45de8bfd0dd22e7462c8bdd03560f5411585d10e62287c13281330d2202044f286dd041a02a407f80bd15fe1834073841307c2121a398c0ab0e61234e04b81ef02a2006c0118af1079601840dc81a70de219dc5f384f317ee30945a6804306aa2bda398c1ef02a200ec30e8bc5177a1ba430680c5191a2f7238cc0930e310a0e5d48047050624944f1808d149a0bc45388115191d1a4e0dc87308507025c50c8ba9050a011c1658283121e1a4c4e2428396ca2864141828517b600cc09a8097172e23540dc88d2970b0c441a2469d802e0d1a349c15103ce007c61d8c1f0c3a187c5248bbd17fa2e74019818f17ba069c0d585d103722e14115805d053a03f434e80bb0d26029c1324bdb983e302407f89d897ab16fc2ff4b978c4228125b2c04702aa2d8e1788a428a5f07a427b859116ca064219ac1910cd219c433386bf0d620cd41b0846d0a5d2b3627d86f0943301cc525491988a60322470c081041a2bfa46cc4f709f62bfc5df8af6850701cc0aa80970505234e02e806109560b0c086428382a2079c14181a7037606e409a8ba9123200cc02e8061095604342fd82c716ae1d9a141c08f022a19e432f8ba9120203fc09c415580e60544141808d02aa234c5ed48d5811a05440f386f1034e2d8c33b851f1599234e0aa828300e6054446a895d11a6095c62c8b9b0c4a30ea469c28302aa234a46ac08d17a9234e023807305e204b4046815105da1c3c0ee81b9037a2f4c0688013001a28620c3c4a70bfd05560c38283183e29a4019807302a2079c02389d1015230ec00f861d0c3e2ef45fe860d173a063c5ee81a70356131c12b85d103720a640aa80bb07a609045708a0f0266233e06880130301061e1418073030e011a1e9c0bb172e02f20c3c09305e2233c01981d511b223840dc805d0212061c5cd862518762f7c46983d2830f00cc049812d11c206e402e810900c22b840ea82f102a2079c0c78257079e306c2e088d5030e034260dc1d50bfd2f7e0468c3b0076008c4fa4bc381a2004c50cc0af049e0602470c08d1431) (ReplayFast.packedGroup 6 0x384073861d01b9039e0f78151177a2ff462c82cd035503860708a4301ce2fe406e40e7812a07bc0a880fd183229243978c410372187c031805d0cc6199c1da8035138a295c0738a6282e70bd42ff40e78042136c1c1817301720cda070ca5505f6294c12d8c591736189406ec03b003e271205dc5df0c0d014e01380470052014c04a809f0a9e02ec4d1832b14f902ee2a781ef02a20a5c0d586790d520a5c1684053804e011c0f78151005202ec0608053023e039c4d1801d0076187430f8bbd17fa2fc45ce8c5917ba06ac2e8829901ba038402a860d13e2131c05e84130652195c18784fb162d039e08f81ef02a2083c02789f10152007c01d861d0c3e2ef45fe860d173a31645ee81ab034e131c2e8829901ba02f420986130b4e19f430d826500560712029c047004e07bc0a88053035206ac14b82991346007401d861d0c3e2ef43748bf1173a31645ee85d113e231f407341a983de19dc5f38bf717f6309401d804317ba0f54011801d06e20d5427989a7169626a2029c029008e009c0d480bb04b2014a20dc5590aa10d6e5fc8c4084b307bc09589f1003e00ec30e86e907aa02041008b1907c22c520d4c1ef02a20a5c12c81ab01fa19dc5f38c1917ee2fec6128c410076010c5ee83d500460dc41aa84f315562d2c55740e78152040c30680e700aa02f4263835b08360ca40d441c382a2320412d8155933e070c4f540bb817607bc0a88155144e0a5c12c8c81035603f4511867705f62fdc5078c410656285460c896a82ab07bc6428ba704c62c0c17d805394fa1cb44f84027808e00a40298027121e055450585530959185e2c286028aa70bcc1928a42895b04cc04d81ff03de05441798a43138a194407e81050c2e25da0aac155024a29820aac15505e60bbc5218a53026e097c38d865c82ab03f40aa897705de294c12f855282ab07bc0a88c030372069c33b8bfb18b2097c1778a52804f028c01382f31226045430c8909026607fc0aa88ef020219420aac11503de0544328808102aa12b230cc2ef15c224ba013c1ef0ca60bcc3308619004e31bc5348115026607fc3288a688cc30bcc0f782ef0cc2009c6378665942a2b84552466182022ec2084c9b9021227aa329c65305e631b44c08115026607fc5b086508ca731b41778bd28ca307bc04083d51759185e601808102ab06e41ea8bfe80a7011c0f7802900a6026c04a809f121e24c448988ef0a9e0a5c080865080a7011c0f7802900a629544878155148631b44bb86170c9f04144e245538aa607bc0a881bf17d5185e013855398de29220aac1ef02a231cc4bb8c6f05f6292452981bf034e096c5f64053808e07bc01480530c2e18642a9893102aa244a2a9c1ef004e154c6378aa88aa707bc01385528c33013c5b0461782a20a0c30b89310386240230bc1ef004e18642a9c151038631bc4ec4283820627c40f78151052e047c0d586790d520bec167825b13d5014e029804702a20a0c239c9310cde02a4480428380a6011c0a88ba9134619bc054895c80a700a402981d188e631b45b0405380a6011c0f7815103a224c414b811f035619dc5f38bcf184a038c1ea8c791211074602381ef02a231cc4d18297023e06ac33b8be7179e309407183d518f225aa05dc11f023a289a029c0fd008e00a41008053017624c44778297095a07440e982b1050502ee5b080fd0175153e08f811514f912b607e8c0308e71a44489405380a600a205dc02d00920fec02f405383de054410c82fb00a6268c4cf8073852e047c12d86aa80a7300c498892f04b63202023c0291496011c48f8073131a014c2398a6d022a02ec00e865488e700a4179805281cb165c2ff40bb82020bcc5364053808e247c55a8ac103e201cc4c6808508e6009c54b801d1496039430e803d0c52015402981b913be039431f80a9038602ec05e814b04820cb40c08037158911ce5258073095a2632219c48301d1055614b81548507153c3c24073808e247c525807311b629b212cc0e50c3a00ec00080030cdd039614b81f118fa2ff40728007035501ce0148047156a292c12c8283123e277c054801f0cde03940a5814f0ca62a5c321803300e50c9e17d802881cb0a5c08f80e484b300a40238ab5149603f412c828385e62b0212cc91f18322a5c010809503e20a5c51a867717ee010417d8abb13be28d433b86650042053c054824302a630540b981b9064e017401a8ac483bb0b6c0404155822a1942049c02503b9022622580d2808f00a4525804714da31b44c6810117c101ce05d81cd1455011e55a8c71152e31b43b389df131a040c0df87330ea20b242ad81e0805301cc5278ad1156e0a0c5758047005224a45708a1f011229cc08a808b0126265c00e810108e5024e04b808b022a07bc469805700762bfc30e81550dd102265688ae1143e07bc0448093010601ac042899700ae2bfc12c8af704c313f45ee86710d5a15da12cc05715fe2b440f788df07ca09642798bdd0ce21ab42b9858f05da1c6212cc3e5169a0da41b68af1063a0c6c22c855315f20e044f28445086622b2049c15103de024c4cb801d0076187430f8bfd17e22e740d381bf153e279405481030c1a02f402a830708620ed41948af1006e0d12049c13303de2bec049812104b20f541f088e084b31ba430e803b003e27920aac3e115f502265708a1f0266)))) (q (q (ReplayFast.packedGroup 6 0x80c0ae819a8e372e94061471983fa2e320b2c82d104a0cbc40c416382c605942de471583ce3032389c60d0592017a388c4fd06c502ae05586b88e1f0eb41d9849d0c851bc61ec86e88dd707d40938be48da304c415580f28d5704b404046a387da0db2349c1fb038e05640d744e189861382348c5d908ee17c233ec3ed0c0519e628581a08cef0814040466f814e02ac4a44667816603ea332c0370031198626985e50b79196e0f3814f0376069a32bc3df09ea0d7a30cc3e90c31194e1558b7c80c3074c04a80608ca32af412e8a1a8c9f130426f4647894217fa322c5db0be5190e21284908c7f16dc274462b88fa154a30dc5550bfd186618c83688c2315942ff434b89ba1bac3804177899e05dc2754343868600441a5460d812e01822e8c3130689169e34782448aa7126c20f84428aa31b3c37784dd0b4210d22a7c41f088d141e3688434862b16dc27584e9006e0c541a2441d883a110a263c2bf0bfd12b615f824e88e7132c2a54413828e0bfa1e6c49d0752123a1c5c41f091d0d4615d85fe828b16040404141828a05040404337841a1632195c1ad0a990ca626584ea864f1b34370432582b206c218ec2dd0c0d0c3e261853c860f15845af42d197c62f92167c3db0dd10b36006818085330c441c58366851300d402f4283861a0df401e426588a61bec5ad80c884c307ac167425980460234619424d89a2152a121c1eb0c8d083e252811083ab008c1bb803d86be318401e41d183a2244c042898083a3022c04388ee838b08042ca83e70b19070e09780ad01e505562ef860482a702cc11780f2827704bc06841378246098c0614109884a1264247410781e603dc05a848e81c7088c03f840c81530e6c02640578a02141c2de40478d520b42015c31d063616f2014c1f1052e2eda013c029008e009c041806900ae00ac492808b010a29c44c888dd015204ec54c40a993c6007c0a680a903fe04b46358adf15ca0df427d804117460642054c14d13c62b6417d8ad70486096c38f818e8127098c0718649031d00ae02b8027005200ac538808718da2642015c02905e6015c5268c731322278c0138069008e00a456c810305f62b5c12d8c6f15320534015818f177a18fa02bc0270106011c01480930116021402b8a4312ee27141798a5505f6294c12d88d70c76090c09d8a4880bb098c0538c590c92030a02bc027012602140458069008e00a402b898100ba0bcc4d1405d85f6042202bc0270126011c014805d03fe022c0a8806901060bcc4e880a9003e0bbc5d8813300ae31ac5488a8709fa2f743788669037218441848a81006a1912039c3170689017601380930116011c0a8806900ba29f44e882970152007c0d5867717ee2fec005830700822f741b8835109e60384543405d804e024c0348083008e00a417d80730152007c0aa8b0300ba00cc554824302a606e40e1810704aa1d4a02ec8e500d2020c09b87151832017455481b902a5070e4728063079a0f3c0d4c2f90bfd05560a88297035619dc5fb8bfb0016010462c8bdd060e0dc41a8825b09e60384584407382a227c403989ea8277306401981370e2903861f283688127009c02380290126243c0418c6d12ee021c5218c71009a29241c881bf14ba2b345314093804e011c014809301c104de0e98be8812704dc04988ef010e0bcc489409380ce01a417782f316c205546378093010e267c4c3802b173a196c09d4093930229e40498a68826f07fc035806901062ea4177892f15c22424099805718d62504130893881c3011c0a8802700d200a40708473026e31b40aa80a90cde268c0438a7c82ab2744043895c826f011c0a88029004e01a40708473064e31cc637810913e2268c5818093155104260a88297026e0552070c109035205440708297035619dc5fd8c5904b62c3a0d4c10903520a0c5d481c3134506a60a8893100e624ba09bc25b0c55042617d81d081c327c407f8a7c80a715fc3014027804e00a402980e113c62934179810881c3014c0138a4d008e2b640708ad713c607d412d811f003e1a8a070c02700a600a40708a4c82131cb453840e185f629c439689e280a7009c0148053124a038452682ef13222b5c1798a71022a040409b865d0c8631bc4f1802b15310376116824c80a7009c56c8029124a011c0298ad701ba096c0fa814d031e19b433582890486278a070cba9124900ae054802a81bb31bc54c4053949a278c636899102060bec5f04027808e00a4013805301ba03844bb82f314860c94073c01d1595038606e82ef14a6154c04a81ff01c2187432c8c4114920bcc60c8c23148503860f78bbd0dd231641ea825f01c2282a06ec0dd024204541798a8c81bb037417980a305de07bc0ff81090c3a1ba41ea80e103de0424311865f17a6075407341098076010c011801d134e2f4c4d7837106fa0e144d489ad0622116436e40dd85e607fc04a81ef01ba187437483d501c22f1417780e7191e0422073ca0f190a29e2070c13301010376620809503fe00ec00d82ef01ba30640e6806104460bac255855f0bfe17142e0818281bb07bc0a8866514d204cc040865107aa03f4606869300b9014e01380470052014c52a80dd01c206a4073861c835325dc00e803a81c3009c0298029008e037452a8977003a00ec30e8bbd18b2096c52982fb1486193c32a40dd94aa) (ReplayFast.packedGroup 6 0x10e21dcca7909c10c9e19383b88ba718e433984ae8743089c2e986ec8017002c1ed86c507410ff60b588e487df0fbc1fe429b853614e25a5c39f07712ca618b8346963b00ac1b74b1b866610d453c84e29633082c3504b178162035258ac29117052c3e2138a96960715ac55a4aff82ae1452157c2dd055d2bf61968b7695f715ac3014af9899213b257bc55d12e92bc62ae84f095d7177c18e46cd87721b343694ae7801e005c1a245298a521da2572c23b05590ac62e685cb10cd08f6096810c847708ec11e8018855f0abc2da82b0949f293c18e4ae385ba0bfa3d8c7b1073e1e62570c2cb0c0d2b7e0fd81b085630b745c082b1040e181205ec0bd173e04e246bc5c111ad2b6e18983ac9583145428883ed06cd0ec618983b094ab0adc52a8ac086a315841a84ad987c60c7c1d64ad783fa166226ac5e509aa16f2159c2b316da0aba568c5c30abe129c4bd49f18bca27c2566c2350569236640c88d90de92b262da85f2958b256c229896088cf03442334ac185ba29223c2c78508752af633a86bc957711a43714ab7844e091255ac5d50c0511fe23f85f0955f00cc03243bb80a20eea555c3eb01012aa62d9849094bb29740d84aa58066017a2d2c5a50871293e2da8a4e94c702e453145e185ce17843034a9f86662dd254cc31907d20eb2524ca490c0d2a5e2ef85bc952314844204a8d850e2032540c2c117a91a7e34f829e87fb0ff40404a7f884e006253ec5a90c0529e636a86f4863f0c7c18984e888bf16dc2d8845e94e704bc05680f494e31c8c34486cf048e169421b4a5585ba2952536c4c90bae143a534c4290b7929760fd8a5c94cb0d5c27f4a638d1e234a530c2870ea92976103859894af057410181b694ab182430385dd0c1d294e14982fe8a0f103c28387008053047c01449e387d6278a398c08b02710996092826480bb048c02e409383ea024a390c1e70e610dee1bd87208b3704842cd471187be1c42381c08f0e051bf61eb8c4a80ab049c37e4025804a015233cc20b0cf11c4e04b8712827702b409d4a4f856e2daa520c22f148111ce2ab8472839308140e44a4d875e0eb420f8313088d292e1f183ac949316d41564a4588fe1b8a521c147097d290615c82ac947b07f40cf4a3582ae0672515c4cb0aae13aa28bc1170a2d289e18483609447025c0314a1f83762b22307c3eb040e151c2c6403d807a183a16fc15105bd287619984e08e3f1d0439e84710e9d18a6314871f1489286e2508442942b149450a4a19903a28562948846902f0ccc1988816941f19240634a0b8932107c24849f18b7a0c5c4f5c4d50031279618886dc93c7151c38749df82ba2dea4ecc5130a1e09f42f180d893a3055c0d049cb80220d9a048c4fd012110d6208843492f3053442d42a1897217fa0e4c2a1039118be043862e8c5b10bc2de4629820a03fc4bc418b804a029c08b8055010e18b43148bcf00161ba40c580c2938b04944dfc453018926e609280c29243022c09e4055820a021c02a491d8b6e111a48dc91d12360dd449049b18aba24ba34bc64d0d2e12d24d6c10f0bd9269e04681e90dd21ae430e80010075268e2ff82f7097d1c863908b1b070a2c72390c3810e410dee1bb837d06f62c824cfc1510311235646a84e2932307bc5ee46818cc61a0249dc9911275265e2c18604932324d41ba89428e430e0c59446138bda184c3904975899213aa28bc1f518a1144e28b85b10a2524362b38b5e91ef00745ca48eb91d62904081897e91d7041407f89748157047405548e991d223dc473810111e923a647488eb02062432474c10501fe23a24c6c55f0aaa0eb201ec009000600f24c3c4c109b9260e160821f060926062b28b5e851f176c14785f2831b310430e818d0dd1075618481d48b4f169c327489b84c629fa44ac4c90a29224e022800f0331098608c826090b707a40c4460f8c1e06423f5c1b7036208d415dc2bb055d0d76184837306b91c160a6809183ee0642016c02d01210e6601883988dc30fb41b446a182c206622cdc48501d10b5609381f905a90b7e0f7819481230244024429d87d6150c18f83ac85371b9c370410f8b92172c2e6859f0b36182c16f87050d42224c05d82cb021e25ac16e88951112126432180db0539043e05d834f041a0b2c4b582e305ba226444485890b060a6c14e80811136069406d80df0292216c3f582c900b2043a16fc2df112725ac44942df81760d3c2b5820d05be25ac17188990b12160c040889b0a720e7c200888c85bf02ec16f834f0ad6226444a85830212226c1ce85388edb1db4028873892f70adc2ff49778afa25c62ee86029033130c26e459d8b3a167c40c496b8bc20b7c3034941884a123c30c8466926312f42a9492f899213a22e8c4eb09d200dc2e849298bce117a1a5c4c3069614e2492c23304a5243e01a806491cb130c26f85a78b4e1bda470c5d50c0d1a562ee86948bb30b2c302447988f2176246fc5d70be5237623e8b5088ef11dc2ec48db8ad6182246cc6d50869235e2ae85fe91ab1acc34548d3844e091a20ec4a108ea1072467c3db0aea19ec60648ad8986137a412c39f090d14f61cf853c903310dc3c2c2470e5f1a3c36b428387ae0a0a396c72f0e5a272c081897a8e5f1cbc51e44c78b8a131a2ecc5d90be91cbe4df810512e11cb607f810112ad1c7e08189828e3b)) (q (ReplayFast.packedGroup 6 0xf2c14444638b5216b409584628eef1ddc3a180b90f410a7e11481a5053d276e2ad84d10a99274e2bd8ab48d43082435049c985ba0bf234ec00f0d39271e2b284ea8883129c19e84408d0317742c185108adb0e1c36084348423147c2b6411d823a04540908a1082df02340f3814f004206ec108868102dd21c64388c40817b029c08b80bc937b126425280f48c1b00cc3064825882a20924ddc4a9088d25f60fa819292e708240cc48fd810a00fa47dc207036d23d61f2836c8d4b028425f44b388fa17c2081c4b3020603fc4be44b392e6041451f437386e6256a257c011009110f64af89c70202274a1b9c9cf0202270a09fc959129e256c1ef814d06120dcc35240bf8c162112043c60b101900960438105004a02fc09f4161833e066c139816086a7182c3ee40e782620aac083404f81ce013c54d87328653128462d42ad855a26f217ac1170ca906ce24284b281cf039c62e8371083a27940808105139204145ed81b30236045c4dd42ad9412114c50041b3803a021c56540e798ba0dc420e89e5010e2e2407380fd0202041447f88f517b604c4479811712060f74229813d0cba19645e786e5018a12bc052848301e905ce25084be81cf31741b8810502022e2420e89e518da04d425084bf026a021c5c4841d18ba0dc44f2810501ce0bfc15b82c10bf60c0c07e84a1087a05cc0d982ad01e603e403d8113091e04f41de831315b6197432c8c73068e2fdc2ca800f003623f42a684d103360bd419483530dd10ca601d88fe855b028c1b8800d002a0d1c1ff83bd020e01ec11141b3894203f462e8371026a039c18182ff0bf60b0415b843d02e6021c5c4841d17b6279408282bf067a06cc247810701f201ec0898c730026029409e865911fa0b3457b819b055a0d4c37482f583ea07c44ed42ad936e2ae458041b381460f8c56d840d099616542a6417383f61a4c0d981af001e004c00b80f9091e0ea4194834681cf2e2407e8c5d06e204d425085c3097e11d421e89e5190a039c17a817318ca0f2403f807d07c6123c08380f50026003400a8c4d01660d1c15685650361039e2508135097e11d40438b8918ba0dc44f2810511fa046447d80e711fd23ee04389e7120623ec1ee81eb1915279e08c808706fa28244f383dd03d62eba47ec8fd13de0df44f94c8b82322eba1a9c35306aa1eba642c101020a31b647a89c993860df44e44c6585ea17fc1e480e50146103262ec4a10b86319450d847b08fa31745af8c6d07fe1e4c3ca4c5d98ca286c23d83c918ba31b42b087938c161e4a639c07500fa1032636c78700a21dba632c135094210f425f4c5d826a12843ca8c5b88fa12fa56dc3e315b5313e0798c4b801a312a626c015001a15642ab8346989700541a3423f802e005411f4c498e9e3116305874c847f08fc18b4b01822e31140614abf83ce085a55ccabf1572098c5804abf84be097455f40a9813a02a2623c15d040606625edc0ad17b530fe1f4831906dd12b6116828d095930ee27b87050ce21ac42964c3985a20d7c61bc0090311307e2ab8c1e98670f842bb4c178ac2305a618c499092130be105819e985b04cc06b4c2b87c6123a614c0b911a5274610589d0832f065c0c042b98572094a612c5bb0b6a118a534c5c514d1037615f828d01b9308e09480f286bb0f741ae4c21823a0312176c2ed0bfd24660928918983f132c2a64c1d8af6166260dc57b0a991b0636786c0960b098c5824c15811a00fa195c4d1065530262b0821f0b31300e48e84ee8657156c1954bff8a162e8a5fcc4990c8503b624f80ec82ef15940bb4af385722bca5f9c1f91861090e08c824286b7022c1ad46a589fa1a9404849f7822e27da5f8c66d0c4600ec001819097db0ffc2bc83ac8433087410c808097d71754301820d11c1162e2ee858b0c092fa62ca860897c307143044bdf8172302a5cbc2c50bfd2b8e0508c048aff052449d41458afe0512569c60712770b8c170808083c70adc57141e183c6078410c81b686f70dec49d4aa1899a0cec27445098a1216f254dc2c3028e083a190c427064129a6116866093330cec21084469327178c534498993122b4c4cc81bf154126264c481bb0382264a4c4c989037a2a6a076c0ed172d06ce0fd81b297bb00c40254bdb825e034a5e9c253046603ea5e1c55d09d52bce117824e950704c407d42cd80260b3252cc03709d127de05380c4926b087c0f14621950624d457989f70c4229625dbc21f03b60c0453fc205036d069e29a81a681b304cc0588a7f01b12ece14b8756976303ac24842bd857a0b625d3cba7049d2eb62f282370b792ea62f38a68974f08c41198018846f08dc5d34b9d884a2e725d3c239003124f6485845312792e8e105819a92532494129823100310a0649485e70b760a025cfc55b0bfd2e7624f848e805305440144b97885a124216cc4a50bfd077616c81dc970310ac1d64a43894a290a5bdc5d5052217d243ac88108de21d2520ca410f512db623887a094831e5423587b4864b0c9452048d591aa09125b5c5930c052996188836a9043130c29c45238a4e148c4104a53857a051c16e8a529187104420788c28adb15b453243b9877210d25b0c5d708fd2366198852511b12d5e20083f1010129e610d830493d7178c2de86ed89a627aa26ac4d500311b1601b834709c3005c0c244398e5e) (q (ReplayFast.packedGroup 6 0xbca067c95f12c22ffc4ad807b03320f7422683790ebe033c4a34637856a2eca1bcc44f022601ec0cd819917fe13cc12b895b12c6031c1bc864d0d7e0d8e22983628bd7095c03a807b0332311c0ab8951129a07cc31b85eb18ce239a31bc25700f606640078075008a17de4b187a111b62594473808b12ae044c2fb8257181e25340108c2f188e00ec285895117ee256c2458ca28bef236c4b288e70116044c2fb894d004200ec30e8bc512c2031c2258453089e256c4af850b071e1a8a2fbc8db12ca239c4ab85f712b618dc4b047a191b625944738957022601ec4a981eb1012095c3d0480991ce255c0f5808b172225340108871037206ec4a8815d167a2ccc0d8895b09e6151c141895c8f43022c64482d28c6f022c089807500f60df422983dd0c6e07e40f581f112ca254c4a88595038e088a383c591042d19de12b819885cb303c17286928beb07dc27b81890dd2000c3d0452f810219dc10481ff12a2253c4a98151177e0234297885a8bd704b44a5870712c114b6296850b158914b62258017158a14661f6836e895f079c051895288f301c403481e50146314c63583e707c6256c4b2895d09ea0c341ae8c6111cd0dfe0f381f312a6259405183e718a500c604d81fd033601144a3803112b213cc12e894b0136258c12b80a912be0dfc026839112b6114462f8b5b144d0d765c480a303fa258c633819b16d20bce01784db15f21d8a13fc09f18f10976179895b04fe258c054895f17122564184825d18e22d4c26d800f001a31ec4a3845106ba066c5d181fd12ca14b44a9435d95f21184419425d92c60bcc4ad80a912be0de413f8cc512ae25542f5835d0a32251c228825d1012203c23c880a86bb258c054895f12aa17ac179895b1712256413f8cc512ae095c63884db06ba251c5a9827d001e17d44238af91746213427a896486bb048c2288c5d0c9a1afc1ae896085e702641794335872212bc5a4428184c6316433886bf08a2289a13fc94f013209fc4b2828112a631bc0268045129a00c4054895f072204fa140c28112b6258c2c88099009a31c41b8838d129a136c61d427f929e026413f895305020bee4ad82f387220132140c9630152257c5c4895906120de427d81e901320114638801b129a136c0a6833484ff02a4100894f0132331c17d82f304fe28441404cc792be258c17d8b5105e625544ab825b0bd6203a140c27f02562d4c006828101a533166628b528a5b16442964cc592c60824007819904f2251c12b819b09e60264096808107aa00c44ac802f198a136c57c895b06120dd41af881d0d760e6c4b08b5912be049462e4cc5813204b41048c68977f13ec27b895b177e2592661c4f3040625440fe8953041625940f287150cf615d4660c59112c50656091826317ca2fd45fd80070329198e4b2865b87c2258208cc1170232187e4a3827912ad05c60b8809d11cd05c60a781670a16256c4b184f3010601e4010837d007e0a0c30e861f12ba2ff4051866312a606ec32d81710a66136c18983bd075932fe0f381bb10e132f610488d1002602cc65e85bd1752178c0d04cbd80260824281819a8d6b1ad45e28cbd04ae09e40638946997b2cf4599895b09e60d8c65dc37d12c532e61c2808d196f18740214cb58142252a659c37101060274658c04311cd32be29981b6995b13dc4b14cab800e0642654c09b0101329e14a8ca581fa03ca630c37d06be31840214ca383e22f9262bc1e903de254c62b8950968b0c645a24665862e1992650c8d1188200ec4a6801b02ae008c00c831712b1327e27d8962957b0274633460f92a225344a981d903761fe2245c3dd12c10ebe092896086a3081c1f585470c1e0eb41d78017091606dc1a881b08a5b13d44ac84db06ea195c55e852c993b2e444a64c9b963a256a64cc63d03121b2400483a492f302744bc837118ed25e64b1859103ee0f7c27e89790e1215d24bcc4fd07be2f8c5fd835f001202422b9c08f02360aca297c06709ee264433886ad0ae614d4297895c842b164427b814b02a2254410281b7055625244b083e1024208522b9c59109ee07a42b842b38b2213dc10ac1e9031230344bc82150296054433d894d037225442b981c90ca62df429982a70565316e27b8c5a8a5f044c037852f0142252c08d89608a5f0fa42c884f703d219dc4a88151132214bc3388bbd03761ab430e894d0ae614cc54c83bd12b2096457788e6992f049c4b04c959292324e090896098a331444a34c8f988e2542646c6bd0c4a195c002803e991716444a981ff18d5321627e830907be0d9202cc2c900b2044222bc45708aa16f2636c45d0b792ec624f8bb08537105414d4c65852e06aa62fc11718bb11440634c5b83ee2f32626c7530eba02e4399470787c21c1a537c37d0d61226e509889b14dd2f6e05980f297ab026c0264baf8ba20d0a314c40f08da10da21ec6290879121e23d8a1a85370e7c14d848691d716d42dc850e8d63007429888fd0c4f1ac4313437391d60dca26dc94d09b6256237dc6fb18be166a580c56309d12b6e2b08bd48e0310541cf83a10e0214e2565c2c311ad249615f892495730e9c2474a3f812a017a508c3ed18f117de0ab8bfe8b47168c12243c38786025c1f1840c88c717dc05d834f097e08342318ae2941302ec1a789f3897e279e17082e315c51e8630e803a8797) (ReplayFast.packedGroup 6 0x258402a8483090a257407083ef08c9069e0568949000a047c034894f0cb6303433d8b9b12c232b41658069129e02bc05680050026001c6198533016a254416f825701ad04ce00385d90bc6179406b40b5836e0aec0d84069815a252405880af000a234405a825704fa09e42de8957023e069c4ad8133036613444b2806914ae0f7c4a88297035e30346438640835f295c4a88007010602041f1895d0a6a204a0d3c0b5015e02c4468827d0b7a004c282819a8313141428685bc82e30e9405bc295195d001605b8965000a160c0c481e50267004c0cd40b7800a06240f280130ad607e40f9895712a202dc0cc819b049a156c16b81ae816f06240f28013033200140f989510a9207e44ab856b016e06240f2801304f6143c0cd40b7800a062446880b712ba05c4099896482e3005400986790a16150c11c81a68267079400381ed18d6254a05bc00503120794009839d02e208e40f7895704f204cc05b896503e625445be855b049a066a05bc0150a1614642148cbd016d07be11c80050312005446881f903e225944a8850b0a8a069e5d4851883270274040413382e2062413c89470472095c03681e5014a005400380c316b2188c09983e512a202041558cb3016e10a41b341718312079405ac013033100160c481e5002606640c4800512ca07cc4a88a5703f20b9c4ab400587ce0012034c239015a09e40d34005831201c403481e5002a0034009800711a202040c981b712a2079c0f8895312ae32a4473819b09e6140c285817112c6256c4a68c0f04ae2eb413c8c61016a251c00284f91291064e0f28189002a003400988d10476064c0cd81b38a0614220c9c015052a06240f280a5002602c421680b5128e0ecc4a4895d032613cc285895b0df625820d3c2bb13be0ad20c9c1a105ce1fac5664189929e057e0fb8965000e0f9c62b413386fe07bc4a7412f85de254a096c3eb0a861c3a095c00701a504a608b80a5000219bc652865482270fb400382011951032e1008c04812719c45de86bf0c3a0d7c0028040811f07cc0d34049813a0132022c00703ca07b465489528063098c507897c800f001c473825d129604a44af80cb0c9a01144a3803112b60e4402440318062253c62f815f025d01160478953000e239c08989630062253c03a813318de255c4a6804503ea05340088093032104a60478953000e239c1cd8bd4822719c4065c6bf0092258c00388e70062253c1b8839b07220e5c4af895b12b213ec513844d12c1023e4b1800711ce09744a58031129e044c0f4808f00920dc41c8895b09f6122c61c409389e613ec5a4895a8093001c47380750099001e4b18031129e001c045894b025604a409689471292255c13180490126192c5ac80031736188c06584f312f9001e0038031129e044c0c4895b09f60df461c81f512ae057c5d280428313064c4ae8031129e2584003811300fa23442fa896505ca257c0d98c35188200ec4ac894d0036000c14c8311169a178c22a84f30a0216f40c4885b047607bc4a9869312a106ce018894f022618745fb86e50dd6255c09881b312910b96018894f12c20e14021861d17ee2f143758957026604c44a38949089e19bc61041938062253c003811303260dc41c489590046316c4b2836303de25442a382e486c7044c5ca42e587f62a620c9c3190062253c03e807b11a218643188b5d09e6064c4ac8023070600fc30e8bbd132225441728b670e1e1094077816382c606da172c4d10a8e14420c9c6310c320c6403e8075077a103454c841d131a13445d7400780fa01d432d896512c20f741ec895b12ba0c640038371070618644ac83bd17da1032003c65b12ca01ac4b083dd12b6001c65b412f84c6255a003cbbd18fa2f140388031129e0b9427989910322064c4a8814b000e04bc4a3826312ae04b44a589610df20f64225844f12ba18c41c7895e825f044c03e807b025e25244b083d912ba0c642a382fb836e0ecc14a843285cb2f145fe82fb12ae0b944b042fb825a04cc098894b128e19bc4b086f907b2112c61f895c85cb01ac0388031129e044c03e83d912ba0c6461f8c51025e252438789e30a6625440a88c6483ab023c046894b04ba239a0afc113026604c44a3866f137e2582067c1ed0e0d032e020838306fa25645a6895a809304ac09489470c6a2522018c03111ce25ac0ea4031809200c4095894b011600ec311865f006204ac4a5811302790126018807b11a20084011894d12b2055c0cd81990bca09dc06586648063057c4b181d504ae09744a580cf12ca251c0898abd0062254c04781ed0b22012406382170d0a192a067c0cf00ea003c022815f928e057c172894682bf252c09689570252252403d815f0332033c12b89650c6a192c6438bf282bf252c0968957025225240af815d0c6e2542172c8e701160b944b280cf02ae2534010803b0c3a2f142fb8113026214b433780c485cb239c04581130cb617ac17d800100422f244a681ed03e617dc4a982e512a10bee089808b0bd613e45ca894903f204c44ab42f392be113c4b0404980ea01244af845105f501262258ac500fa01d41c989cb0091075603a807b1125033e03d819b12c62ffc4ad819904ae13cc0898075019e0bcc473837d0eb225841ee81d5128e114c1b18b5b018d07561ee812b1296022c0ea839512b10bce4b180450732))))) (q (q (q (ReplayFast.packedGroup 6 0x244a380ab04c6255c05b8964819302c405780ab04ae00244a380130a16304c623819912ca258c4a98951041216440ea895702461c543428abe81670e44006804a816302cc0588956816702bc0558009128e098c05940b18162239c1ea8007013a02041068662816302c4035806f07aa02bc2798009128e0014052801500860dc41b3844b018a2d645f880b3929e142c33140b1802a0f54052806f0012251c30e8bc5018a112c1b3838f05e502be00a83e506d20e44473838912b2008c004837106de112c4a380a512c204940628b590c460102055c3e5001a02c4055804b11cd02ae0578953002a02c41b3842908960da40048947014a258409280c916b207542798009128e00144688bf1129e062428580b312ca25241f080aa81630dc40588b590c460e4447380af12a6075402140b58712258c61a8958816300244a383af0012251c05280c2815f00244a380a5012208040fe81ff03f625944a7895712a2258c27b82df1736192c09b40ad8c920b7a048c00718d5015e0fe80130ced011e1ec89608053082c3314009800a029400a88d1015a02bc0588949005202d4004896504020834103895312ae25440ea829700ae011c4ad8961025a25742cd83d91771011e014800912ca082c4a78047040e25440a88005193e0642023c02900122594105894f015a25241068957040e254414b81510402254c0ea80b500fe001405280150cd22fec5f38bbb17ca06ac07483d70a66011a02bc02900122594105894f040e25440a8820112a60754106895700fe02b44a480b1015e001446884f300ae256c0f78c2703210026014800912a607ec0fe8951129e0334334809109e62642048c0cd0cd200a4004895303fa253c0fd895102a20454048895a822b00a4004895303fe15ac03f801502aa0dba066c0ad129200a4004895303fe255c0fd8951052e07f44a78151016a01fc00280a5002a2f9c5dd81ab01d214cc29a804789060ecc4ae4009805201fc05880af002a004c4688009129e011c4ad818906de03340ce4047815a25240148009129e08244ab820312a20a5c05a81d5000a0f7c02386388013075405a8029000a25841f0800911ce32b412e894b03aa3034342899f12a2081408a8956801302d40028be517c630345cd80070266256c27e80911796002412b83650896035a099c0b5005201fc003812106e215bc4b18459070a257a090cc5b12c504566608702816f0acc4b140b5815a3252034c0070a5e258a014c007016a020465a813312ca196c0568949022a02dc014895d0266259400380b50102020c034894f000a029400a80130c7230345e0867b133e15dc4a8853305f502de099896500d232b44a740298266259400380b50102020c034894f015a252400280a500260f6c014895b09fa02844a581150c7230344cf8bc10cf625844a8859b016e15da014c13312ca0f6c00380b50102020c014895700d2253c0568949016202bc002801511a204841b784f30bba16f426889631916233c2ba81150e12252c5fd827f032208544a94121826625941ed8007016a020404180ad129200142258961024212142e94133800e02d404080830052255c034894f015a252405880af000a029400a801311a218042de8961024204cc4ae83d90de2121431c863d0cfe2f0433986c90b3612dc14a844b02e206dc4a8899f09e616342c7821b042e254a0b8c53309a20e9428c830d12b504ce2a181f8823f0bbc4aa40b5826602d44a880ad129202c40b8895b07d20fb44b0849712ba259409084850a6a047c41d417180d2253c09980b512a20f540568949000a05c44b283eb12c225740908485182105c61ea80ad129200144b084fd0242267a099c069015a02c40d383e3092e25241f1895d12c212141f289650a26253c1f2895b09fa20e205ac0ad1292324c1f180ad129200141ea8639178218f436480b5014a004c4ae811f036e0a542cd8960823f25741ea80050c7a1b245f28bf70a6611cc08f848512c1047e1ea8015001a0e941d1830d06160ed44ad8959068e0dc41c68cb0816b0f54052801307da0fac4ad896112ba12142cd830d02e100a60568949015e001405280130596047c09981a703622f0401483d507da0fac31e895b12c2257436484850b360c3414b81af074900a60d88bc10266069c0568949023e0b2c034894f016202bc002801311a200a4279805712b607bc4a880b50a66151c4b0895d07ba121464c41ef823e0014052801502a20a5c4cf899101d20f5c334848312ba2f9c1d98533035500a609981a7015a2524002811f00d2253c00a80af016207bc31e86c903622f0416580a5002623444b0802912ba12142cd829712a202d42a285330b7a0e94186895b08ba1462014c949005207e61d983ad093a1242014c5330a8e00a44a841ef91a225841ee83d912b62574096c519025a31b20d8c133034e02b44a4811f016202bc0028015000e188c31c83d50102258446883dd12b6015c65986e0834f001c0418c04826702b44a4811f059601a44a780af000a004c00389650266020c04083e507c6256c4b0895d09fa12140d3870b0d8e30cc37e81af8a6602d44a841a792c20f8c4ae848500d631d2099c965015a252408f8069129e0014099865b0c722f943398be3034e112c0d7895b190a1c444ac837117ba32ec47341af889602b44a48015000e) (ReplayFast.packedGroup 6 0xf841ec896512ba08345e8403d8072256c01788e7001200a44a78005000e234406880d304ae116c22c895f12c20f841ec896512ba258c18c8bd1070a081c4a88c59177a187460a82590036256411b89f1169900e601e806f007100f601788e700120754014894f03d2327c01e896280730024014894f005e239c4b1870d12c100a601c80090416259466081e504062544104895703aa00a4020867f157d01060ea8c970dd100e6020803912b501060038c68807300bc4738cbb12c600240ea802f11ce001c04083e712ca323434280ce8013254c00489628063103402a890c8013001c0188039129e02cc1f2895b09ea00244b240398062001c27b84fb12ca256c1008bb48063031c4b2802f000e00e44a7804518aa02044a8803103fe26444ab8bfb0cb61bac4b04039818e259401788e7000a001c62983d5011e256c1f1847912ba25840208c0f129a02240688038808300bc473830d01561aec354837d04ae02dc30a803904f20102047c1fd0121022601788e700420a0c1f1895c808b07dc01788e7000e01fc1ea8045007a31ac4ad403d86fa00f2022c02f11ce00140038039015e1af45cd83d301a100be04e808f09e601144ad802f12ca258c002800707ce2e2404089590416081c10683750612253c4a88957015226444af867105021afc4a3808906c1023e04e804512b6258c047894f09f600bc4b28005000e0f9c5c4808112b2081c106837512a2255c054899112be19c414086bf128e022451340c7800e0022047c02f12ca2af45d14045813a00bc4b2811312a60fb412e894b000e02040f2820b040e08344a7895112ae054402284f303222fec3418a1f15de2532017c963005e13cc27a895b008b027419a402f808a2e24054895f005e023c09f894c811f01144ad83df12c62e244ac837506120d7c35e8b9b009200bc4a7809d000e25e44a9808f13222542047cc5503f6071c1fb8222805f00bc024804512b60f7c4b18b8912b20dd4184835f0d7e027412e894b000e1c744a881f3018e046431e81d512a6314c0fe871907ee066c04781770445031e38e8951147a28d44a981d9129a06ec3fd402f808a256c1ef8963171225641ba830906be2f8c2b5825d129600140038513018e00bc0ab801909a6143c4ec85e5128e303c6238b93022e254c4a8895703aa328a063c56b008a144c4ad83df12c62e244ac837506120d7c5f1825d12962be4047835d188e254c0ea811903da2f92047c9631712136c4a68049008a256c1ef895906ea0c241af86b717ce027400389510c1e053c62981fd07c60fdc4ae82230372023a022c3e5000e031c4a7804512a6026c6294045818e253c4b089630b22011412e894b000e03244ab8209032503261f087030aea1abc33f40c792c6011412e894b12c2046c06489570196254c0ea8591018e1c0a065c96104ba252c08d83e1008a001c04d8c5512a2264433686710ce61ab4619853512ba318c5a240c987c2258c12e894b000e15cc4a981ff1951031e00286830cfe2fec16781910e0a25740a5894d063200bc00c40c5800a04aa061c02f009502de09281270c3d02ce00380a318a5024e08c825712a607540028007016e255c059809304e209cc1348947194204a438d409392a602dc0498956816f04640ea800504f609d46218ca08167046412b81d5000a0a5411a82610d4e321c5fb8bd7194209f44a34093826a0b2c181406b80d6254c049895500ee2e344a686250d0a02cc4ab80c3128e09c405b40c38c3a02cc4ab8077171a25343128685178a01e44688123016e095c1398269018e112c2288c9a816f2ccc4a880a1143e252a059c077171a2534041826d166602b665f8950812701ac311866b00ee067c12b828a80d701dc0358b8d129901ae0108083007d019e4a3812318a10156251840c80830b4c4ab4039928e07544a98007007200c4635895b06fa022c4a584bd12c211842298b3b0f1500c647381d512a601ac10081fd03f625944a7895109ee2644018895b06fa024a018c8e703aa254c0fe894f0402259427b81fb12a2264433686730d5207fc4ab8031000a001c06980d10896095c4b082d500aa320414a8483015900c64a381d512a607f44a781ff12ae098c100896509ee07ec4a88991177a18743368b5900ce00c4061844b000201041b8838313ca2562057c007010607544a980cb12ca31ac040895b07c602ac186895c815b03ec4a440ab86fa195a052c11b0de1015e00383e112ca01ac1c4895900460dc401f86230cbe01bc571813d1295002605180ca800b02ac4ad848b12c200144a78013001202dc0ea895303fa02bc279819a801300144a7805712a6075412b8009128e0494009819d19860662002c009128e001413180c912ad001605989530156256c062896509fa02b40048947024a114c00280a5015e2fd2064c0b312a600244a3825f023d02b6055895b0012251c05281fb03fe25444ab8263015a2462062c0b312a608040d380b78012251c09280ab12b6114c00280a50d7102ce0ea8009128e0494055895b08a60014058cc9f05a230dc1b240af8156256c0048947014a001c041808107c62584132895c815700244a383af0192253c00489470156098c4ab825f12aa04bc00489470166239c05880af09e60014052801503aa02dc1f68bf116b20314225836706e22f3205bc1d50162)) (q (ReplayFast.packedGroup 6 0x208c423851d109907ee2dc85b50b76145458c88ea83f308140b140ff950a296c07f89f883ef1264250842e83eb07d42918a19108907d64298a15104507ce1a483450ac625d20f7ca751336040452841ed915a1acc39389ac83d31284224411d966a111a060c0c1022e04740928a4683cf0f44144414f86ae0dca091c93d128900fe01f814f003e000202ac12304c6283c02a41e182620aa45ed41d5970e17b20c3c5c3030d071e5928add0a6a2c7a0dec11b024a284a0ddc74d01721dea085c10b0222127c54141b1803e022c01d41af811602144bf41ab85ba00120d3c5b50b7214420cfc46b16ee1b041c341958bbe0c4433e83688327068c4ed41918c0627cc303418f8f521d3c05c877c83130a7424741778e5e09220b8c9410386190a0b1c5b50b5e16ec0b140b38166125202ac1f500a9059624c8c2a813f16ac04f40938946024a004c2c50011057e24c8ab882bb13443404155843e305a0a7c01d11f9052e2aa8c1a82671584099413f89360e2a029c5df00a504f604b83ca826f15845db413585820782099c2c1126903460688a40825f0adc157412d8a4e2a42095c3110636111a094c03506260f141a3409f8b6216e404f41278bae29b444a897504162e42090c2c915b5001e05d8007069d047e2e186468233130428e84fe80af0b0402b41158d4a1032089c0b9087503ee0b5864e81d3021447b40d38c2e2b4a068c0d108de2db2068c78908da1e2a067c26d11c1033615b89c8819705ac37786890b46137a064c333018f08a446a40c5927602ea05bc5dd0b12180a05ac51b0b4d02ce24780f8816302c40598826805700ac1b340b382ca02c4196881c8163205c0b240af8e921e8c05c8778815b177430340ab87ca1182054c55b150102961168a6909a9027e015836a812716a44864091802600340c2408f937a17fa044c55f168101e62bd860480e30b14494406f89da13c42dc85fb04a501b61058aaa8007000c4cd898b03762652035c5fb05f901a62e0861080cf0b0c2094057843e0bf2023c39f064e2092022c3411251010e2e28b9680831594277403d858e094a01cc46d153d00be0d28ae880470ea420d400982f6094a003c20d0d55001616183008007000c56a81bf1545000e0e081bd153900060018257007a253c0008009095e323a001c03d129e00e44a3802f11ce008c000800901060014003804112a6079c0f5800312a2255c4ad896302ba0df402180450c3a1cac4a4404585561b4432980fb093e016201ec15f0001008e0508008800700040f5895703ce25440f6896503d2253c038806d0012020c03c802f11ce0014468850b167a09d413d8b1d0896328435a861c8003002405080030012011c4ae894b0916256c01c8947007a253c000861d178a2ef420386310c32112c2798cab0df100064a5803d129e00e44a3802f11ce0024001848b12b6020c01d8023016a00044ac8b4d13ca13cc2258bf116b21be201ec03d001201dc64e802f11ce01044a980090106310405686250d0a1874357804112a600f4001848b12b600240418b33167a13cc4b289630b22084c0dc89df0a6615c2020c0a3001100f612b803d129e00e44a38009005e239c05080a312961bcc4a9403d801200bc47380a10146024c4a54029845e0ae2001c0290006253c01c89470012020c01788e7172a00040108bc9129a095c02b4003800600a601c8028800700f44a98039128e00240418079005e239c3748be5172a269c30e8bfb0006112c021819106e20d5c279836d12b500f601e8039128e0024041802f11ce027c4a581171906047a01ec009010600e44a3895702462f945e786e90cb201044a7826300790106020802f11ce0114010894d00af055c00480770331011601c894712ae048c01788e70012020c5ca4023805e239c011804480ab098c0c740458012020c017803b11cd01064ab82570072251c091800901061ba45f28659179e00f601c894702460024041802f11ce001400380a10146252c4a986350486252465387308073002405180c5005e239c4a9803d12b611644af80391972258a01cc6e5018a00f44ad896112a600e44a781e9005e239c2258009010601dc050894b023602944ae84b509620f8402b848312ca18642c18b66807b254c01c894f018a112c4b081e900120f7401e811b196900f60048083016100e60628009010600bc4738005000e03442f382770072187465040398072256c4a98007000a034413c895703d60024041896107ba02dc3744039805e239c003800501a209dc06285e7001201e4468845908b600ac4af818906d20dc4035896280530ebc4a34009807a00e44ad80090052253c0f4802f11ce075400383e50082258c040820712a201145f2899f17ee13cc12c8b4d12b10116020803912b60f940038081041a0112020c963008225744b2803912b60f9401e80090052253c0f4802f11ce0754003859109ee14bc4678045992e255a020c965007a00e44ad80090052253c01788e703aa01044ab804500aa1862022c029001225940208957007a253c01788e703aa13cc022805586e2325c0904045805200e44ad800912ca01044ab803d129e07a401788e703aa18c42258195128e11644af8961024e258c1c28c5a808300e44ad83e5007a00bc03488e6807b25840048029129e07a40ea802f11ce00f40338957000e) (q (ReplayFast.packedGroup 6 0x26c0db80f3087a07644c48352805723d41bd4025846a17a40688481057e00ac1cc8025011e028415f85c5138e159403485b1063a04d2050c397005206d4574860b0619023e012802b046a17a406883970902250c15f85c502fe05f427384ad0492035c5b98065147226cc00e8085140e029c15f85c5048231cc5a7808f1526030421e8ba0804b00ac11a85e901a2120401284ed15f2027c1bd8792804b00ac11a85e901a20e5c240817f02fa092403289b3004a1dbc130873c804b2c841bd8631165a0f941db840d0142281c0128a92805708d42f4848101a20e5c3ac816307da08d42f480d1072e120415f82310b8a0dec3188b2d11ea0f942ee82b50056089411783b304aa2ba41428537135a182c391810f03cd058e0b1875916420dec36e80170022061402180b087db0d0c1e8c3c90485079e38b88c30f4d058e01b83430692010c2704041808215945af8135826a00d41e881e7147e01cc03b816287d310f4310873d0e820cb439f43e18c161da21d1c3a316190f7e305888c874728e4567825f07450f7625e8304803b007c00e8000867308d419c876a86df16dc2d9836e81c7028c071412b888e04ac2d985b706d60d9c560807f17210f6e0618bdd04110f560278a7a87a70afc49443cb8186095219cc47d16f508d611a846916f6034211acb15046a208a06bc0d7185a01ec03a807d02860c040188222846b0f2c58a8481057e0f4c15a8831046a0ce41ea43d790560e7c41f43d58f6a1e7c3dd832d15fa0e7c36643d389020f4c19c811510621ed43e3879f0f76147c1ab832d0ad90f4e3d482358f6a08d43e043cb962a214a140c49905010f1658a8850833f0cb40cf43bf8cc21bb45d641c3893212fa078c499038612645fc810901e22a6425f8bef08c10ef653186f6876716d447d81f90c090ebe2fe85fb180501164cc804504110cf645d846f115d07f62ee81db865616f20b1c16303b506ee0dd87a6825b04b40fe4195832a2992195c5b5067908de2548236854f133419541f9854e07e2052c5c5014904de16081368423173c10843a996462cac1bb894481db042454c80ec8613182c184433d8b760cf461843a580fa0b3a163c5dd058d00262e2800916510b1e37682c687472ba4586863b159d0e6e0fd824e872f182c1cb439982f208c21a8c239137605fc1a8439785be1da21cac0d50846286a1c9c47b0aa50e46305880483ff07fc43342b58bba0ad216bc56305ad0e3e5f08300871b101c13e438b87ce180a0c8c5b303210cde05d8337069d0e261138888870f1d141cf874a86ff17342e4889683bf0b042b081df02a907ee2d781fa85bf101416f42fd8b920bf21bcc0170022061412941c3884a190c24781c315321182139ca610ea503b6139842501da119a1b8c76d0efd08c6118825286df2bfc59b42fd8b96173444840578526015a16fc2fd05bd062624c818886cb02e43c2436383ba0c020c4c5b103110d862528aca858b0b1408f435f89422d7a1aecac106ce01fc0cc435182f22cd21a5c2e30281019e1498066867b0784303431989920c6219cc5c10ac62d0217ec97705f90cd63068a9a864b02ec200893a85b701ec16d832481671264059427f97be02e413f868c823b128408e41898b6e062430142c9859201a2195c33916010c9e264889506222b0218cc33d16010c4e2528b7e861b2f643fe4309905e11b441a42fd8a521d6217dc07b00ea088a179c0a304450ba617485fe85cf0d0448e84e885cb09ac039419b83362e8c56b41df954a077a16fc7590a421d9216bc33d0c7e110202bc9831812279c02b42d5893217fa169c01700220612139c425176104b60968273025a2072168c06b0b310b3e1098c4f14150b1e59a85bc857717ec2cc426f845a09bc127410b88de1d7a02dc00d00b6042a15cc5f90b310ad624c819082ef103c05c8177086d0ace21389ea855f0e740844005828e0012021c4a30085008601082f485571b7c59f42a9844e02d214ec39f082a037c34f8488852f00dc59a4295858a111c1048423084205ec0ba8018851716343044289973a14fc1a7420f852608ea0a0c1410102025c107423d826208f2141c2830e7902561108094818b03d4048802880a7014c0624095828a1822031c09500c50a0e05c87728087159c021428198622e04249427f8daa18a20b8c5df02e105960838492822b12640c881150b66059213ec5dd016e2b4a13bcbeb04ee23820afc5a90b5a057c2008ad280f3157c2bd827b16be100c1f983bf127601e42a5427b8af629f213cc60705c209de1718b5683ab075439184d90aa109d6029840b018909ce28d881e80f316c403c4271873e0ccc3718469086a1b4c3738b03104109b61cf833315f60d2a132c585069d039e2ee8996804712741d4802301ce124a131c4990b6e16c424785430c050986028878684bb160c19540ef8aaa3072056c31d0b5216cc16e80ad0c120adc5248a4f01e203bc24c848f011e29542af835084b312042ef864302762502126c58312e1084626282108493158c12142478ab2090e25184c6830f157c0c3423b85862f1a104c20904a508e601e85bb137508de01e85bb0885085610a8252846b103c46c42158b76286a109c49b0a9d0836259847d0b66286a104c5bb088d081e2d282468273046c09c42058b76093a101c561008507fe2368b7483fb) (ReplayFast.packedGroup 6 0xe5c3b5400f8522003c0fa80270086090c12382bf005208c41e781b500061d42013c291001e07d4146800908960afc120802b08ea0d0c1298233008a0bc45f78055188e02c40134055868602c45568a2d158e2c440a68054808b0d0c1808b9903c202c449b8aad145a2a1407f8020805f0bc405d402b801e0a3400482bf04a608cc015814917de02ac206400f87fe0afc007823105221714120802f005200f404781b5068602c40608026807b1554150402f857e0a340048253046600ac5f78c2480570c045cc8c24804f24dc5568af502de2b72007c41d00132c54004800f004b2a6c2e283cf0625003e004800f090212a415f85c5004a0d4402284e705b1009615f8009001e12042548147021a2a6c2e28313004a00d40948061000a08f401383590d89009e240803d005204fc3334025895208e414a860c802300441a1869d046e0a5c2214011895212ac1a1400f9486002615f8025001212841ed4009804a0afc0048011001e10fc46b80250022003c21f802700120ffc10186c4801f004401380370012009415f800f088610840c388d7068d009e0088009057e009c12980990b6a2daa013c025057e0852008c009005e0a3401282bf0b8a020c250861b0256111c224836f0021005e1fc840b097a03941b1401187f2102c25e8032801f128401240098eb200240088179014a00940f48025002200bc1468291001205e4250812b03ea0ea425e844706de131c234821302b2056c0ba801301aa0a1415f876b05fa17b400783c108360282007c15902ae005c0078c7300ca15a45a38b390a66009c061830b07b200ac48288f11216246c48a83b7031502961e8869c81431004035c3f1006724ec1c740118012003c00b83d280131d640128033002200dc59a8a1b014a00cc0088037005e0614125829103ea0c8c14284690132159c2ad800900d6171c2f680bd004a00440178033006e029404c824b030a159c62585c5058d0046017803300220a3414880a503ea0c8c14280a101ad0046017828d057e037400882530b6a16e41ae81fa81bb0afc017892500660a3400c831103f6094a06bc76b01860bf42f640c38e4e1b0c39186ef0186261c305884a818721045988832817b1c9c36c87230dde02f44c38819109102f642088451066084442140a58066009419d834107a6139c59a8a1b0133009421f84c6806700cc041c2bf004a12841044033804a04740068011006611140fb8448806700bc1488025023a05fc0fa828d001a03540bd80330036084c21884a1098e04ac22385b306de28d404c80a50a66091c3ac8c73097a03d430185410b0a103404180bd0186246c48288f11256245449381510e4102f651689f901fe02f454240c386ee06bc5198a0106e602f454540a5804a128422385b3098e09e42b44099804a04740bd8099048e038a04cc02f05de0a3401284a10256111c1b785b3038a1812035c339078901362ad835e805f00bc15f8254805f009415f804d006e01ac0178025009a128436283c9098d013601284a1057e0132035c33b174d00be15f8255004a00bc0be82bf0b8a090446e812d06be072c0e7806b171e1d640508099074609bc1ca40a182161daa017c17b02ea05f401282bf014200bc2b38c4b068e2cd405283110735028601282bf005e17e40264099857e0f72026c205088d00be162802480570e0c1bb8a8b14be2d944d540258092009401780ef005e00ac05082bf004a28ac06e821f0462304c06b402b804a0afc2e2802f0c3612ec01282bf0b8a00bc30d804d00560c1415c830109020344125857911ea18040b1803702690136012802f009a0bbc648404d805e00942bd802f004a155415f804d03c61a4a026c54d0b72093a017cb15005b0f843b5402b857e0a441824025804a00ac017802d02660afc11883cb009a0a44129802900ea088404c848101a2054c0da843d13121cd2017c02b005200bc01282bf0b8a07643ac802501860d0c2af83c7098d030e01780250056037415f82310142023c09b848101a217140618593169d04de0ce89730d29023e0aa88fb181100be0158029004a00ac050848101a20afc06e8231011e04dc09e81a7060206d401780250056028424080d1057e0374118808f026e1d641bd80c30afa23d20d3c02b0142009415f80d6827b00ac01282bf178616e412940d781a212043ac85c50b2a039406b80c386f60f941b681a703cd030616f876a81430a44060408f982625cc180402f827a262412981e1087a1cd2015c0c3005e06dc0508b7b01a2171415f80250056023c125816303cf1b741f2836d13620de2047c037011e07662ae8b4e805702845bd80d1004a0afc2e281d90aba157c2c98597049e0d0c16885bb0b6a08b43508759034e00aa0ecc02f057e17145a741b7805e009415f85c50ac22d3a0a2c149028900be012802f057e0c0420583f9127500be01782ef17d20092017c025057e260c18282ff15e6093c60c81f903c216d42f9848101a210f43a7874b0e761cd416f802e82c70dec3ac4135878e01ca06bc3c70685023604680d7160a289206bc25f04b628a2046c6511585012e0468217187a00ea012c02500960f12060cac904a1028658a848081371e943df87b916361e72047c4e10691012e305884e804b009401682350bd2034424082bf0186012c02680290462003403b80750132)))) (q (q (ReplayFast.packedGroup 6 0x25ac02980718bd2015e030805680a725ac04a8053017a02cc2ee80c30192170c0388043002205ac30588150fb220a441e805101be288c4b740c9802205ac305882f102a032441440c5914a11b445040b3817a025405980c3817a03062f48061072102f64bb80530182030c04a875102d60ff405e80b51091030e1138229100d03062f480610ea502f664880ef05de2a9a029c0950bd2018416e8053001a039c1c880b38c161ff4406884b02d60aa204ac027012a02fa006c2b705ba02b409780b905f603d4009800d002a2b7c572409592d625dc2f480270166014c04a87f91022209c42187d50452069405e841d10660a740148836817b1f54416827504fe20ca04ac5e9004e02cc029806110ae21dc3f0880310d621bc0d2822b012a107443f829d0052220a04ac0270bd202cc029806110de21ac1158803110e13141bf887b00fa09d443f407d88da103c309405380c20adc16e896b0172025403e829300a502e60308293019902ce01380bf0af615541a780b3017202f408f82bb05d62fa205ec027017a1f54419827f105902f63f6889f114611b405540b98bd2009c030880081670b74648402d894a30ac01640298942107c1c98029042501362e1804c81630cbc3ac405385fe050c10d403d8172081a013c96b00b6009c0298090804f009c0298086804f00f40598026807b009c25285c11302182c013803d072e17342f6872300a6016c2f48805109e051c161869b094a043406d87fd053e294c40a403d8aae00f40134083810602c201ec2c3007902ce2348a428163038c10740638c1621e2029c361004d00f62e082d8804f026c031875d00a611b4238803d004e101413a888a815702e4058405380a600f40138af7072e02ac1918af08163167453885ec815702ac39185ed0b3e17241b287e881571b3c08987ce80a700f4013805b00a611c4202886280a7016c01e88651456200c01387df072e016c57b886d0b9217b439186ff098a15742e0805310aa0b040aa82d5034614f44344053872e016c57b886d0b9217b439186cf0d9602ac431840915e2014c19181fe81570cb45bb84350776219c1578868807b016c01e8752814b0fe4019403d8b9a009c0318397007a17b4391868918521cca01ec4050bd209d406840278c161e04031860b105e016c30588051456182c3e480631456182c3ec83970b9a30a434787290bda02e434686d50c521a1c36d803d071a009c41a403d88e211a4454803d022a22cc5758411167e037c44e40918c160242050c0b9087230a2034c82f18521f62031c4a100c60b04034406380c6026e02d827281232a3440240638122018c305876900b615742e084a1072e17a414981a915e20f544d0409180b60e5c2f482930136243c048409b89420f841d788d68133050c0a2409193422a9c57681c10ea1023e1f386088107051c1c68407080a0fd4019893b000a18242c3822280f70b842c54071883e06240fe406f871a000a032c60b105d01863b5805b800610141f0405985c603ca02ac0f3002a292a025c07b00fa0b8c145402f80061284017848680931d1c3de814f0f5900a60148c4b016501161b9837d11d1010e07b81310c0d010618b862c807b0cf42368471116100c645b88c7007222f2017c47b0321008e13183cd004631fa016cbb1010100ae2058c7680530ec41d28a4c8013138c3278333116d000e02482bf000600ac182802900120524029402b8052002411080528053000c00484770059009623a81728023182c3fe40038022009400140118022000c15f85c5062600a454d81d301c500a625280e480230044001828d00120afc2e28147094a0014189810d059208f42ab83350052094c2da80ed0ccd00460018009005e00ac008402f800600bc0048005094a051c15f85c5054200f402080430ad22a6c02c805b03ae0f0c018807104a616e41f28320808731cc252814700120afc2ad833505122f4c08640418006051c0d5403d84ea0022017c00900061294504402b88ea0d0a001c00305de02ec00440198f02182c3c1401783d6012a001c00305220afc2e280890059000e001802f0011000e00180170b8a0024125817f02f200ac00c8275004f0d3c1f38336803310742658557062a2a5a00bc291057e0c0400c8017000605d4020802c802f00640018009057e0c040b382910b8a02441698aaf16de00f400b85690541005e15085f908d20c0420e8a4b0b26005c08487591506011416f802707060d0c428804307ae040c4fa40458686026c05881c6807b0afc180800301222abc00c828d00121074125829101e200f45b882db018900f61a1875915060fa438f88e907020e1407f40198006002414682bf0602092c2e2803d02ea05ec2ad82a1003201145cc80d9002a038422f8a96808b2d542308b0f01c100662688018807b1d6400182d30b8a0024125828d057e0c045c9829101222abc5cc803d008a015407084b9083a0d0c57582591506003c62440558bc6134422b8514808b02ac0ae836908c100f601e85550b3215e43708460808702c43ea87d10fae0ee43e9404188160fe40ef81dd14fd00ae2648018804f23a43ed400f86e623a41bb81030002003c08089c08033264c1598018801f27341bb89ce8007003c124800f0522002415f85c514561074129802900de08c42da85b90082243c0da87510006) (q (ReplayFast.packedGroup 6 0x13c012818f1201013e2ae83ff009a2b6400b8061080a013c0c780d10125013e015855d07fe013456c8083010e244c02e840b002e10142e084a115420b9c36e805f127223bc0288375009e24ca028c7f1115601441af885c81271204501408380ba15741ff804d15b2005c03f840512ee020c3ca838306fa2c1c0ca8b0881071014041405d880a0174041c96b003901762ae83ff009a2b6400b807f1616009e1eb87ca802f005c03080870112260a00bc3f9010e00ac1ff80270b821574026839706262abc205896b12ee059c030807f080a163c49d86070c1202ec2d885c711ea13a419180330b2a17f425f8469090217b439186890d96017453980170f221e345a5878680bb0ffc01385c10aba01341cb8313155e25ac4bb8083010e0fe4205893b15a618242d889d109d2024c04c8995131e25b402e89a48133013c44d8370812727540278000802f005c39b8ab70e71024652c84ea805710140158b8915e102264b58292810f021c17c8088810f021c17b80898b820762043c0990aba170416884bb05d901361ff8405010e132c2ae8a2b09d201345d7811f0392052a043c57b08e5020e0ac8a5c805300a43b1407f80fe0a145c1876a80ff25ac04d402d8b6600b2004c96b001101f626484e90532049a01bc92f12ea049c01b8b8480a704ec0294079814e114c34b89c480e3188c32f892080d71ec43d54069820a2eac4fb4067802a312c10983aa80cb0a0c3c4400b92d6002a031c4c90bae2b045c8807f04160d9c536405b8bca1324153831916020cfc560819703e5015e05389b880a72c5c248401d80060a4a00bc0450e5a23a40f7801d002d0136648855d063e0eb41f586088097082c0b081b304d207ea01ec73f0f321e5c0bb8774807330fc1b5831b091d00c63ad83330eb900a6014875080470cc41ab85cf16ea1b4c36c80230c0500a60b58752804715ac08c400b8bd20184139800a802316cc615400b80160024006c00d09560b0c58985a904f100360a382c3080209f4035400b8012135c00580530bd2051c25282c3052604440e6823a8017060c029400980b609cc004800b0a4e0fec3ac400b8bd2018400480230b86002c2b3835e8017008c0088533001217a4006860b0022002400583ff00620ff43fe400b8046004429980090bd2002c006cad10019002e0048011004610741fd860b0ffe0ac426183b507fe2164440887510e626b40f681a504561c8c0b681690e2e1bfc20b8419082a14ec005830e8047008c004806300460024014803d0012008c056805700530adc03380888047002401480110946008c01c804b07fe243403282270b9a130c055807d08d2182c23187b2809700241ff8086807300241ff8c448053002401180290079008e00484a30022130c2998029009a26b401c87230dfe100413e804b02ca0e741d385391276236a008c0090022159c01185c3094e2d7a011c01100460024031c0930639008e008802300c60024251860b07fe22fc3fb88a704fe02ac46484691411018e1608071001201e4031860b021e00c40418309135a02ac391888f0d1201a2041c7f30fde1fd4236807d03aa26b2038c2dd0165018e1328324802300a4004806300e2004420e83fb0eb2020c30588608107032c3058723119211bc4d640118012129c2e1855912f600440b5860b00620914345824d0d66020a038c0290721019e2d4831c80c700a40048023007b00f4026860b10be02ac3ee403d8012128c0658723021e00f42f6402380520024401802300af00e4026c4a3007b11a450483088073182c4d6887d110a1c8c20886cf037610da014c3ff0013135c02d839700720024014803d009a019c0b383df044e182c47288b8807b09340148039001200f4026c28707bd00f6033816707be089c05a860b116d00e600480630053019c2f48057030500261cb800900ce17a40c180570121002601c80a500ce059c30585e90012170c2508183009a02fc5af81cf017200a401880b511ca233405e85dd15c100c611483888013019c0b3860b030601c4087803d00121e041138ab711ca1a2c34786b30e52138c2f68333117e160c12e8030801322f444c83bd001100f630580b50c9e089c37a86f7111e1b5434783330079029603381830c1617a402b880480730e5c3e680b10f9a00e403381670e72029411388e50e9500e601c80b1850e1ce201cc06702ce00e455b860b0d161acc2718333016210143f940398fca0ccc06384e30fc61bd457586d500721f9a05fc5c309420c1c0c140a580ce01340c140958b86107c0c481da81071f1407d877080cf25ac04d805392d60e5c029808300ce025417788e31536074c1894095872e014c2f48061041d019e1cb80530bd2018403340838bd20e5c02980950586018404140a19552180a04ac96b072e014c0a384a5058617a40308095017e182405082e3016e029205fc57d014102961498a788143051c161840b0149025613d861a80a725ac04a8053004e02fc06080c30c16203440a87d910520284026841d0052213c41a883d0986105406f83a1055502863ec882f00d20ccc34580a10d66168426e40c381820b0416e8aeb015a02cc304856b0c1620f44068829106a213c2618700817b1fdc4538c01119500c6026834f0c120b2c0628229180e02d4343868d0d321b545b18193006102ce0d68a48812b) (ReplayFast.packedGroup 6 0x662009cb610005004603182a7171615945508036801f175c19384ec800f018c4ba4005802200140a38499015a050c0b2857f0c12052404085870c0e16cc6188c23002a0eb42d4858100da23844b5800700a612f449883fb0782268c068808d003100160088021015a12640e18005001e2ad41a78603014218242d982e31276123c0798401080e004c00b8653183e019c240400f800a00440568499004e01d4200800f049a005c140400f8932009c2038005015a05c42008025038625ac0078481012a180400e8302801f12640138407000a02b4007807502ca01dc008840b0b1a14fc20081890c561742007c005093202b4013807502ca101c0b880390802062404b809d0656070c234896b0eb20b3c12c801b068616fc2de848d0092003c3a1874100461d22013c01112762384030802501120c0a012c0210b2a08041794005804a001430386090402028c016402580220b84161834a804302b424c8021004a009c24783e3093202b40108025004e123c01982c100562e7c2d4860301a6151c10e80970e49009601080eb004a0b84160814100231264008838a806712640af890c805712640568021004e123c16083ad002a03cc611807504fa00ca013c5b3085a01643034021858212646188493014216b42158b4307d600841d64025800a023c10c402185822e7a00fc0b70baa11fc2598b830d2216fc2648ab5003e016c0108af9064e2dcc134804080430b345c5842f06ce012c560401f8baa11fc5c186910aca24bc0678326803717542ef8480802f01540834001880a005c000849907fe157400d848e802f157418f80168037107c18a401787fe01345254001880a021c2ae8017004e0004048801f0652157400b8001004e10141ff8ae7033600d42e0804d0762024401d802100360c8c348802b007a009401f837d103d00fe481845311e500961ab8024807b206c1be890111f213ec02b403587fe101400b80270aba00040488ae7003e066c2028017004e1574000809100561a441ff804d076200d400f80210036206c1be806b0f5e13ec48f4035803600f41ab8405002e009c2ae80010122007c1ff8ae71786000c01a80ae807b101400b80270aba000404883ff15ce2f0c0018065006b12940908180804b01443c7878d0f121e443c384c509ea0a6c29c844d0a0d008600d834d0aba000404883ff009a009c1d88323002e1a4403f8405010e170400f820d0042009401d8035007e014401e8b2e807f0d5c3e187b70f36011c1cf803d88a628da01ac035103500ee5b9869101aa19142ed82e4806b01ac3d78b2f151e28dc1aa811b00f100965b983b1140a27b42f78073004a09ac06a4021804e0ffc20280170aba0004048801f041a2dcc00d834d009a0ec43488087097e17c425280030bb603540108a05004b0ab4035402180ca02bc1ab8776803f1a441ff855d0b82007a00dc55d0002024400b83ff004e1a4420285c10036007e46f86330bae11f41938315006e2dcc13483be8037005c371855d0b820a8400085c107fe10142ae80170d2223d410683150036009c5b9801f0bde16f4010826711c100862ae800101220ffc2e08405002e1a4447a820d0036009c5b9801f0bde000c1a282b7047d007e015855d000202441ff80170d2201fc04385c116a2191453b892d01aa007c51082a10e2601a44ce401b8056005c348855d080a23d40008bc302ce02441ff804d004e0ec403f80870b8208344fd88ff13fe27a418a8b7315ce0d14001801b01aa26dc035844f13fa17bc15085bd047e1c4c11282bd05460dcc1c3803c8037021c4e7808b0aba17042ed819b0b7a27741358267136e145c4f7400187fe009c00b84050b622de42f98b73007e0094013801716f20ffc2e085b9080a16c403980350be22dcc2648691013e139426785e90056021c026855d009e006c00080210076240c479845300ae13ec0224057918a23041cf88b4808b066c47c403b89ae163c5374021800223fc4ff89cf136e275c1ec811b00a203a401080fd008a03e407a8131054227bc15281f113c1006e2ae804d010e0ffc01580170d22133c264802709ca101404f85b116f217042dc8073003600d4012804f0bd2135c03580510076015c1ab87c30f6e0e7c3cd405791da24444838917020a045c31781b9037e2974491403b8b1e017401d837d00be015a034c10505e9017e08b80710361015e4b4810503622fdc518865d027101463c68791073e1e1a01dc05d00a2015c01d8a6f1419015e5378a8880770f64229812514ce2e5401d81e50c3a18945e2867500ae14ac12b818d034229aa028c98500a225fa02ec1af011602144c2805188a6259a027c06b02460ab40278a95136a28ec0288ab2809f06f4027845313562a2c5588051820a0082027c96d1426285c082835a804b005c34884050b6217cc001802716f20ffc2e085b900e600d400d8b730992027c02683b10bd200ac04384d703a200fc0128a05165e2a3c59389af146e06f4027403f97322382012c1d10b1e014401f80fd004a0df454389fb020a26a201fc05d06fa00fc313853080bb2a1c17a8a2e80a30744489893f120224e447789090236013e2298068804f005c2ae85c109d216c42f885f309720ba4470402580ca00043588900802f0d8400b8025009a0ffc01340258aba0ffc0268ad9002e018401580870106))) (q (ReplayFast.packedGroup 3 0x234c3ab85e10ea900360008763041a002c3b54009801209dc3b5400980021d8c0068008800f01bc0308765148a1d64017875d00021d8c2ea86910ebe11ac01140038a4a11fc3ac400180021da40078a4500061d94003875b00021da4008875f0baa1d641ab851f033e12cc3ae40038022000a003c0050022158c1fd80150eca004c00f82a7000d00562b18243000a00441fd87590ac6128c27988f5002a1d7c1ab85c1168217543b082c312f61ccc62687570086037c4e1401588fa0b5a008c0010ed21a44007c60b0ed5000e26480010ed2182c3b585d516c201ec05b828f00061b8c259801100fa13b4007856315ce) (q (ReplayFast.packedGroup 2 0x1d8c002875f13a61d9c106875d189a2a7c13886d30ec21acc24f8a1d024200a2002c6910015000e3b4800b001a00242ea875b00021d8c001820d000a1d842ea800700021d8c3ae8c4d04da2c6c2528767015200a2005c76b0002002c3b1400d80fe00240008763001a00c43ae843b0dae1a3c00387531816) (ReplayFast.packedGroup 0 0x162aec001800b001a00243ad80070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21138 : (runProg 6 (evenMask 217) (s21138,get4 s21138 0) p21138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h84 h96 h104 h111 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21138 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5082 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1165 71),(R (R Z7156 u74 74) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u112 (R u104 Z2071 104) 112),(R u127 Z3255 127)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5387,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1389,Z7462,Z1389,Z1389⟩,(R Z2292 u76 76),Z3546⟩,⟨⟨Z654,(R Z6742 u74 74),Z654,Z654⟩,⟨(R (R u96 Z1656 96) u128 128),Z7734,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2651,Z3805⟩,⟨⟨(R Z911 u84 84),Z6940,(R Z911 u84 84),(R Z911 u84 84)⟩,Z1833,(R u127 Z2860 127),(R (R Z4810 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5135 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1228 96),Z7250,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u121 Z2117 121),Z3353⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5548,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1475,Z7518,Z1475,Z1475⟩,(R u126 (R u112 Z2386 112) 126),Z3596⟩,⟨⟨(R u7 Z720 7),(R Z6816 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z7813 u116 116),Z1706,Z1706⟩,Z2674,Z3858⟩,⟨⟨(R Z969 u67 67),(R Z6999 u116 116),(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z1893 u5 5),(R u57 Z2945 57),(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5178 u20 20) u84 84),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1288,Z7300,Z1288,Z1288⟩,Z2183,Z3413⟩,⟨⟨Z493,Z5791,Z493,Z493⟩,⟨(R u126 (R u96 Z1541 96) 126),Z7599,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u57 Z2509 57),Z3653⟩,⟨⟨(R u112 Z788 112),Z6873,(R u112 Z788 112),(R u112 Z788 112)⟩,Z1758,Z2749,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z1088,(R Z7060 u74 74),Z1088,Z1088⟩,(R u104 Z1953 104),(R u126 (R u121 Z2996 121) 126),(R (R Z4892 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5307,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1350,(R Z7385 u111 111),Z1350,Z1350⟩,(R Z2237 u111 111),Z3473⟩,⟨⟨Z611,Z6546,Z611,Z611⟩,⟨(R u127 (R u96 Z1588 96) 127),Z7674,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,(R (R Z2585 u54 54) u58 58),Z3738⟩,⟨⟨(R u65 Z853 65),(R (R Z6898 u74 74) u111 111),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1789 u3 3),(R u126 Z2813 126),(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1127,(R Z7111 u74 74),Z1127,Z1127⟩,(R u7 Z1997 7),(R u127 (R u121 Z3057 121) 127),Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5090 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z7170 u74 74) u111 111) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u104 Z2075 104),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z337 7),Z5428,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z7471 u111 111),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,(R (R Z2320 u46 46) u61 61),Z3564⟩,⟨⟨Z693,Z6758,Z693,Z693⟩,⟨(R u1 Z1663 1),Z7748,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2657,Z3821⟩,⟨⟨(R Z916 u84 84),Z6955,(R Z916 u84 84),(R Z916 u84 84)⟩,(R u104 Z1845 104),(R u127 Z2868 127),(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5145 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1242 57),Z7261,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2125 121),Z3372⟩,⟨⟨(R u1 Z392 1),Z5660,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,Z7533,Z1485,Z1485⟩,(R u126 Z2393 126),Z3610⟩,⟨⟨(R u71 Z733 71),Z6833,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1717,(R Z7828 u116 116),Z1717,Z1717⟩,Z2683,Z3864⟩,⟨⟨(R Z1047 u5 5),Z7016,(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z1905,(R u121 Z2949 121),(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5183 u20 20) u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7314,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2188 u74 74),Z3427⟩,⟨⟨(R Z519 u3 3),Z5811,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u126 Z1546 126),(R Z7620 u111 111),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2535 121),Z3670⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z6885 u74 74),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,Z1762,Z2764,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z1107,(R (R Z7066 u74 74) u116 116),Z1107,Z1107⟩,(R u104 Z1962 104),(R u57 Z3020 57),(R (R Z4898 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5319,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1369,Z7405,Z1369,Z1369⟩,Z2242,Z3500⟩,⟨⟨(R Z625 u5 5),Z6715,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u96 Z1633 96),(R Z7683 u116 116),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R Z2607 u116 116),Z3756⟩,⟨⟨Z871,Z6910,Z871,Z871⟩,(R Z1814 u67 67),Z2821,(R (R (R (R Z4765 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z7130 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u71 Z2016 71),Z3071,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5109 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z7199 u111 111),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u57 Z2089 57),Z3319⟩,⟨⟨(R u71 Z361 71),Z5476,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1433 96),Z7478,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R (R Z2344 u111 111) u125 125),Z3574⟩,⟨⟨(R Z704 u74 74),Z6786,(R Z704 u74 74),(R Z704 u74 74)⟩,⟨(R u65 Z1689 65),(R Z7774 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2661 u116 116),Z3825⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6976,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u104 Z1851 104),Z2885,(R (R Z4845 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5155 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1270 121),(R Z7275 u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2136,Z3378⟩,⟨⟨(R u65 Z428 65),Z5677,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1497 u125 125),(R Z7550 u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2424 u48 48) u63 63),Z3627⟩,⟨⟨(R u71 Z745 71),Z6850,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1726,(R Z2692 u20 20),Z3881⟩,⟨⟨(R Z1072 u69 69),Z7026,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R Z1922 u69 69),(R u121 Z2955 121),(R (R Z4872 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z5188 u20 20) u84 84),Z267,Z267⟩,⟨(R Z1338 u74 74),(R Z7351 u116 116),(R Z1338 u74 74),(R Z1338 u74 74)⟩,Z2198,Z3443⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z6030 u74 74),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1577 u32 32) u63 63),Z7637,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R u121 Z2544 121),Z3710⟩,⟨⟨(R u1 Z823 1),(R Z6889 u74 74),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1768,(R Z2770 u125 125),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1116,(R Z7076 u74 74),Z1116,Z1116⟩,Z1968,(R u57 Z3033 57),(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5336,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1375,Z7428,Z1375,Z1375⟩,Z2256,Z3506⟩,⟨⟨Z644,(R Z6729 u116 116),Z644,Z644⟩,⟨(R u96 Z1638 96),Z7706,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R Z2612 u116 116),Z3778⟩,⟨⟨(R Z887 u20 20),Z6923,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1818,(R Z2847 u63 63),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R u7 Z1143 7),(R Z7139 u74 74),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u112 (R u104 Z2058 104) 112),(R (R Z3118 u116 116) u128 128),Z5000⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5128 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u96 Z1210 96),Z7221,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u57 Z2099 57),Z3326⟩,⟨⟨(R u71 Z365 71),Z5500,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1464,Z7506,Z1464,Z1464⟩,(R u126 (R u112 Z2377 112) 126),Z3589⟩,⟨⟨(R u7 Z713 7),Z6800,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z7786,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2667,Z3837⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6988,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z1859,(R (R Z2926 u116 116) u128 128),(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5167 u20 20) u84 84),Z141,Z141⟩,⟨(R u121 Z1277 121),(R Z7288 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2161 u46 46) u58 58),Z3386⟩,⟨⟨Z459,Z5747,Z459,Z459⟩,⟨(R u126 Z1533 126),Z7590,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u112 (R u104 Z2491 104) 112),Z3645⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z6863,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,Z1744,(R (R Z2740 u54 54) u61 61),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z1076,(R Z7047 u74 74),Z1076,Z1076⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),(R u121 Z2962 121),(R (R Z4879 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z5205,Z287,Z287⟩,⟨Z1343,Z7373,Z1343,Z1343⟩,Z2224,Z3469⟩,⟨⟨(R Z545 u67 67),Z6378,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u96 Z1581 96),Z7654,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2570,Z3729⟩,⟨⟨(R u65 Z843 65),(R Z6893 u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1776,(R u126 Z2806 126),(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1123,(R Z7089 u74 74),Z1123,Z1123⟩,(R u7 Z1992 7),(R u121 Z3047 121),(R (R Z4918 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5370,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,Z7447,Z1384,Z1384⟩,Z2276,Z3522⟩,⟨⟨(R Z650 u69 69),(R Z6735 u74 74),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u96 Z1646 96),Z7719,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2622,Z3789⟩,⟨⟨Z899,Z6928,Z899,Z899⟩,Z1826,Z2852,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u7 Z1149 7),(R (R Z7150 u74 74) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u112 (R u104 Z2064 104) 112),(R u126 Z3207 126),(R (R Z5067 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5084 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1167 71),(R Z7159 u74 74),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u104 Z2072 104),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z334,Z5391,Z334,Z334⟩,⟨Z1392,Z7464,Z1392,Z1392⟩,Z2295,Z3547⟩,⟨⟨Z657,(R (R Z6745 u74 74) u111 111),Z657,Z657⟩,⟨(R (R u96 Z1657 96) u128 128),Z7735,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2652,Z3806⟩,⟨⟨(R Z912 u84 84),Z6942,(R Z912 u84 84),(R Z912 u84 84)⟩,Z1834,(R u127 Z2862 127),(R (R Z4811 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5136 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1231 u84 84),Z7251,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u121 Z2119 121),Z3355⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5553,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1479,(R Z7520 u116 116),Z1479,Z1479⟩,(R u126 (R u112 Z2388 112) 126),Z3606⟩,⟨⟨(R u7 Z722 7),Z6822,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z7815 u111 111) u116 116),Z1712,Z1712⟩,Z2677,Z3859⟩,⟨⟨Z1023,Z7003,Z1023,Z1023⟩,(R Z1895 u5 5),(R u57 Z2946 57),(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z5179 u20 20) u84 84),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨Z1302,Z7301,Z1302,Z1302⟩,(R Z2185 u74 74),Z3415⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5793,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z7601,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R u57 Z2512 57),Z3656⟩,⟨⟨(R u112 (R u96 Z794 96) 112),(R Z6879 u116 116),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,Z1759,Z2757,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z7061 u74 74),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u104 Z1954 104),(R u126 (R u121 Z2997 121) 126),(R (R Z4894 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5315,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1358,(R Z7386 u116 116),Z1358,Z1358⟩,(R Z2238 u111 111),Z3489⟩,⟨⟨Z615,(R Z6562 u116 116),Z615,Z615⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z7675 u111 111),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,(R (R Z2586 u54 54) u58 58),Z3739⟩,⟨⟨(R u65 Z854 65),(R (R Z6899 u74 74) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1790 u3 3),(R u126 Z2815 126),(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1128,(R Z7112 u74 74),Z1128,Z1128⟩,(R u104 (R u71 Z2007 71) 104),(R u121 Z3058 121),Z4952⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5093 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1174 71),Z7182,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u112 (R u104 Z2076 104) 112),(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z339 7),Z5445,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),(R Z7472 u116 116),(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,Z2330,Z3568⟩,⟨⟨(R Z699 u74 74),(R Z6762 u116 116),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨(R u1 Z1666 1),(R Z7757 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2658,Z3822⟩,⟨⟨Z928,(R Z6957 u116 116),Z928,Z928⟩,Z1846,(R u127 Z2869 127),(R (R Z4840 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5146 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1248 57),Z7266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2126 121),Z3373⟩,⟨⟨(R u1 Z398 1),Z5661,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z7540,Z1487,Z1487⟩,(R u126 Z2394 126),Z3611⟩,⟨⟨(R u71 Z736 71),(R Z6837 u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,(R (R Z7830 u111 111) u116 116),Z1720,Z1720⟩,(R Z2688 u20 20),Z3866⟩,⟨⟨(R Z1049 u5 5),(R Z7020 u116 116),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R Z1919 u69 69),(R u121 Z2951 121),(R (R Z4868 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5184 u20 20) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1316,Z7326,Z1316,Z1316⟩,Z2189,Z3428⟩,⟨⟨Z531,Z5832,Z531,Z531⟩,⟨Z1553,(R Z7621 u116 116),Z1553,Z1553⟩,(R u121 Z2538 121),Z3672⟩,⟨⟨Z811,(R Z6886 u74 74),Z811,Z811⟩,Z1764,(R Z2766 u125 125),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z1109,(R Z7073 u74 74),Z1109,Z1109⟩,(R u104 Z1963 104),(R u57 Z3021 57),(R (R Z4899 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5321,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1370,Z7416,Z1370,Z1370⟩,Z2244,Z3501⟩,⟨⟨Z629,Z6716,Z629,Z629⟩,⟨(R u96 Z1634 96),Z7691,(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R Z2608 u116 116),Z3757⟩,⟨⟨Z882,Z6911,Z882,Z882⟩,(R Z1815 u67 67),Z2825,(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z7131 u74 74),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u71 Z2019 71),Z3091,Z4963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5111 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1205 u20 20),(R Z7200 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u57 Z2091 57),Z3321⟩,⟨⟨(R u71 Z362 71),Z5478,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z7484 u116 116),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R (R Z2345 u111 111) u125 125),Z3575⟩,⟨⟨Z705,Z6787,Z705,Z705⟩,⟨(R u65 Z1692 65),Z7776,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2662 u116 116),Z3830⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6978,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z1853,(R u104 Z2907 104),(R (R Z4846 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5159 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1271 121),(R Z7276 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2151,Z3382⟩,⟨⟨(R u65 Z430 65),Z5684,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1498 u125 125),(R (R Z7564 u111 111) u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2425 u48 48) u63 63),Z3633⟩,⟨⟨(R u71 Z748 71),Z6857,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1729,Z2719,(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1073 u69 69),(R Z7032 u116 116),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R Z1923 u69 69),(R u121 Z2956 121),(R (R Z4873 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5190 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1339 u74 74),Z7356,(R Z1339 u74 74),(R Z1339 u74 74)⟩,Z2207,Z3445⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z6146 u74 74),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1578 u32 32) u63 63),Z7639,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,(R u121 Z2547 121),Z3712⟩,⟨⟨(R u1 Z825 1),(R Z6890 u74 74),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1770,(R Z2771 u125 125),(R (R (R (R Z4752 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1118,(R Z7078 u74 74),Z1118,Z1118⟩,Z1969,(R u57 Z3034 57),(R (R Z4913 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5337,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1376,Z7438,Z1376,Z1376⟩,(R (R Z2267 u12 12) u48 48),Z3517⟩,⟨⟨(R Z646 u69 69),(R Z6731 u74 74),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u96 Z1640 96),Z7708,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2613,Z3780⟩,⟨⟨(R Z888 u20 20),Z6924,(R Z888 u20 20),(R Z888 u20 20)⟩,Z1820,Z2848,(R (R Z4787 u12 12) u76 76)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7143 u74 74) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u104 Z2059 104),(R (R Z3119 u116 116) u128 128),Z5018⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5129 u20 20) u84 84),Z35,Z35⟩,⟨(R u96 Z1217 96),Z7223,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u57 Z2100 57),Z3339⟩,⟨⟨(R u71 Z366 71),Z5503,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7508,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 Z2380 126),Z3591⟩,⟨⟨(R u7 Z714 7),Z6810,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z7799,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2668,Z3839⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6990 u116 116),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u104 Z1862 104),(R u57 Z2939 57),(R (R Z4854 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5168 u20 20) u84 84),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u121 Z1279 121),(R (R Z7290 u111 111) u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2162 u46 46) u58 58),Z3388⟩,⟨⟨(R Z461 u12 12),Z5758,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1535 126),Z7591,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u112 (R u104 Z2495 104) 112),Z3647⟩,⟨⟨(R (R (R Z781 u12 12) u32 32) u48 48),Z6865,(R (R (R Z781 u12 12) u32 32) u48 48),(R (R (R Z781 u12 12) u32 32) u48 48)⟩,Z1746,(R (R Z2741 u54 54) u61 61),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z1077,(R (R Z7050 u74 74) u111 111),Z1077,Z1077⟩,(R (R Z1949 u46 46) u54 54),(R u121 Z2963 121),(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z5219,Z290,Z290⟩,⟨Z1346,(R Z7375 u116 116),Z1346,Z1346⟩,Z2230,Z3470⟩,⟨⟨Z599,Z6426,Z599,Z599⟩,⟨(R u96 Z1582 96),Z7661,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2576,Z3733⟩,⟨⟨(R u65 Z847 65),(R Z6894 u74 74),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1777,(R u126 Z2807 126),(R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1124,(R Z7095 u74 74),Z1124,Z1124⟩,(R u7 Z1993 7),(R u121 Z3048 121),(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5376,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1385,(R Z7451 u116 116),Z1385,Z1385⟩,(R u112 Z2279 112),Z3524⟩,⟨⟨(R Z651 u69 69),(R Z6737 u74 74),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1649 96),(R Z7720 u111 111),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2623,Z3799⟩,⟨⟨Z907,Z6937,Z907,Z907⟩,Z1827,(R u127 Z2853 127),(R (R Z4796 u12 12) u76 76)⟩,⟨⟨(R u71 Z1158 71),(R Z7152 u74 74),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u112 (R u104 Z2067 104) 112),(R u126 Z3208 126),(R (R Z5068 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5085 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1169 71),(R (R Z7161 u74 74) u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u112 (R u104 Z2073 104) 112),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z335 7),Z5394,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1394,(R Z7466 u116 116),Z1394,Z1394⟩,Z2310,Z3550⟩,⟨⟨Z663,(R (R Z6746 u74 74) u116 116),Z663,Z663⟩,⟨(R (R u96 Z1658 96) u128 128),Z7737,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2655,Z3809⟩,⟨⟨(R Z913 u84 84),(R Z6943 u111 111),(R Z913 u84 84),(R Z913 u84 84)⟩,Z1838,(R u127 Z2865 127),(R (R Z4822 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5138 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,Z7253,Z1235,Z1235⟩,(R u121 Z2121 121),Z3357⟩,⟨⟨Z387,Z5556,Z387,Z387⟩,⟨Z1481,Z7525,Z1481,Z1481⟩,(R u126 (R u112 Z2390 112) 126),Z3608⟩,⟨⟨(R u7 Z723 7),Z6823,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,(R Z7817 u116 116),Z1713,Z1713⟩,Z2678,Z3861⟩,⟨⟨Z1032,(R Z7007 u116 116),Z1032,Z1032⟩,(R Z1897 u5 5),(R u57 Z2947 57),(R (R Z4864 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5180 u20 20) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7303,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R Z2186 u74 74),Z3422⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5807,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u126 Z1544 126),Z7606,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z2518 57),Z3665⟩,⟨⟨(R u112 Z799 112),(R (R Z6881 u111 111) u116 116),(R u112 Z799 112),(R u112 Z799 112)⟩,Z1760,Z2758,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z7062 u74 74),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z1957,(R u126 (R u121 Z2998 121) 126),(R (R Z4895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5316,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1364,Z7387,Z1364,Z1364⟩,(R Z2240 u111 111),Z3491⟩,⟨⟨(R Z620 u5 5),Z6578,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1591,(R Z7676 u116 116),Z1591,Z1591⟩,Z2596,Z3750⟩,⟨⟨(R u65 Z856 65),(R Z6900 u74 74),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1791 u3 3),(R u126 Z2816 126),(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1129,(R Z7122 u74 74),Z1129,Z1129⟩,(R u104 (R u71 Z2010 71) 104),(R u121 Z3059 121),Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5099 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1175 71),Z7195,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u104 Z2079 104),Z3317⟩,⟨⟨(R u7 Z340 7),Z5461,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1421 96),(R Z7476 u111 111),(R u96 Z1421 96),(R u96 Z1421 96)⟩,Z2339,Z3569⟩,⟨⟨(R Z701 u74 74),Z6764,(R Z701 u74 74),(R Z701 u74 74)⟩,⟨(R u1 Z1672 1),(R Z7764 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2659,Z3823⟩,⟨⟨Z935,Z6965,Z935,Z935⟩,Z1848,Z2874,(R (R Z4841 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5151 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1265 121),(R Z7270 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2128 121),Z3375⟩,⟨⟨(R u65 Z424 65),Z5668,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1495 u125 125),(R Z7544 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2412,Z3613⟩,⟨⟨(R u71 Z739 71),Z6841,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,(R Z7838 u116 116),Z1723,Z1723⟩,(R Z2689 u20 20),Z3868⟩,⟨⟨Z1058,Z7023,Z1058,Z1058⟩,(R Z1920 u69 69),(R u121 Z2952 121),(R (R Z4870 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z5185 u20 20) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1336,Z7337,Z1336,Z1336⟩,Z2194,Z3430⟩,⟨⟨Z535,Z5863,Z535,Z535⟩,⟨Z1565,Z7622,Z1565,Z1565⟩,(R u121 Z2541 121),Z3675⟩,⟨⟨(R u1 Z814 1),(R Z6887 u74 74),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1765,(R Z2767 u125 125),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z1114,(R Z7074 u74 74),Z1114,Z1114⟩,(R u104 Z1965 104),(R u57 Z3022 57),(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5322,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1372,Z7417,Z1372,Z1372⟩,Z2245,Z3503⟩,⟨⟨Z632,Z6724,Z632,Z632⟩,⟨(R u96 Z1635 96),(R Z7695 u116 116),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R Z2610 u116 116),Z3763⟩,⟨⟨Z883,(R Z6915 u116 116),Z883,Z883⟩,(R Z1816 u67 67),Z2826,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R u7 Z1139 7),(R (R Z7135 u74 74) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u71 Z2022 71),(R Z3095 u58 58),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5112 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1206 u32 32),Z7209,(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u57 Z2095 57),Z3322⟩,⟨⟨(R u71 Z363 71),Z5485,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R (R Z7486 u111 111) u116 116),Z1447,Z1447⟩,(R Z2346 u125 125),Z3579⟩,⟨⟨(R u7 Z707 7),(R Z6791 u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z7784 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2663 u116 116),Z3833⟩,⟨⟨(R Z943 u3 3),(R Z6980 u116 116),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u104 Z1855 104),(R u104 Z2914 104),(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5162 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1274 121),(R Z7280 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2157 u46 46) u58 58),Z3384⟩,⟨⟨(R u65 Z431 65),Z5720,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1499 u125 125),Z7572,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2426 u48 48) u63 63),Z3642⟩,⟨⟨Z758,Z6859,Z758,Z758⟩,Z1736,Z2735,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z1074 u69 69),(R (R Z7034 u111 111) u116 116),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z1924,(R u121 Z2957 121),(R (R Z4874 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5193,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1340 u74 74),Z7364,(R Z1340 u74 74),(R Z1340 u74 74)⟩,Z2217,Z3446⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z6210,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1579 u63 63),(R Z7641 u116 116),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2548 121),Z3713⟩,⟨⟨(R u1 Z827 1),(R Z6891 u74 74),(R u1 Z827 1),(R u1 Z827 1)⟩,Z1771,(R u126 Z2800 126),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1119,(R (R Z7080 u74 74) u116 116),Z1119,Z1119⟩,Z1977,(R u127 (R u121 Z3045 121) 127),(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5360,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1378,(R Z7442 u116 116),Z1378,Z1378⟩,(R u112 Z2269 112),Z3519⟩,⟨⟨(R Z647 u69 69),(R Z6732 u74 74),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u96 Z1643 96),(R Z7710 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2619,Z3782⟩,⟨⟨Z895,Z6925,Z895,Z895⟩,Z1821,(R Z2850 u63 63),(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R u7 Z1146 7),(R Z7146 u74 74),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u112 (R u104 Z2061 104) 112),(R Z3120 u128 128),Z5026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5132 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1222 96),Z7232,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u121 Z2112 121),Z3351⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5529,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7510 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 Z2382 126),Z3593⟩,⟨⟨(R u7 Z716 7),Z6811,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z7801 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2669,Z3841⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6994,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z1871,(R u57 Z2940 57),(R (R Z4855 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5169 u20 20) u84 84),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u121 Z1280 121),Z7298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2164,Z3390⟩,⟨⟨(R Z462 u12 12),Z5780,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1536 126),Z7593,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u112 (R u104 Z2498 104) 112),Z3649⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R Z6867 u116 116),(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,Z1755,(R (R Z2744 u54 54) u61 61),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z1079,(R (R Z7051 u74 74) u116 116),Z1079,Z1079⟩,(R u104 Z1951 104),(R (R u121 Z2964 121) u125 125),(R (R Z4889 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5256,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1347,Z7377,Z1347,Z1347⟩,Z2235,Z3471⟩,⟨⟨Z602,Z6470,Z602,Z602⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z7665 u116 116),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,(R (R Z2581 u54 54) u58 58),Z3735⟩,⟨⟨(R u65 Z849 65),(R Z6895 u74 74),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1787 u3 3),(R u126 Z2809 126),(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1125,(R Z7100 u74 74),Z1125,Z1125⟩,(R u7 Z1995 7),(R u127 (R u121 Z3055 121) 127),Z4934⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5379,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1387,Z7455,Z1387,Z1387⟩,(R u112 Z2280 112),Z3527⟩,⟨⟨Z652,(R Z6739 u74 74),Z652,Z652⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z7721 u116 116),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2632,Z3800⟩,⟨⟨Z908,Z6938,Z908,Z908⟩,Z1828,(R u127 Z2856 127),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R u71 Z1161 71),(R Z7154 u74 74),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u104 Z2069 104),(R u126 Z3209 126),(R (R Z5070 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5088 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),(R (R Z7168 u74 74) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u112 (R u104 Z2074 104) 112),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z336 7),Z5403,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1398,Z7468,Z1398,Z1398⟩,(R (R Z2316 u46 46) u61 61),Z3563⟩,⟨⟨Z692,Z6757,Z692,Z692⟩,⟨Z1659,Z7742,Z1659,Z1659⟩,Z2656,Z3818⟩,⟨⟨Z915,Z6953,Z915,Z915⟩,(R Z1839 u40 40),(R u127 Z2866 127),(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5142 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1239 57),Z7259,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2123 121),Z3359⟩,⟨⟨(R u1 Z389 1),Z5581,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,(R Z7529 u116 116),Z1484,Z1484⟩,(R u126 Z2391 126),Z3609⟩,⟨⟨(R u7 Z725 7),(R Z6827 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1715,(R Z7821 u116 116),Z1715,Z1715⟩,Z2680,Z3862⟩,⟨⟨(R Z1046 u5 5),Z7010,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1899,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4865 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5181 u20 20) u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z7304 u111 111),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R Z2187 u74 74),Z3425⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5808,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u126 Z1545 126),(R Z7610 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z2521 57),Z3666⟩,⟨⟨(R u112 (R u96 Z800 96) 112),(R Z6884 u74 74),(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,Z1761,Z2761,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1103,(R Z7064 u74 74),Z1103,Z1103⟩,(R u104 Z1961 104),Z3018,(R (R Z4896 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5318,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1368,Z7404,Z1368,Z1368⟩,(R Z2241 u111 111),Z3498⟩,⟨⟨(R Z621 u5 5),(R Z6713 u74 74),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u127 Z1592 127),Z7677,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2605,Z3754⟩,⟨⟨Z864,Z6902,Z864,Z864⟩,(R Z1813 u67 67),(R u126 Z2818 126),(R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7126 u74 74) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u104 (R u71 Z2013 71) 104),(R u121 Z3060 121),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5100 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,Z7196,Z1182,Z1182⟩,(R u57 Z2086 57),Z3318⟩,⟨⟨(R u7 Z342 7),Z5470,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1427 96),(R Z7477 u116 116),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R (R Z2342 u111 111) u125 125),Z3570⟩,⟨⟨Z702,Z6773,Z702,Z702⟩,⟨Z1680,Z7770,Z1680,Z1680⟩,(R Z2660 u116 116),Z3824⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z6969 u116 116),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u104 Z1849 104),Z2878,(R (R Z4844 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5154 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1268 121),Z7272,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2131,Z3376⟩,⟨⟨(R u65 Z427 65),Z5669,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1496 u125 125),Z7546,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2423 u48 48),Z3620⟩,⟨⟨(R u71 Z742 71),Z6842,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R (R Z7840 u111 111) u116 116),Z1724,Z1724⟩,(R Z2690 u20 20),Z3875⟩,⟨⟨(R Z1070 u69 69),(R Z7025 u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z1921 u69 69),(R u121 Z2953 121),(R (R Z4871 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5187 u20 20) u84 84),Z247,Z247⟩,⟨(R Z1337 u74 74),Z7347,(R Z1337 u74 74),(R Z1337 u74 74)⟩,Z2196,Z3441⟩,⟨⟨Z538,Z6006,Z538,Z538⟩,⟨(R Z1574 u32 32),(R Z7628 u116 116),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 Z2542 121),Z3708⟩,⟨⟨(R u1 Z817 1),(R Z6888 u74 74),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1766,(R Z2769 u125 125),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z1115,(R Z7075 u74 74),Z1115,Z1115⟩,(R u104 Z1966 104),(R u57 Z3032 57),(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5334,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1373,(R Z7421 u116 116),Z1373,Z1373⟩,Z2250,Z3505⟩,⟨⟨Z641,Z6725,Z641,Z641⟩,⟨(R u96 Z1637 96),Z7699,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2611,Z3776⟩,⟨⟨(R Z885 u20 20),Z6918,(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z1817 u67 67),Z2831,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u7 Z1141 7),(R Z7138 u74 74),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u104 Z2057 104),Z3107,Z4976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5127 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z7213 u116 116),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,(R u57 Z2097 57),Z3325⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5494,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1461,Z7495,Z1461,Z1461⟩,(R (R Z2347 u111 111) u125 125),Z3585⟩,⟨⟨(R u7 Z710 7),Z6799,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z7785 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2664 u116 116),Z3835⟩,⟨⟨Z958,Z6986,Z958,Z958⟩,(R u104 Z1857 104),(R u104 Z2920 104),(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5166 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1276 121),(R Z7281 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2159 u46 46) u58 58),Z3385⟩,⟨⟨(R Z436 u74 74),Z5744,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z7582,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R Z2427 u63 63),Z3644⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z6861 u116 116),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1738,Z2738,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R Z1075 u69 69),(R Z7046 u74 74),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1931,(R u121 Z2961 121),(R (R Z4878 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5202,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1341,Z7371,Z1341,Z1341⟩,Z2223,Z3447⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z6270,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u96 Z1580 96),Z7646,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2560,Z3715⟩,⟨⟨(R u65 Z840 65),(R Z6892 u74 74),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1773,(R u126 Z2803 126),(R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1121,(R Z7088 u74 74),Z1121,Z1121⟩,(R u7 Z1990 7),(R u121 Z3046 121),(R (R Z4917 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5367,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1381,Z7446,Z1381,Z1381⟩,(R u112 Z2274 112),Z3521⟩,⟨⟨(R Z649 u69 69),(R Z6733 u74 74),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u96 Z1644 96),Z7712,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2620,Z3783⟩,⟨⟨Z897,Z6926,Z897,Z897⟩,Z1822,(R Z2851 u63 63),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R u7 Z1148 7),(R Z7148 u74 74),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u104 Z2062 104),(R u126 Z3205 126),Z5051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5133 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1223 96),Z7242,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u121 Z2115 121),Z3352⟩,⟨⟨(R u71 Z368 71),Z5545,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7516,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u126 Z2384 126),Z3595⟩,⟨⟨(R u7 Z719 7),Z6812,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z7806 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2672,Z3854⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6995,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z1879,(R u57 Z2941 57),(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5170 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1282,Z7299,Z1282,Z1282⟩,Z2173,Z3412⟩,⟨⟨(R Z464 u12 12),Z5783,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z7598,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R (R u112 (R Z2503 u111 111) 112) u128 128),Z3651⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R Z6871 u111 111),(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,Z1757,Z2748,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z1082,(R Z7059 u74 74),Z1082,Z1082⟩,(R u104 Z1952 104),(R u126 (R u121 Z2992 121) 126),(R (R Z4890 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5274,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1349,(R Z7381 u116 116),Z1349,Z1349⟩,(R Z2236 u111 111),Z3472⟩,⟨⟨Z609,Z6510,Z609,Z609⟩,⟨(R u127 (R u96 Z1586 96) 127),Z7667,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,(R (R Z2582 u54 54) u58 58),Z3737⟩,⟨⟨(R u65 Z851 65),(R Z6897 u74 74),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1788 u3 3),(R u126 Z2812 126),(R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1126,(R Z7101 u74 74),Z1126,Z1126⟩,(R u7 Z1996 7),(R u127 (R u121 Z3056 121) 127),Z4937⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5384,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,(R Z7459 u116 116),Z1388,Z1388⟩,(R u112 Z2285 112),Z3545⟩,⟨⟨Z653,(R Z6741 u74 74),Z653,Z653⟩,⟨(R (R u96 Z1655 96) u128 128),Z7722,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2634,Z3803⟩,⟨⟨Z910,Z6939,Z910,Z910⟩,Z1832,(R u127 Z2859 127),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R u71 Z1163 71),(R (R Z7155 u74 74) u111 111),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u112 (R u104 Z2070 104) 112),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z5073 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21138 ok21138)
