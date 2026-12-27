import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s16703 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053941277307781172) (lf 155653) (lf 155653)) (node (lf 132503030833297) (lf 855765298430066708) (lf 132503030833297) (lf 132503030833297)) (lf 1794261) (lf 3539303)) (node (node (lf 1187975) (lf 116556688949312) (lf 1187975) (lf 1187975)) (node (lf 136901614297269) (lf 7453340390867895566392) (lf 136901614297269) (lf 136901614297269)) (lf 1108016365720846502) (lf 1008908580441292858)) (node (node (lf 48929945346069) (lf 9150666041026793046100) (lf 48929945346069) (lf 48929945346069)) (lf 7822338331541218279556) (lf 8121147479) (lf 7527082313574408159256)) (node (node (lf 15369281699) (lf 891787498916200456) (lf 15369281699) (lf 15369281699)) (lf 13893198023) (lf 3293473) (lf 954848891365916700))) (node (node (node (lf 1597587) (lf 1116992771199598646) (lf 1597587) (lf 1597587)) (node (lf 1387137825643986964) (lf 7010591492808599076886) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1576329145255452758) (lf 3424633)) (node (node (lf 10403094675) (lf 1117015860944044096) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454618) (lf 107759119564868) (lf 104466155454618) (lf 104466155454618)) (lf 1630361895557480490) (lf 9329164352)) (node (node (lf 101715094462613) (lf 1080987064327864416) (lf 101715094462613) (lf 101715094462613)) (lf 127008023044291) (lf 8121032793) (lf 981868287690801176)) (node (node (lf 12416508069) (lf 7231790286609372577804) (lf 12416508069) (lf 12416508069)) (lf 14698569923) (lf 3309881) (lf 900814488306450476))) (node (node (node (lf 11074117765) (lf 954865381221597242) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957927) (lf 8781505947684724785178) (lf 101717107957927) (lf 101717107957927)) (lf 15504023779) (lf 819740903416971292)) (node (node (lf 117110136283283) (lf 9150503904843137646664) (lf 117110136283283) (lf 117110136283283)) (lf 35738356228145) (lf 132507192090831) (lf 119856096591962)) (node (node (lf 18143888236565) (lf 7305586267904576503816) (lf 18143888236565) (lf 18143888236565)) (lf 57729259986953) (lf 991345) (lf 9150548914451132366872)) (node (node (lf 7181131819) (lf 7010591487311040937996) (lf 7181131819) (lf 7181131819)) (lf 118211661586583) (lf 3342663) (lf 7527091336166825705524))) (node (node (node (lf 10268844169) (lf 1035937872303685696) (lf 10268844169) (lf 10268844169)) (node (lf 1515577) (lf 909818391173873702) (lf 1515577) (lf 1515577)) (lf 15369781444) (lf 98965375156276)) (node (node (lf 1252047977019793426) (lf 1008918475173527628) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 15235375299) (lf 974931) (lf 131950724497520)) (node (node (lf 123705863905425) (lf 7453313342881852227592) (lf 123705863905425) (lf 123705863905425)) (lf 1663051) (lf 3162391) (lf 6863008536317934354460)) (node (node (lf 95119165653132) (lf 675621313871790100) (lf 95119165653132) (lf 95119165653132)) (lf 48934106505241) (lf 3359067) (lf 7527172400960118521908)))) (node (node (node (node (lf 548899) (lf 7822257256844736544822) (lf 548899) (lf 548899)) (node (lf 3959873587) (lf 891794097059708948) (lf 3959873587) (lf 3959873587)) (lf 1843405) (lf 3441003)) (node (node (lf 113259362467974) (lf 1035945568885194816) (lf 113259362467974) (lf 113259362467974)) (node (lf 12416622745) (lf 101162049798200) (lf 12416622745) (lf 12416622745)) (lf 62129454243941) (lf 1116994971498381370)) (node (node (lf 48929945346057) (lf 981902374967394390) (lf 48929945346057) (lf 48929945346057)) (lf 1630279) (lf 8523800631) (lf 819738699360550936)) (node (node (lf 12148056197) (lf 74772696924168) (lf 12148056197) (lf 12148056197)) (lf 16040714439) (lf 3309873) (lf 1026906485403975708))) (node (node (node (lf 872488965) (lf 9150503894947532996662) (lf 872488965) (lf 872488965)) (node (lf 101167217918100) (lf 891795196571336726) (lf 101167217918100) (lf 101167217918100)) (lf 123160269340878) (lf 3219847)) (node (node (lf 12013723795) (lf 125352782102592) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 108858631127110) (lf 1564735) (lf 1564735)) (lf 129207851638955) (lf 1035940073810214988)) (node (node (lf 828750302635278484) (lf 1117019159881777254) (lf 828750302635278484) (lf 828750302635278484)) (lf 8486466157489772093574) (lf 13872496543862660726840) (lf 1080947480969347096)) (node (node (lf 12416508041) (lf 666609716570521612) (lf 12416508041) (lf 12416508041)) (lf 48933972254741) (lf 3506491) (lf 1008900880973955116))) (node (node (node (lf 13221798021) (lf 1116994970222854202) (lf 13221798021) (lf 13221798021)) (node (lf 101717107859607) (lf 828752498369429540) (lf 101717107859607) (lf 101717107859607)) (lf 15772475619) (lf 1026906486276390940)) (node (node (lf 99516339626117) (lf 963880279876485192) (lf 99516339626117) (lf 99516339626117)) (lf 11806208975238511067168) (lf 1080995317913796814) (lf 123154631475296)) (node (node (lf 1279039888305635348) (lf 7305604282303086018568) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 57730333745221) (lf 925761) (lf 1008889887871205400)) (node (node (lf 1053936882281627786) (lf 855760901994168332) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 135804116066455) (lf 3490125) (lf 900818886352961588))) (node (node (node (lf 1155211) (lf 954875276826345536) (lf 1155211) (lf 1155211)) (node (lf 35737953558553) (lf 7010591503803715354666) (lf 35737953558553) (lf 35737953558553)) (lf 1892455) (lf 98965375664180)) (node (node (lf 100615582834835) (lf 9150639015030982262860) (lf 100615582834835) (lf 100615582834835)) (lf 55531042054213) (lf 679987) (lf 6715317487938654404632)) (node (node (lf 2617548835) (lf 7305766411889671651336) (lf 2617548835) (lf 2617548835)) (lf 8043708269824413548682) (lf 3293463) (lf 819740902544556060)) (node (node (lf 516145) (lf 693635712381304852) (lf 516145) (lf 516145)) (lf 66526426865737) (lf 3162463) (lf 900818889976905780)))) (node (node (node (node (lf 1335429) (lf 900819985864589366) (lf 1335429) (lf 1335429)) (node (lf 12148170899) (lf 81369766690836) (lf 12148170899) (lf 12148170899)) (lf 1679517) (lf 3285391)) (node (node (lf 10805715081) (lf 1008926169741606976) (lf 10805715081) (lf 10805715081)) (node (lf 1116994424628740248) (lf 8191246185913173721150) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 66527500738633) (lf 116557561364544)) (node (node (lf 48929945329673) (lf 1080981566769725526) (lf 48929945329673) (lf 48929945329673)) (lf 1468229559387750471) (lf 16712130791) (lf 819738703521300504)) (node (node (lf 125906229436549) (lf 5682263784414951669772) (lf 125906229436549) (lf 125906229436549)) (lf 1513271053890756680) (lf 3473717) (lf 1080949680932519964))) (node (node (node (lf 1409392645) (lf 981884782781349942) (lf 1409392645) (lf 1409392645)) (node (lf 1499191) (lf 7010510430214329516058) (lf 1499191) (lf 1499191)) (lf 6510338129) (lf 774702708119928856)) (node (node (lf 7748434236364146507923) (lf 1117021358502264896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523358271) (lf 8781650089261079969866) (lf 8523358271) (lf 8523358271)) (lf 129207784521898) (lf 1035945571368353878)) (node (node (lf 1269787) (lf 5534689829625983565832) (lf 1269787) (lf 1269787)) (lf 48933166964805) (lf 16712122552) (lf 7822320290746845429784)) (node (node (lf 12416589961) (lf 6272586616372495335436) (lf 12416589961) (lf 12416589961)) (lf 1531272257522401300) (lf 3547567) (lf 9150485875051465343020))) (node (node (node (lf 1630343) (lf 954865384040333370) (lf 1630343) (lf 1630343)) (node (lf 105015642742935) (lf 7453250308979743342630) (lf 105015642742935) (lf 105015642742935)) (lf 15772442787) (lf 819749699509993516)) (node (node (lf 7822122132367603810436) (lf 1026930674659786824) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 13356277955) (lf 1974385) (lf 1053968765970890854)) (node (node (lf 10537361557) (lf 7010510420318724866056) (lf 10537361557) (lf 10537361557)) (lf 48933703852041) (lf 3514795) (lf 1116976278928293912)) (node (node (lf 1417261) (lf 891789699013197836) (lf 1417261) (lf 1417261)) (lf 1108003719927611542) (lf 3342673) (lf 981883680853590068))) (node (node (node (lf 42334217805837) (lf 112158642372672) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023605) (lf 7231979454286396899370) (lf 66524816023605) (lf 66524816023605)) (lf 61029808136231) (lf 1035927979182309430)) (node (node (lf 963853893275631750) (lf 981901275455766612) (lf 963853893275631750) (lf 963853893275631750)) (lf 97926681079912863791333380) (lf 2023603) (lf 6641602569237720039448)) (node (node (lf 12013854883) (lf 855758702970912776) (lf 12013854883) (lf 12013854883)) (lf 8634058124478159274122) (lf 3195163) (lf 981870486714056732)) (node (node (lf 909355) (lf 7010483405318030360596) (lf 909355) (lf 909355)) (lf 52232909840411) (lf 3514795) (lf 918833288486420532)))) (node (node (node (node (lf 1204363) (lf 1008906378532094006) (lf 1204363) (lf 1204363)) (node (lf 12550824099) (lf 7010456384819777716246) (lf 12550824099) (lf 12550824099)) (lf 69825498701915) (lf 3424627)) (node (node (lf 1204243) (lf 119855223881792) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 891820484265033796) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1925227) (lf 126453166161984)) (node (node (lf 48932092846089) (lf 1117012562812010586) (lf 48932092846089) (lf 48932092846089)) (lf 118211393167559) (lf 16577781943) (lf 900803493190172696)) (node (node (lf 15503515811) (lf 6272559594774731063308) (lf 15503515811) (lf 15503515811)) (lf 14430150867) (lf 3408183) (lf 819749694476828716))) (node (node (node (lf 10000343173) (lf 1035927978309894198) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855654) (lf 8781415875692177211418) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1859683) (lf 954846693215076376)) (node (node (lf 46732801155093) (lf 136347898544192) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819316918) (lf 1071978764487688286) (lf 12819316918) (lf 12819316918)) (lf 69826572574823) (lf 1035947770391609434)) (node (node (lf 837755303000948874) (lf 666607517547266056) (lf 837755303000948874) (lf 837755303000948874)) (lf 57729796874311) (lf 1040505) (lf 900803496814116888)) (node (node (lf 101166882259080) (lf 7231862344203410636812) (lf 101166882259080) (lf 101166882259080)) (lf 48934106488855) (lf 3211591) (lf 1008900882987483180))) (node (node (node (lf 145140366778372) (lf 954873077803057216) (lf 145140366778372) (lf 145140366778372)) (node (lf 9076653869361651925158) (lf 8191210143922015158310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1603338648727339076) (lf 1035922481624170540)) (node (node (lf 7822230220957885309060) (lf 1080973870188331080) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 13624729795) (lf 1974510) (lf 126453166358630)) (node (node (lf 53330676293661) (lf 7010528434717234380808) (lf 53330676293661) (lf 53330676293661)) (lf 13490503876) (lf 3260681) (lf 6715425576528734748700)) (node (node (lf 97318390292645) (lf 5903633724897170210836) (lf 97318390292645) (lf 97318390292645)) (lf 66526426882133) (lf 3473749) (lf 1053941275965259828))) (node (node (node (lf 7527046280383705464964) (lf 1026937269984591936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11511308769138242404376) (lf 8781505956480817807402) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 135805726941351) (lf 100064887291958)) (node (node (lf 1253401) (lf 1026937271729553492) (lf 1253401) (lf 1253401)) (lf 125908377215173) (lf 135255098540210) (lf 9150359763266782461976)) (node (node (lf 1351717) (lf 882780299661443080) (lf 1351717) (lf 1351717)) (lf 44535388872717) (lf 3440925) (lf 900805695837372444)) (node (node (lf 1450033) (lf 792714903646765076) (lf 1450033) (lf 1450033)) (lf 14967070923) (lf 3457381) (lf 9150566944242804670516))))) (node (node (node (node (node (lf 286725) (lf 9150666023434607001652) (lf 286725) (lf 286725)) (node (lf 16174686353) (lf 7453367392674450538516) (lf 16174686353) (lf 16174686353)) (lf 1794253) (lf 3228009)) (node (node (lf 1695889) (lf 981902372551442496) (lf 1695889) (lf 1695889)) (node (lf 12416639129) (lf 855785090176237624) (lf 12416639129) (lf 12416639129)) (lf 1071983720075411622) (lf 1035930178205564986)) (node (node (lf 18143619768329) (lf 1080980467258097748) (lf 18143619768329) (lf 18143619768329)) (lf 8412670170696942895236) (lf 8121147447) (lf 9150395792063801491480)) (node (node (lf 12148121765) (lf 8191246156226359771144) (lf 12148121765) (lf 12148121765)) (lf 14966972619) (lf 3326241) (lf 981870489130188828))) (node (node (node (lf 1597603) (lf 100064014368822) (lf 1597603) (lf 1597603)) (node (lf 1387139475112755220) (lf 828744800714293270) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 123710025195735) (lf 3449251)) (node (node (lf 12013707411) (lf 123153758814272) (lf 12013707411) (lf 12013707411)) (node (lf 104466155389082) (lf 909835983359918150) (lf 104466155389082) (lf 104466155389082)) (lf 131407411962059) (lf 1117002668079775816)) (node (node (lf 88520954929289) (lf 1117015861346893920) (lf 88520954929289) (lf 88520954929289)) (lf 7896134315035445444742) (lf 8121032761) (lf 1008889885857677336)) (node (node (lf 11208532105) (lf 7305577262904345001996) (lf 11208532105) (lf 11208532105)) (lf 14698569875) (lf 3359035) (lf 954857684640202796))) (node (node (node (lf 13221601413) (lf 1026922976333267002) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091751) (lf 7010591498306157215776) (lf 105015777091751) (lf 105015777091751)) (lf 15772459235) (lf 837755301926486044)) (node (node (lf 99516339658901) (lf 9150539933640156676168) (lf 99516339658901) (lf 99516339658901)) (lf 35738356228129) (lf 132507192058063) (lf 1035951068926492768)) (node (node (lf 18143888236557) (lf 7453160220494521352200) (lf 18143888236557) (lf 18143888236557)) (lf 48933703852101) (lf 991329) (lf 963853891597418520)) (node (node (lf 129205167038635) (lf 7453313345080875483148) (lf 129205167038635) (lf 129205167038635)) (lf 135804653068487) (lf 3342667) (lf 7822239241346715402292))) (node (node (node (lf 13490069641) (lf 1080973869248479296) (lf 13490069641) (lf 13490069641)) (node (lf 35737953558581) (lf 8781559997477323096102) (lf 35737953558581) (lf 35737953558581)) (lf 15369781412) (lf 954862086377865268)) (node (node (lf 10256777044238889312274) (lf 9150611993433217990732) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 1613893) (lf 974899) (lf 136348771008632)) (node (node (lf 88521156264080) (lf 828737104132898824) (lf 88521156264080) (lf 88521156264080)) (lf 58829979623499) (lf 3211543) (lf 819740898383806492)) (node (node (lf 96768634421388) (lf 5903651739295679725588) (lf 96768634421388) (lf 96768634421388)) (lf 66526426882073) (lf 3440987) (lf 7822320306140008218676)))) (node (node (node (node (lf 1161964990027153412) (lf 8412553067204515938358) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12282405043) (lf 909808493958610964) (lf 12282405043) (lf 12282405043)) (lf 1843357) (lf 3457387)) (node (node (lf 9731940489) (lf 1080981565829988416) (lf 9731940489) (lf 9731940489)) (node (lf 16711622837) (lf 999900279326097464) (lf 16711622837) (lf 16711622837)) (lf 66527500755045) (lf 102263910547514)) (node (node (lf 48932092846103) (lf 1008923972731666518) (lf 48932092846103) (lf 48932092846103)) (lf 56630687899719) (lf 7986798679) (lf 7379517368183718068248)) (node (node (lf 15369412773) (lf 74773770665992) (lf 15369412773) (lf 15369412773)) (lf 16040845519) (lf 3375413) (lf 9150620974244193681436))) (node (node (node (lf 1409359877) (lf 918834387998048310) (lf 1409359877) (lf 1409359877)) (node (lf 828761849185206420) (lf 82470352125974) (lf 828761849185206420) (lf 828761849185206420)) (lf 122610177982670) (lf 3416479)) (node (node (lf 14161207443) (lf 1117019159478976576) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 108858631192646) (lf 35738356244535) (lf 35738356244535)) (lf 130857656139978) (lf 1080976070084001868)) (node (node (lf 828746454143238280) (lf 1117021358905032810) (lf 828746454143238280) (lf 828746454143238280)) (lf 8486466157489704943750) (lf 2040054) (lf 1116976278525181976)) (node (node (lf 12416589989) (lf 8191020978444014092300) (lf 12416589989) (lf 12416589989)) (lf 1531272257522516036) (lf 3162431) (lf 1080958476085624876))) (node (node (node (lf 1122439) (lf 102263037624378) (lf 1122439) (lf 1122439)) (node (lf 135802102669479) (lf 855774096133701668) (lf 135802102669479) (lf 135802102669479)) (lf 15504007363) (lf 1035913685531148316)) (node (node (lf 117110136348821) (lf 9150566955237920948296) (lf 117110136348821) (lf 117110136348821)) (lf 1597507) (lf 131957436268750) (lf 1053967666459263076)) (node (node (lf 1279038238836817932) (lf 720650713075810312) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 48933166948361) (lf 794689) (lf 1026904286380720152)) (node (node (lf 1053944578930204810) (lf 7305793435686459179020) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1108007568553951430) (lf 3211601) (lf 918833285130879028))) (node (node (node (lf 1269899) (lf 1008918473160097856) (lf 1269899) (lf 1269899)) (node (lf 66524816023607) (lf 7453313361573549899818) (lf 66524816023607) (lf 66524816023607)) (lf 61029942616135) (lf 837769595577647158)) (node (node (lf 118209782161559) (lf 1117004866230616140) (lf 118209782161559) (lf 118209782161559)) (lf 55531042086981) (lf 1666396739890462770) (lf 702645109048705048)) (node (node (lf 11208532131) (lf 7453340364479616499720) (lf 11208532131) (lf 11208532131)) (lf 8634004080183119200394) (lf 3326231) (lf 837755296893321244)) (node (node (lf 909361) (lf 8781343814799604269076) (lf 909361) (lf 909361)) (lf 48933972287513) (lf 3277151) (lf 7822338320538517733428)))) (node (node (node (node (lf 1597573) (lf 918834384642506806) (lf 1597573) (lf 1597573)) (node (lf 12550856883) (lf 81370840432660) (lf 12550856883) (lf 12550856883)) (lf 1008926177527169180) (lf 3482023)) (node (node (lf 11879456905) (lf 1026940568519524416) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 104460584615998) (lf 1531963) (lf 1531963)) (lf 13282160193960349040712) (lf 117657073008704)) (node (node (lf 48932092846101) (lf 1117010363788755030) (lf 48932092846101) (lf 48932092846101)) (lf 1468229559387742274) (lf 16712130775) (lf 837753097870065688)) (node (node (lf 8412526040113556504708) (lf 5903624713299868942348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5839167571) (lf 3506485) (lf 1116978477951549468))) (node (node (node (lf 4630618117) (lf 1008906380545622070) (lf 4630618117) (lf 4630618117)) (node (lf 34638441930775) (lf 7305658335394219212826) (lf 34638441930775) (lf 34638441930775)) (lf 53332689952801) (lf 810731505138958360)) (node (node (lf 1220629) (lf 128651317035072) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 1071967769371410506) (lf 69823216705591) (lf 69823216705591)) (lf 1957999) (lf 1117010364661170262)) (node (node (lf 50031738724379) (lf 5682263782215928414216) (lf 50031738724379) (lf 50031738724379)) (lf 57729259987013) (lf 2039992) (lf 8412616101106624823320)) (node (node (lf 96768164659336) (lf 7010456379322219577356) (lf 96768164659336) (lf 96768164659336)) (lf 117112082825364) (lf 3195205) (lf 900814491930394668))) (node (node (node (lf 1122313) (lf 1026922978078392378) (lf 1122313) (lf 1122313)) (node (lf 135802505322663) (lf 8191120071929467584550) (lf 135802505322663) (lf 135802505322663)) (lf 8634112179769926238370) (lf 94567328645164)) (node (node (lf 7822230220957885309074) (lf 9150620998433449492552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 13624713411) (lf 62129856913489) (lf 1080990363735162982)) (node (node (lf 720662262378037388) (lf 7305658325498614562824) (lf 720662262378037388) (lf 720662262378037388)) (lf 57729796874249) (lf 3178761) (lf 6641602571436743295004)) (node (node (lf 26941055131685) (lf 909804097522712588) (lf 26941055131685) (lf 26941055131685)) (lf 1108007568553853078) (lf 3375445) (lf 1008905279020466228))) (node (node (node (lf 1206988891270258692) (lf 963886874261880896) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 66524279119897) (lf 7305766430581369323562) (lf 66524279119897) (lf 66524279119897)) (lf 108203214782563847118798918) (lf 1053942377691824182)) (node (node (lf 7896026202252887867526) (lf 9150593983432754987092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 125907571876035) (lf 1859795) (lf 6715389545532692463640)) (node (node (lf 15235080355) (lf 8781505937789120135176) (lf 15235080355) (lf 15235080355)) (lf 44535388921925) (lf 3244315) (lf 1116978477548437532)) (node (node (lf 516135) (lf 720657310145576980) (lf 516135) (lf 516135)) (lf 1558297154224275530) (lf 3375461) (lf 8412670159695316156468)))) (node (node (node (node (lf 1335435) (lf 1026920777310011446) (lf 1335435) (lf 1335435)) (node (lf 12550824083) (lf 720658409657204758) (lf 12550824083) (lf 12550824083)) (lf 69825498701911) (lf 3506547)) (node (node (lf 1543675923) (lf 1026943867054456896) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 891820485338775620) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61030076604459) (lf 128652189450304)) (node (node (lf 84628054252200188107210772) (lf 1026943868799320160) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 127007486189767) (lf 16577650871) (lf 918817891968090136)) (node (node (lf 15503646887) (lf 6493920523659648335884) (lf 15503646887) (lf 15503646887)) (lf 14698602707) (lf 3424567) (lf 7896026213243641315372))) (node (node (node (lf 11074084997) (lf 1053942376819408950) (lf 11074084997) (lf 11074084997)) (node (lf 93696104703966975552176150) (lf 7010591495007622332442) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6913040483) (lf 1116976279800709144)) (node (node (lf 46732801187861) (lf 7822338331533634011208) (lf 46732801187861) (lf 46732801187861)) (lf 1564858) (lf 69826438324327) (lf 1053962168901124186)) (node (node (lf 981870491076804746) (lf 666607518621007880) (lf 981870491076804746) (lf 981870491076804746)) (lf 44535120453641) (lf 1040497) (lf 9150503878454858579992)) (node (node (lf 1400875) (lf 7010528436916257636364) (lf 1400875) (lf 1400875)) (lf 52232641372183) (lf 3227975) (lf 9150620983040286703660))) (node (node (node (lf 145140366901257) (lf 963880277192015936) (lf 145140366901257) (lf 145140366901257)) (node (lf 9076653869361651925142) (lf 8781505954281794551846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1603338648727339044) (lf 1116987274916986924)) (node (node (lf 1237015) (lf 1117002667207360584) (lf 1237015) (lf 1237015)) (lf 14161600707) (lf 16175186096) (lf 1080992562758418538)) (node (node (lf 1297071879269613592) (lf 7305676339897124077576) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 110514207752328) (lf 3293449) (lf 810733699129049116)) (node (node (lf 97318390243469) (lf 6272568606372032331796) (lf 97318390243469) (lf 97318390243469)) (lf 48934106603545) (lf 3490133) (lf 1080962874132135988))) (node (node (node (lf 7527046286980976582794) (lf 1035944469373550656) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11511308769138242387992) (lf 7453367404769078444074) (lf 11511308769138242387992) (lf 11511308769138242387992)) (lf 131407143297191) (lf 102263910039610)) (node (node (lf 18143619768341) (lf 9150621005030519259220) (lf 18143619768341) (lf 18143619768341)) (lf 125907571875973) (lf 2023543) (lf 774702707247513624)) (node (node (lf 55528894341157) (lf 882780300735184904) (lf 55528894341157) (lf 55528894341157)) (lf 1495237412451287052) (lf 3490077) (lf 9150503880653881835548)) (node (node (lf 1369155863667154988) (lf 7010591491709087449108) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 14967070875) (lf 3506533) (lf 981883683269722164))))) (node (node (node (node (node (lf 548869) (lf 1080962875072053300) (lf 548869) (lf 548869)) (node (lf 3691421747) (lf 882786896194338836) (lf 3691421747) (lf 3691421747)) (lf 1794205) (lf 3309929)) (node (node (lf 1695883) (lf 1008923970718318656) (lf 1695883) (lf 1695883)) (node (lf 16711622839) (lf 8191210153817619808312) (lf 16711622839) (lf 16711622839)) (lf 1108012517094375590) (lf 1053944576715079738)) (node (node (lf 31338296188951) (lf 1117009264277127252) (lf 31338296188951) (lf 31338296188951)) (lf 8412670172895966150788) (lf 8523800679) (lf 810731504266543128)) (node (node (lf 11611185285) (lf 891787499989942280) (lf 11611185285) (lf 11611185285)) (lf 16040714443) (lf 3162407) (lf 1008892086894460956))) (node (node (node (lf 7158066364012550996100) (lf 900819989488533558) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716973625493) (lf 855766398478565398) (lf 101716973625493) (lf 101716973625493)) (lf 123710025162959) (lf 3506553)) (node (node (lf 14161191059) (lf 1080989262411497536) (lf 14161191059) (lf 14161191059)) (node (lf 102816283967642) (lf 8781560015069509140550) (lf 102816283967642) (lf 102816283967642)) (lf 131407411962027) (lf 109960223506504)) (node (node (lf 101715631349911) (lf 1035953267077333092) (lf 101715631349911) (lf 101715631349911)) (lf 8486430125394151096454) (lf 8120901689) (lf 1026904284635594776)) (node (node (lf 12416589991) (lf 7453151215494289850380) (lf 12416589991) (lf 12416589991)) (lf 48933972369429) (lf 3440955) (lf 963864884029161516))) (node (node (node (lf 11074183301) (lf 1035930175722225722) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091735) (lf 87967910264864) (lf 105015777091735) (lf 105015777091735)) (lf 15369789635) (lf 85771235622940)) (node (node (lf 99516071190661) (lf 954873080621727816) (lf 99516071190661) (lf 99516071190661)) (lf 35737953509409) (lf 131407411994831) (lf 1080987065200279648)) (node (node (lf 15944730714125) (lf 675614716802023432) (lf 15944730714125) (lf 15944730714125)) (lf 57729796874309) (lf 991297) (lf 9150566928849641881624)) (node (node (lf 129205167022243) (lf 828739304229896204) (lf 129205167022243) (lf 129205167022243)) (lf 122609976533143) (lf 3375437) (lf 9150404814656219037748))) (node (node (node (lf 13490135177) (lf 1117002666804314176) (lf 13490135177) (lf 13490135177)) (node (lf 31339772813337) (lf 8781650069469870669862) (lf 31339772813337) (lf 31339772813337)) (lf 125909249589412) (lf 1080962875944468532)) (node (node (lf 1252047979033067543) (lf 9150621000632472748108) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 46734412161093) (lf 811091) (lf 6346382606463792283672)) (node (node (lf 123156108116112) (lf 828737105206640648) (lf 123156108116112) (lf 123156108116112)) (lf 1486246157188948034) (lf 3227927) (lf 7822239228152575868956)) (node (node (lf 401451) (lf 6272586620770541846548) (lf 401451) (lf 401451)) (lf 66526963769429) (lf 3473755) (lf 8412616116499787612212)))) (node (node (node (node (lf 1138821) (lf 8486340043499488362550) (lf 1138821) (lf 1138821)) (node (lf 12550840499) (lf 909808494495481876) (lf 12550840499) (lf 12550840499)) (lf 1745101) (lf 3539307)) (node (node (lf 10805715085) (lf 1117010363385823296) (lf 10805715085) (lf 10805715085)) (node (lf 136901614280857) (lf 882809985938522174) (lf 136901614280857) (lf 136901614280857)) (lf 57731273498697) (lf 109960223064128)) (node (node (lf 18143619751945) (lf 1026938371241181270) (lf 18143619751945) (lf 18143619751945)) (lf 1468220762355195970) (lf 7986798647) (lf 7822239225953552613400)) (node (node (lf 15369281669) (lf 74773770731528) (lf 15369281669) (lf 15369281669)) (lf 1513262256791060552) (lf 3391797) (lf 1035913684658733084))) (node (node (node (lf 2483101701) (lf 9150539923744552026166) (lf 2483101701) (lf 2483101701)) (node (lf 99517749035156) (lf 6272613645666841002010) (lf 99517749035156) (lf 99517749035156)) (lf 1843297) (lf 3383707)) (node (node (lf 12013756563) (lf 126452293746752) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 999907975907491910) (lf 69823350956091) (lf 69823350956091)) (lf 130857656139946) (lf 1117004867103031372)) (node (node (lf 828750302635278472) (lf 1117024657439916144) (lf 828750302635278472) (lf 828750302635278472)) (lf 1646665) (lf 16712122552) (lf 83571339952152)) (node (node (lf 11879620745) (lf 666609717644263436) (lf 11879620745) (lf 11879620745)) (lf 1531272257522515988) (lf 3350935) (lf 1116987273641459756))) (node (node (node (lf 1237127) (lf 9150485882748046737466) (lf 1237127) (lf 1237127)) (node (lf 105015642841255) (lf 7010528451209908797478) (lf 105015642841255) (lf 105015642841255)) (lf 15504007331) (lf 1116978478823964700)) (node (node (lf 117110136283269) (lf 8855446071655795523656) (lf 117110136283269) (lf 117110136283269)) (lf 4765294659) (lf 131957436235982) (lf 1117018061242564708)) (node (node (lf 1279039888305586188) (lf 7305649318299359805448) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 57729259970569) (lf 3195139) (lf 9150638986443679940632)) (node (node (lf 8633913990596238000266) (lf 7453367388276404027404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 999917328870719638) (lf 3244369) (lf 954862082686713908))) (node (node (node (lf 1400971) (lf 1080976068271767616) (lf 1400971) (lf 1400971)) (node (lf 66524279136281) (lf 828755795830571050) (lf 66524279136281) (lf 66524279136281)) (lf 61029942616103) (lf 100064886784054)) (node (node (lf 118209782145171) (lf 963886876946251860) (lf 118209782145171) (lf 118209782145171)) (lf 46734412128261) (lf 2023651) (lf 9150287705672744402968)) (node (node (lf 11476967587) (lf 855758701360300040) (lf 11476967587) (lf 11476967587)) (lf 8634058124478226456714) (lf 3408153) (lf 837755301054070812)) (node (node (lf 352295) (lf 6272613642368306118676) (lf 352295) (lf 352295)) (lf 66526426865689) (lf 3318163) (lf 8412634130898297126964)))) (node (node (node (node (lf 1138823) (lf 954863182198341686) (lf 1138823) (lf 1138823)) (node (lf 12282388643) (lf 81370840498196) (lf 12282388643) (lf 12282388643)) (lf 1826911) (lf 3359091)) (node (node (lf 11879587985) (lf 1080983764853276736) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 8781650082664010203198) (lf 34638576050203) (lf 34638576050203)) (lf 13282196226605860044872) (lf 119856096297024)) (node (node (lf 31338296188937) (lf 1008926171754922074) (lf 31338296188937) (lf 31338296188937)) (lf 118210990497987) (lf 16712130743) (lf 9150422813661565763608)) (node (node (lf 1324114369164140578) (lf 6051198665889813790732) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 6107603027) (lf 3522869) (lf 7822230229749414133804))) (node (node (node (lf 4630814725) (lf 9150611981338590085174) (lf 4630814725) (lf 4630814725)) (node (lf 31339772698647) (lf 8191102050933888303130) (lf 31339772698647) (lf 31339772698647)) (lf 53332287299617) (lf 819738704393715736)) (node (node (lf 29139004497941) (lf 1117024657037197376) (lf 29139004497941) (lf 29139004497941)) (node (lf 11732696719620923932726) (lf 6980042832) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 62129856929895) (lf 117657073336406)) (node (node (lf 1270064576834265106) (lf 6789068426640514777096) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 40136939708425) (lf 8523735135) (lf 8855337958876459368472)) (node (node (lf 101166211170440) (lf 6272613637970259607564) (lf 101166211170440) (lf 101166211170440)) (lf 1761367) (lf 3227973) (lf 9150539918246993887276))) (node (node (node (lf 145137145552900) (lf 1035930177333149754) (lf 145137145552900) (lf 145137145552900)) (node (lf 135801968320663) (lf 8781415882289246978086) (lf 135801968320663) (lf 135801968320663)) (lf 1876069) (lf 963864887586111532)) (node (node (lf 7822230218758660702340) (lf 1035937873914544200) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 14161584323) (lf 7584161873) (lf 1117019160485757030)) (node (node (lf 1318945) (lf 7453232278088559411208) (lf 1318945) (lf 1318945)) (lf 57730333745161) (lf 3211529) (lf 7822194192156302082076)) (node (node (lf 24741897609229) (lf 76972793987084) (lf 24741897609229) (lf 24741897609229)) (lf 9076798001593970114710) (lf 3391829) (lf 1026919677798383668))) (node (node (node (lf 6346382602072256233604) (lf 981901273039798336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 66524816023577) (lf 7453340383171314171946) (lf 66524816023577) (lf 66524816023577)) (lf 131407143526567) (lf 1080963975456096310)) (node (node (lf 963870386017198214) (lf 1008922873220038740) (lf 963870386017198214) (lf 963870386017198214)) (lf 125907840311491) (lf 1859763) (lf 774702703086764056)) (node (node (lf 12013887651) (lf 7305793433487435923464) (lf 12013887651) (lf 12013887651)) (lf 44535388921869) (lf 3326235) (lf 85770363207708)) (node (node (lf 909351) (lf 8781370836397368541204) (lf 909351) (lf 909351)) (lf 1558297154224275482) (lf 3391845) (lf 9150539922645040398388)))) (node (node (node (node (lf 1597579) (lf 1035927976698970166) (lf 1597579) (lf 1597579)) (node (lf 1387139475112869924) (lf 7010528442413815775254) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 69825364451415) (lf 3252619)) (node (node (lf 1812127763) (lf 1053965465221333056) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 107758045757508) (lf 105015911211163) (lf 105015911211163)) (lf 1630363545429098570) (lf 131950724382784)) (node (node (lf 88520954929301) (lf 1035951068054077536) (lf 88520954929301) (lf 88520954929301)) (lf 127008023060679) (lf 2039929) (lf 954846689523925016)) (node (node (lf 1035927981061849222) (lf 6789068428839538032652) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14430134467) (lf 3227961) (lf 9150404810258172526636))) (node (node (node (lf 13221568645) (lf 1080963974583681078) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730988573316399126) (lf 7305766421785276301338) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7181475939) (lf 83572212875288)) (node (node (lf 99516071190675) (lf 8265060189303468556360) (lf 99516071190675) (lf 99516071190675)) (lf 1564854) (lf 13503584177088541573222) (lf 1080983766665396314)) (node (node (lf 981886983751221386) (lf 6789077433839769534472) (lf 981886983751221386) (lf 981886983751221386)) (lf 57730333745223) (lf 1040481) (lf 9150539907251877609496)) (node (node (lf 58827831877675) (lf 7453250294686092181516) (lf 58827831877675) (lf 58827831877675)) (lf 103367511432038939215151174) (lf 3260743) (lf 1116987274044571692))) (node (node (node (lf 10268778629) (lf 981894675969933376) (lf 10268778629) (lf 10268778629)) (node (lf 9076626847213796245654) (lf 7453376409769309945894) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1603336999258325028) (lf 94567329153068)) (node (node (lf 47832447000599) (lf 9150539935839179931724) (lf 47832447000599) (lf 47832447000599)) (lf 15235342531) (lf 16175186096) (lf 1117021359777448042)) (node (node (lf 1297089473536073752) (lf 7305703361494888349704) (lf 1297089473536073752) (lf 1297089473536073752)) (lf 13490503816) (lf 3326217) (lf 9150395794262824747036)) (node (node (lf 96768634470564) (lf 6789077440436839301140) (lf 96768634470564) (lf 96768634470564)) (lf 53332287348761) (lf 3539285) (lf 1116991671687970868))) (node (node (node (lf 7527046286980775231620) (lf 1080980466318344256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639157) (lf 8781541985277836836906) (lf 12416639157) (lf 12416639157)) (lf 135805189808295) (lf 963872584167505978)) (node (node (lf 13745439023113) (lf 1035944470984310868) (lf 13745439023113) (lf 13745439023113)) (lf 125908377182341) (lf 8523817079) (lf 6715425574329711493144)) (node (node (lf 11611185315) (lf 7453376393276635529224) (lf 11611185315) (lf 11611185315)) (lf 13758980293) (lf 3522845) (lf 918820094346887196)) (node (node (lf 11879686289) (lf 828743701202665492) (lf 11879686289) (lf 11879686289)) (lf 999919527894007962) (lf 3539301) (lf 1008905281033994292))))) (node (node (node (node (node (lf 548883) (lf 1116991672091082804) (lf 548883) (lf 548883)) (node (lf 3959857203) (lf 882786897804951572) (lf 3959857203) (lf 3959857203)) (lf 1843413) (lf 3359083)) (node (node (lf 1695879) (lf 1026938369496236096) (lf 1695879) (lf 1695879)) (node (lf 136901614297241) (lf 101162049732664) (lf 136901614297241) (lf 136901614297241)) (lf 1108016365720617126) (lf 1080966174479351866)) (node (node (lf 31337759301641) (lf 9150566962934502342742) (lf 31337759301641) (lf 31337759301641)) (lf 8412670172896167501956) (lf 8523800663) (lf 6863008534118911098904)) (node (node (lf 15369347237) (lf 8781541966586139164680) (lf 15369347237) (lf 15369347237)) (lf 14966972615) (lf 3309863) (lf 9150611967044938924060))) (node (node (node (lf 1089541) (lf 7822338321638029361206) (lf 1089541) (lf 1089541)) (node (lf 101167217918116) (lf 8191210135125922136086) (lf 101167217918116) (lf 101167217918116)) (lf 123160269373646) (lf 3187075)) (node (node (lf 10403111059) (lf 1117018059967332416) (lf 10403111059) (lf 10403111059)) (node (lf 855786745484361882) (lf 108857557385286) (lf 855786745484361882) (lf 855786745484361882)) (lf 131407411765419) (lf 1026932874555457612)) (node (node (lf 101715631349909) (lf 1117018060370149476) (lf 101715631349909) (lf 101715631349909)) (lf 8486466154191170060422) (lf 66527500640313) (lf 1035911484024553496)) (node (node (lf 11879637129) (lf 666609716033650700) (lf 11879637129) (lf 11879637129)) (lf 46734814781461) (lf 3473723) (lf 981879282807078956))) (node (node (node (lf 13221666949) (lf 1080966172667019322) (lf 13221666949) (lf 13221666949)) (node (lf 135802505339063) (lf 7010528450110397169700) (lf 135802505339063) (lf 135802505339063)) (lf 15369789603) (lf 954848892238331932)) (node (node (lf 117110136316053) (lf 9150548940839411433544) (lf 117110136316053) (lf 117110136316053)) (lf 4362543137) (lf 131957436268774) (lf 1117015862219309152)) (node (node (lf 18143888187405) (lf 6125012661583527231496) (lf 18143888187405) (lf 18143888187405)) (lf 44535120437257) (lf 925793) (lf 981868290106933272)) (node (node (lf 837764100167843978) (lf 7231979437793722482700) (lf 837764100167843978) (lf 837764100167843978)) (lf 135804653068439) (lf 3457357) (lf 819754096684089396))) (node (node (node (lf 7379382255801213173892) (lf 109959619084352) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 66524279136309) (lf 7010555475006696325162) (lf 66524279136309) (lf 66524279136309)) (lf 15369535652) (lf 1116991672963498036)) (node (node (lf 1252047979033059346) (lf 1035940072937799756) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 55530505183301) (lf 811059) (lf 6641530511643681980440)) (node (node (lf 123156108083344) (lf 7231979435594699227144) (lf 123156108083344) (lf 123156108083344)) (lf 129206509461699) (lf 3277079) (lf 9150404801462079504412)) (node (node (lf 401447) (lf 7010456383720266088468) (lf 401447) (lf 401447)) (lf 53332287332377) (lf 3490139) (lf 9150485879449511854132)))) (node (node (node (node (lf 1204357) (lf 9150422830154240180278) (lf 1204357) (lf 1204357)) (node (lf 12148170915) (lf 909808495569223700) (lf 12148170915) (lf 12148170915)) (lf 1745053) (lf 3162479)) (node (node (lf 11879456909) (lf 117656200593472) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 882809987549134910) (lf 16711622809) (lf 16711622809)) (lf 66527500755017) (lf 112159514787904)) (node (node (lf 31337759285257) (lf 1035945570495938646) (lf 31337759285257) (lf 31337759285257)) (lf 1468229558448218178) (lf 7986667575) (lf 9150404799263056248856)) (node (node (lf 125906229502117) (lf 5534689831825006821388) (lf 125906229502117) (lf 125906229502117)) (lf 1513271052884082760) (lf 3424565) (lf 1053928083168247836))) (node (node (node (lf 4630585349) (lf 954863185017077814) (lf 4630585349) (lf 4630585349)) (node (lf 101167217803412) (lf 7010483408616565243930) (lf 101167217803412) (lf 101167217803412)) (lf 53332690018385) (lf 702645114081869848)) (node (node (lf 14161240211) (lf 1080992560946430016) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 8781650087062056714310) (lf 69823350956087) (lf 69823350956087)) (lf 130857655943338) (lf 1117009265149542484)) (node (node (lf 828750302635262088) (lf 5460866824533992112136) (lf 828750302635262088) (lf 828750302635262088)) (lf 44535120453701) (lf 16712122552) (lf 7527172385566955733016)) (node (node (lf 12416491657) (lf 8781316788803793485836) (lf 12416491657) (lf 12416491657)) (lf 1531270608053633044) (lf 3375425) (lf 94566456229932))) (node (node (node (lf 1368199) (lf 7822338323837052616762) (lf 1368199) (lf 1368199)) (node (lf 100617327796375) (lf 7305676356389798494246) (lf 100617327796375) (lf 100617327796375)) (lf 15772442819) (lf 85771236130844)) (node (node (lf 6641530511650192507012) (lf 9150611991234194735176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 5033746499) (lf 131407344877774) (lf 125353654730852)) (node (node (lf 88521223397525) (lf 6272640657369000624136) (lf 88521223397525) (lf 88521223397525)) (lf 57730333810761) (lf 3318163) (lf 1080947481909264408)) (node (node (lf 1053944578863022218) (lf 882782498684698636) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1108007568553951382) (lf 3293521) (lf 963869282075672628))) (node (node (node (lf 1663115) (lf 1117004865827602496) (lf 1663115) (lf 1663115)) (node (lf 35737953542169) (lf 828755796904312874) (lf 35737953542169) (lf 35737953542169)) (lf 57731273252903) (lf 1035927978913873974)) (node (node (lf 819738705199775878) (lf 9150566961834990714964) (lf 819738705199775878) (lf 819738705199775878)) (lf 97926090784102505085681668) (lf 2023635) (lf 702645113209454616)) (node (node (lf 11476983971) (lf 855758701897170952) (lf 11476983971) (lf 11476983971)) (lf 8634058123378647646346) (lf 3162395) (lf 954848888547180572)) (node (node (lf 516139) (lf 6789122476433113088020) (lf 516139) (lf 516139)) (lf 66526426767385) (lf 3342687) (lf 9150503893848021368884)))) (node (node (node (node (lf 1204359) (lf 963870381587300406) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 5903651740395191353366) (lf 12282388627) (lf 12282388627)) (lf 53332690034775) (lf 3391859)) (node (node (lf 792721505079361672) (lf 1117012562409111616) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1414164371814629418) (lf 891820483728162884) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 13282196226605860028488) (lf 123154631229504)) (node (node (lf 48930482233353) (lf 9150612001129799385178) (lf 48930482233353) (lf 48930482233353)) (lf 127007083520195) (lf 16577781975) (lf 837753102030815256)) (node (node (lf 12282290339) (lf 6124985642184786214924) (lf 12282290339) (lf 12282290339)) (lf 6107619411) (lf 3359031) (lf 9150395803058917769260))) (node (node (node (lf 9463472261) (lf 1026920779055136822) (lf 9463472261) (lf 9463472261)) (node (lf 34638307581975) (lf 7010528444612839030810) (lf 34638307581975) (lf 34638307581975)) (lf 15101313184) (lf 83572212367384)) (node (node (lf 46731190542357) (lf 131949851967552) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819316918) (lf 122052770775128) (lf 12819316918) (lf 12819316918)) (lf 69826572574827) (lf 1026940571136852058)) (node (node (lf 120409073885339) (lf 7231790284410349322248) (lf 120409073885339) (lf 120409073885339)) (lf 48933703852103) (lf 8523735103) (lf 9150485864056349065240)) (node (node (lf 101166882275464) (lf 7010483400919983849484) (lf 101166882275464) (lf 101166882275464)) (lf 52232775721031) (lf 3162439) (lf 954857687458938924))) (node (node (node (lf 1188989885655097348) (lf 1116994970625966138) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 7010591510958326464662) (lf 7010591501604692099110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 57731139018789) (lf 981879286095626284)) (node (node (lf 7822230220957683957892) (lf 9150639012831959007304) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 15235326147) (lf 62129454063665) (lf 1117019160754192486)) (node (node (lf 35736342732825) (lf 8781397851398063046664) (lf 35736342732825) (lf 35736342732825)) (lf 110514274869385) (lf 3227913) (lf 774704906270769180)) (node (node (lf 26941055082509) (lf 5682272796012252938260) (lf 26941055082509) (lf 26941055082509)) (lf 48934106603593) (lf 3424597) (lf 1035926877187342388))) (node (node (node (lf 7526974222789667537028) (lf 1008922871206674496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11511056563710617616408) (lf 855777394668585002) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 127008828350631) (lf 1116992772475125814)) (node (node (lf 963870385950048390) (lf 9150611997831264501844) (lf 963870385950048390) (lf 963870385950048390)) (lf 125907840344261) (lf 1728691) (lf 7822194189957278826520)) (node (node (lf 15235113123) (lf 882780299124572168) (lf 15235113123) (lf 15235113123)) (lf 42336231399437) (lf 3375389) (lf 9150485866255372320796)) (node (node (lf 909375) (lf 747678907372978196) (lf 909375) (lf 909375)) (lf 1558295504352788506) (lf 3424613) (lf 954862085505450036)))) (node (node (node (node (lf 1335443) (lf 1080963973643763766) (lf 1335443) (lf 1335443)) (node (lf 1387139475112869908) (lf 7453250300183650320406) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1576312652513886294) (lf 3408249)) (node (node (lf 10134659219) (lf 1080987063388209216) (lf 10134659219) (lf 10134659219)) (node (lf 104466155454634) (lf 107759119499332) (lf 104466155454634) (lf 104466155454634)) (lf 1630363545429098538) (lf 136348770959424)) (node (node (lf 84122774184073) (lf 1053965466563592288) (lf 84122774184073) (lf 84122774184073)) (lf 127007486173379) (lf 8121147481) (lf 963853888912883736)) (node (node (lf 11879637157) (lf 7010429357724455305228) (lf 11879637157) (lf 11879637157)) (lf 14430134419) (lf 3277113) (lf 819749698637578284))) (node (node (node (lf 10000375941) (lf 1116992771602710582) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091763) (lf 855768597501820954) (lf 105015777091763) (lf 105015777091763)) (lf 7181492323) (lf 810733704162213916)) (node (node (lf 99516339626131) (lf 8855355999663247949896) (lf 99516339626131) (lf 99516339626131)) (lf 12819316918) (lf 132507192090855) (lf 1117012563684425818)) (node (node (lf 1286173) (lf 7010438362724686807048) (lf 1286173) (lf 1286173)) (lf 48933166964745) (lf 1040449) (lf 954846692342661144)) (node (node (lf 3959775267) (lf 765688908372852748) (lf 3959775267) (lf 3959775267)) (lf 122609976631495) (lf 3293511) (lf 819754092523339828))) (node (node (node (lf 13490004101) (lf 1026930672914726976) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651826838) (lf 8191246172719034187814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1603338648727093284) (lf 837768496066019380)) (node (node (lf 1252030384833749010) (lf 9150566957436944203852) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 14161633475) (lf 1974448) (lf 128652189614186)) (node (node (lf 123705863938201) (lf 7010591485112017682440) (lf 123705863938201) (lf 123705863938201)) (lf 13490487432) (lf 3244301) (lf 810733703289798684)) (node (node (lf 792728653582860428) (lf 7010438369321756573716) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426882121) (lf 3408215) (lf 98964502741044))) (node (node (node (lf 1187979) (lf 1117009263874179136) (lf 1187979) (lf 1187979)) (node (lf 101717107974297) (lf 7305766438277950718008) (lf 101717107974297) (lf 101717107974297)) (lf 1108016365720846534) (lf 981886982677020730)) (node (node (lf 31337759301653) (lf 9150639019429028773972) (lf 31337759301653) (lf 31337759301653)) (lf 8412670172896167502018) (lf 8121147495) (lf 810731500105793560)) (node (node (lf 12148056227) (lf 891787498379329544) (lf 12148056227) (lf 12148056227)) (lf 112713499443340) (lf 3244321) (lf 9150539909450900865052)) (node (node (lf 16174686381) (lf 828743702276407316) (lf 16174686381) (lf 16174686381)) (lf 1843419) (lf 3359079) (lf 1035926878798266420))))))
set_option maxRecDepth 524288 in
private def p16703 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5040a1899e972f151433d4b9580320a3c58e49fb803203dc4fd8b938a5e1a224fdc67b0cd60adc1358b930cf619ac15b806900d62bc434582af147627040a289fa972701a41358b951726290e4e0814314852e560358a3b17270aac157868a9723010c03c417582ea05dc27c4b8f818a08ba210c42f084104e614e8138971b0e241944b8b83b22e260b681c6970f271401889fe970b00ec0334b8385d22a82496c5390a8a22b245acb81125a14ec29f88b4925b24b42a488b89703150429c8545116d2dfe18a802496fb10f422e460986ea0dcc4d045d78bae18225bdc9a90212263a5bcc08d134d2d1e19d8b470621155623d819c8137026c04e89908017002c2aa4b77809200925bac44b0a3213e25b9c46b061d2db61c08b6c96e30a740e342818a2a0a042964b6f8876116a2f7c5ef0be5036628a852c81a7036400780d296db0b641924b6b8bee18225b4c28b0a650c1e11084e708b90bfe17f8013060d2d9e29584ed08c52d962ca821c96c708341524b618baa17d422c84e507550f5628d83d484b7146c12d4b5f8a3603ac12d4b5d888612aa5adc06506bd172e2d985ca96b3111c222802496af168c2bb4b55838612b25a9c44308c52d46103829a969f10f425043f7872a0fda5a6c29d057d2d2e167834116930c3c5a3cb1100b12d161dd8313159e039a5a1c44909552d0601b8076967f08cc06f4b1f825e2c7224ac34f0a4e1252228c451163d0b6e16e82db09f12cf630783008bc7103c06a43f38bc60fca0adc2c302b5161e2c381949677082c1134b398aba17441c84b3788861182598c2bb16620af259ac04d01112cce21d845c9663084c1524b2f81a203640518226965b11242584b2b89820222594c04906012c9e11a8aec964b0e2c2664b23888612c22c3c58706212bbe168830095a30eec073462d85a20caa314c55700b1189e1c482d10649188e2a6858a8c3b0e24044461b803e02a411481928c331584576461585a20c0a309c2310579184657780548c1f0b5c16a84f884bf01545778aec84af095c278825e8c17149c13c460786a22b42093c045024d180e31186188b37188c2cd45f78c4617da2f8c61d0c05167630e859c8b63189c30745958b6216522bec5b10af9176e2f885da8b9317c42e4457b8be215ea302c6130c15171e30985c68bf3184c2fc454d8c5a15322ffc62d0c0d17be31685fe8b5b16b42f745d18b5a17422f6c5ed0c0916862f685a08bd718442f5459f8c22167a005c629001516ce31485b289d7186c275454d8c2a13aa005c54d001514be289852e95c701b4571436980de0da203ec06900f901e60348078957b013c55e436b80de0daa1b7c06f06dd0676027819c839f01b40e741c780da071a0e4c06d0391073603681cc864b014419240f5809a03d207bc04d01ed019e025806680ef01a403b407580d201d203dc06900f503ce02680f281e30134078413b80d604ea09cc06b02710c9e028832686530144194432380a20c8a590c5110a552b2e16c8aca9577013c55d40ef809a0494077415b82b60152578c04d023a2bc257bc43506a22bda58fc44f00492c7602680ee8f07144c295432b80a20caa2e1c5ad0b8515be313856e8ee31dc429f8782963700841824b19809e09240774b1780460c123b5c9150a7e22423b0c761055e1daa58ac2950cd61a2c157867a9627015c1868b118b6e154a587c5710b7110c6218839086db01bc1b64b0d812a0222100c20101112c2e12882be86e301bc1b84b09809e022257bc05b15ee0572583c42d07212c161678b0386760c3a580c10301c118ae2ab85cc8c2f18ac30b84ea95ff00b402a477988660e422dac61d0b6917062d685c08abf14e43bc415b95ee056a039c07300ae155c2af4aed813a037a0edc069011e076c5764173855a05ca2a8c5510bb5247e2a5891e8c43188c31045d58c56175257ec207043d2bee2a2892a8b77022c2dd4173840e05ca57cc5450f5d2bde2bf85578c3a155a0b9c21d02e60a622d1c62d0b452bd6458853911652b9e2758ae70be52bb602080748b7701a401b80748b1318742dd45878b0e17b42df4313859e0eec18945658c3a15922a7c54f0b11158631385608b0b2bb42c24af38c4e16122b8c6290ae116de31385b695e3027c0774aef8ac22bb6313855295cf18b430a41cb80da072a312c54f0b0d04f6035813c82e72b9c2d1417182e205cc27c45518aa21892575c0eb04b9052609981488b1b18ac2c64ae9841608a2146c0c30519165e3168596851b0834146822895cf18b42c54ae5872a0eb230cc61909d5179e2bc85d78c46175a2d4c5e70be216a22e9c5d30bc318b42f0458f8c46163a229c01f0042114a571c17703912b861eb8adf87260eaa56ec00f00420c0256dc2a515b301b40b681c895af0f141df80b087a70b641e94ad580de0e0416c837095a72b4c4c4833913012b4e568898b067a25fa2d5c6270b552b461a7833713092b3e2de85678c22159a566c20d044d021e042808700492b2e028838106452b26028852b0a22144c1954ac789b22b161c580888a6313b427983ce844b14442984127824e089406c45e98c4e17a2561c09f01a10f4e037838106d10f361e984ef07992b060c584668beb18ac2fa4abf86c60fda55ec47b15752a5610482ab052d2a4654a8a9108e2296255dc16f0339105e20b839707e5) (ReplayFast.packedGroup 6 0x2f6628e8afa83c3078449848018a3a2bd23ecc8010a7e1f625ebcb9d0906067c26e4af98a722be25eac43f097612725e9c38501112f4602080768f0b150c3c24bcf81762ee65dc89c98a8a2722274c5fb0bfa16542ed822109d20eba5e6c5db07611406280888e97970ffc4504bb98f2614fc3b949f590de14fc47545b3837216cc0f149eb93d627d40a189ae976b0d6401e835c882f226420b888e95e32bc41e6468d930a1a32481c9030a7e14e444b49039132151448c4901920614ec29c89009207240c2a0890495f72bec29f8bb495f722042a2890491e72ee44794af595ea14fc57d48a19142248e2a185450a72228a450c8a10a7e152c49148a1917214f445049e193c228de2a28a3693c3201c29f87dc8bab03ac1e644f38bb617ea170c2e105a611821e5c4f309da0f2a10fc61f0b1a175410f84e9075911fe220851108fd1bbe05d80b90ddd181e012821b0ba70e7c27c44a1887a128451d43f793c2181a1d5c39507ee174c1d549c98a721dd21eac39f01da0f52375c0bb01721baa48dc41d1391226e44d853f0a96246a44dc8a90a7a226a5b5c53f0a8a215a250cb6b09412f265e488810a7621f25e4c53f0a92240a5d8cbb1178f14fc2a588f4976321dc29e8880924321cc29f88ec8a8f151c2a4854b1241151e2a3853d0a76227a2a3c8b70a8e228a3e9cbb10ffa14fc3e94ae185d22b825e0cbc1123f14fc48f4bc1978222725e2c2610a592f0e131863e978314f44594805900a14ec2a487de900b201429f87da977f14e42a088049007200c29d8541100d2ef60ff84de9243248429f889e97772e841d84bb98a962ede4408bb58a7221fa5d9c53911512ec62a5853d0fbd2ebe0b781ce9007201429c880291e723cc29c88f48f0b14e43c24a378a721f7a30dc09f0c35056e08a815a9387144c4e140c3818628da571c4a515c52eb60d884dc8c8702e43214af185f62bc25d1c4ef0a55000e0018194973f13d42424159855605644f84b93808a035a498c2eb16f9044e089893095a7025421b49e193c22b4a5a0c2a503b22b6a303c9e11316181c4c649e197462e7a2e5c351086a0e422d9c08b16810bc62268024806b00d41a2845705e10f760b5819c83bb070c0ee42ef9272041c4f0403386860de401982cd07ba2e4c2dc85890b66173417783e707190f761a1837900660f6c1ee82ef0b960e325d5c39507552ea60d58462974317742ca8222930b26145d18ba0974f05ec1118ba58cc6117a5d1c33f06820cec55a4ba1930a01445cf498580a2012c569898500a2012c569898d00a2012c569833713152e7e5cf835106a62aaa5cfcaa706aa2aa22a8c5510a512e762208462890f13cc27683d08907121c27684829693158406f400982f6117a001c00900062d225cdc43b08b10a1e28a82870a592ae60f08b6e955f0a3c2994aad95722ab42368aae957311bc2388ab8836705e40fc81b2973311042424b978ab216f419d830d000a015a5cac1cf04260a825c9c2cd06620c325b2c38d0c5318a42e64b2d87120c92373c6ed0dd609c43734b1b8106133a57ec2d306d104d61f88134950b02740734a6b823a03c2528c16f03910dae1c284a305c20daa2f2c6050bc9292e02680f1003202222f3c0710bcd290e28d84f8947f1454142852c94770ba42d3c43d08b1138e28d83ce89c3138427185a6946f09fc5744a2f8882118217dc51b07950bce17982fb0049179e0a685e7075d28b60078b1a8087010c03e4a2780de01b45964a1f887a116c0f0cb650bf9063e034806d031e07824fdc52d13cb01bc03684ed0961276605b864293932a14513823514b1270e042806f00d613bc21483fc8d9314e436444eb89d626d62ed83aa92c3176c275469788b6198e2fc85908c8f061c0ef463f840a087a31cc9c903aa292a0a0c43d08b504fe036813f0282050c0a289ec828304fc034806d133205044da46338c7e191c31980bb0c71191e05b80b50cc518fe317863f0172191a340c9d7131e050c4ec464387260f6c1d645e3837a0d8c53a8a1f046e29422d3c3ad0537087c090c5950bb903be0348019001a01ac2f1815280e70a6c077807300322c7407b82b70b4e0484147864c8b4f14bc1f2c69f024b14fc3714121824a04844db429b81de190c00c8b1d01ee0a6c147852e853719dc155869e847b06f414d849f02cb18142d341478bf2116209fc06900da01ac4d88a2d028e2792077c64301de1a5c33c82ad0cd903be340807307ca0adc039864300322c7403f8069047a25841ff840102ca26dc090813f148609ac077413f80d628fc51d826b027d26de034806b0d231a444d9cb9913e205144db49618a8a1a5211ec23d0d2f0aac2cdc2b30d4108f606d83e50266140c104806d00d60a6451b85a50b3607b411e4691936628ba340c5450cd90f962a2864480e7047c039413f8d220f9434b411f8a8a03be29c86a080e7006458e80f70c8601cc077815f0a5e1a7c2a586c680e7006458e80f7081e04fc07c806900d6054c05980c30242047c20884050a5e1ab435f86770d5e199c03982ed84c61a7a039c39500de01a40368afd0b26176c1d782e505d60bb43668b230dba0d8c4e1896114d606f4039464380322c7407b864302422e5c5c9464380322c744fd864300d201ac0a9815f0cf6152c34049fb93f62e5c5ca86889367279c0a389b29733)) (q (ReplayFast.packedGroup 6 0x5de0e581c702ee12aa5cac18708c52d5622184ac8017002c02c4b1396aa070c60a42f985f228ba0bac175172929ae04f8a6a9603040c5cb833b0ace2c040038001162531c60ff8183037131be0c182269447118460982f293fb03ac095496381fe27f44b180fd144531b607683d118b60f3a598c519033603b412e48079886174a135c26b1046099c3ef40e981d2097200ac06b00da2cc400a463b8e8e14e431d869f04de199a045c83f1172098c4034079811601e2558cab113c131ae29c8746956314e42a2826710451f1e2338463088a0c02134c2691562247a135c26b04e21f1a5e0cbc105450bf617e8c2498d322b421f88b290cb133c26c474390ca1d0a633c47909f131961ca83ae90cb14e429f886515f51c1e156870698c72e74220819b18b206345774c598a321212617c061036d2dd662c88b8888f111c2314a6f84262baa524c51b185d219643283d7111927161058b7483ab29244e281d514dd318629c85450e59286e0378a1a94870e6c52149459636136a177c04908c105b60b681cc821f083411440ff85de043c07f894498bf029c58e4a1b85a600924a5c94b128a043450d494b81f603f44a54c5d81e2097262dc387064924ae49587bc98b3215c155883e98af110c258816d1891315659684dc986f2cd412e480f901e30da629c84b037a22ca628c2ab037a20ea627c25d189b02ac27c492b925606f442b45d38a36174a625c46309ea089a624c1c7096102fe23184f5088a111c11680bf0049311e10782110049310e10a8217004930de42482b310412f6e15d825887c70f8c5ed4c318a360e7c10b84f89847102c4504aeb8a362baa498c0eb04ad23b627b82588e8f24c44768747100d24c639688b904e61f7a476c27112611c5e1558716908321041598814901f0abc156880e8f830abc3e0474391da308c1f583d70e8523b6476873f07c223125edcbdb10fd0f8e1f183d907c60fb438f4c2391920f6c39c4c1f947e22d23a7cc1f0a9214fc3a74c1f8e5214ec3964c19870e0d721f1c87307c61c725edc88d07b61caa5e0cc230a3a099c1514bab8e8614fc38f4ba5862a0d7255fcba50439287e58e83d092631f7c13a8704923f147460f827504da1efa3e2c2d1064d09a65588c1f0fba09a43e248f58c3e14a2470c205143d228e3118226913b15142a087aa90fb15042a2887c8ffb0bac3fe489b85d627d2431c8d90a7e218a448c7ad0a7e1ef243bc8db10d714fc4324833810610aa40cc40b01951ff617488c08f73143c4488bda8bcb179455f42f188960bc2226c44d033212123a4cc190049160e2e885828e8f22e413787508c4705fc0c48024882f14640cd844b062e1212207c31d06b1032e06588a087e70bac5e68930873b0e745ba43e789e62eaa1d5c20309b9048609083ae851b1d1c0c8c20504ca2f8209bc4f31261032e61b889b0f06032c20883e7080a2f04618876b06c628fc3b58137032214fc1cb8884832310f43e9876b026e14fc4428819083a0fca09bc6231145032e3c1820d0196064448f81910a7e0a34106841107ce04dc3a4890b17620f6c1d541918f72083406583e7051a104444e820d026e21aa065c0cb188504de09b819087cf103c2a5853d08222ec420283e7113221c43ef8bc10f5e0bac1b1843d02f611743c184170be50f9e20284110a9614f4106828d07cd0646106828b03211ee62898c4687e731241f943ab922a23841d588f48c4724543dc843d1066242c31187fc90d721dc442886b07b61c8a311c17b040a0e5c287862317b92246102862290d722441d5886a98930814287860287cf21c444c88b30e5a22041f383aa988f0a2c2964a1f82f6287a2b6c58d0ad93116028861c98870a2c1144c41875e13cc2d34bf3891a2dba302c17b17cd0eae1b182eb17560eac2ec81310c0a2fcc1524c3f835a0d6a61ec2db065530ee1758bab08bf13cc22f49b585d626d261bcc37114130e61e783d1070e109a61bc547186b2d9c619cbeb0a6530c6435853f11c10db61c1836c985f0e7427c419195b6089a064c0c9032208b2616c4f10a590a8615e82a097c302e45f04c2b86c62f52614c31d06b9309e1ca8abe984b06342334c2384e22052610c73704de219260fcab10dfa1bfc135870285471fd43e6826b0f850056035801505452ac660e8c21183d106620c84bb06c62ac2151c2a1054601b410c421b80d601b415142198432086c0124c2184e2098c137870e983f2084132872a983b099c13982710e11306e242848106470e24191414f829e04ea60cc519089a13e260bc1c90549105e2f08416867b0d3c1a4833d152d305627a829e9827111c0c08462982321c403887ae981f0af414f49b5936a169a606c39305d228ec4dac9b50bf5241e1ca8393120d302e1ca8c098176179a37cc26f0df1301e2058bb8980b249c29f88a698070bac5b04c0180ca0d720a2c14506f52ffe20488a097fb01c40a64bfb83920a7a5fcc0b70e092fde2a287a310f221ec40a817b091608141338ab897eb098429948f991f214fc43c4bf383762d3a14dc29b07612fc605d84e916f92fbe2a2887097db02e45e6cbcd0bf52fae0d584de8a1b0814286854c97d3080c26f4be7840a08725d4cba90a592f9628c825c97c712cc26c4be18536190a5efc20301112f76102826304392f6e102826302f60872020c04100f9) (ReplayFast.packedGroup 6 0x10fc0ebc3970a19050e03f8163001a0064067814303ae28fc58e41d780a6075c088894a8287003400c80cf03ae050c3278645147e2c7432082bd055e086a0a1c069003201ac0a181190212045c34089ef050a2c720ebc06900d618bc31e8a3f0c6a0af431b82af0d2104fe036813f13da075c4ed421b80d226cc4f889df03af040c31741d3810a01b403585110a26279426781d314be294c52c8a65146a0a54235868283a7021426781d30db21ae420e86b083a701bc036818f13d2074c0f78a5a83a701ac235849b14660fc435d41c18cfe06f435d418f831e11b42358a4e831f29f42378a5481ab1aac06a81c1031e074c0d68b9c83a70af45ce81ab0316075c33b86670d3e18c4371418f83a60adc06a81c1031e1c3404284cf0832121423f41d381aa07040c7806d00d60af426382a709e213d45d4418f80da01ac0e9818f172a06c427a84ed054a086a0e9c01b033a1c3403681ad0362074c56084270cee1b7432d86890dae01cc15b81bd0d3e0aac52b8a1d046a29320e9c46309ea13b40e9821b8a5a0adc00d819d0cee1a7c33386890dae098c1558a5683a701b403582bd054d070615e80d50e1a01b40e984b70cee1b7434f821b0d120aac0e08958898f106436b44b781aa074c25b81d708321a6225bc0d503a61c3404281d7099e106426d84b6883303543868085099e006c0ce89870ce6106225bc085099e1b4c36c86710da212dc1578972890b035438689410ce61b4420cc46f1285075e2208511090a2e740d0852c83a70f9420c84c70a7e19e40eb81d30cb9075e155870d0dbe01a403681bd152a26ec53385a503ae163c5238bdd031619a2263c419043619ac00d8ac10cbe098c263852d0d161444157819d14ae1a0a20cc21b0cf619b40e9870d0d36194c0de8419098f06bc5b344198d360214036852d0d42144415986b30d31074e034806d0c8d03560e986ab01aa0f921fec4f1173d035629980d50a5627945918bac83bf265422b89a082b30ffc4e140d5810a14ac28980d50caa054e1ff842881ab0064295851301ee006c288819d13ca131c035806d09e20af415384ef00de01a41fe8533036206bc147828b03be0354204815313e61a9c0ac83630d6e122435e41598d96122436d415380360674037806d0d721a0c33886a90da2178c32c40d580de13bc03583fd13ca01b427882bd054e144426380690032106463b840d01aa054c31986490d0619c4361869902b2192a324c6490d9e122437046498c9214fc34e464980d201ac0a98489097227ac3244419898e1062355ca3f07c9106636384190d4f1a9c24486aa883301bc36686e10d8a1b6c20c86bc8d9b122429d86ce8d8f1b4c29d86d88d67133c25d8a7883a7074c359894703a61b342468a3f0d8d1b3651f86cc928f28fc36b41d38d66074c339894308de1b6429f86989287006c0ce808500da01ac4a789471286133c4a684f5057a25441538b149287006c0ce895708d614ac36b42ed8cee0bb4333467389da13c400d819d00da01ac15e82a7128225344a18672929b01bc03684b092871b4436f868508de0acc4a8494180e6006c0ce808500da126426789411286253423786710db20acc341494d929e126c4ab494392b2126c4b9494180360674037896b128625544f482370ce11ace59083e48cab02143c1842a8ca3314432e4631855e098c4af442780da01ac5b1431386262c3c09a41d392d2074c51386dd00de25f4366842708120d7435686b30d460b9c4ba41d38a2214b4036895b00d20a3c32a81a5034219444ae81df129a074c318465580da256c0f689528ca30064142828f163a2504036895b00d206940d0895d03be25340e9865101ba1e0c32a4969803632144a48c87050a06744a981f3057a25a24a4c6cd091a1b1e1ae86a28d67007400686ad060a0d8c20086be884f1b8c3668085003a003436386b3084e100c20086ad060a1abc17589748d6701ac4a4806f1306275c20d86bf0d660e6c1fe4c878a5a021400d89e50a2a133c0ce8987930e11b44a94c858dae14cc36c82850d320af433882af12d12c8e0428b21099d11fe386806d12b601bc4be898709361b7423f86d08e1b01b40378b228b4f0bac2d346fd8a721fa20afc15f17711ba637e870d01761ba2641c539111d32060b4819498ff139c10e4c7d8ea214fc3954c7b8a722312573cae708b12f0621d850c96cb0dd45b242a397820a8c416826310fd27f614189fc8b5f1dfc05c875c8593018c1ae41b38b1616bc5ee81b305911f763b980bb0fb92cee29f8912956700fc03e47238a8a1c8a403c807004901e61ff840b027500de01b8078954b0acc1048296954709f459d4a63897e2d0a52bca7f08de295a530c5390e5923b627788ec889b145c22683210049211645688450566207252ec2e708b127ce4f48a61154611c455949e993d229742358a6293d311bc2368aa4828726a44f4814313e531e6016805693af260c1f8897c92670e0c57e429984120a62082c9d7020624ca07dc0fb020a267206ac03901a931de048816698eb0e0416c832a98e702ec31f4c1581d604b258bc049162e064a560c28b03161206616822685af0a2416b444b988e009405e82288643112c190848485af062c6098ac108c608ac16b8047017a0092224c4490901286e26084ac8b53012450d43f58b520fd25cbc2cf0619))) (q (q (ReplayFast.packedGroup 6 0x26b400580910096048c30e89a286af265c0efc1f5135d04fe0d4899d135a077c09f89a283bf012c048800b0112269c1c489af09a60e1c4d581a709ba26a4293834f085e0e442e685f1092e11540d181df05a20d5c01e8303080e233224ac00b08de11b44d1861d135d11e6041807f08f224bc317864688f311ec4d189ad005a0d0402c85530c8e02544c989a70ac216dc0168469092a268c5a38b03076a001c0f781f1133e26bc23a84790b0a263c081861301bd161612880f70152313224ac0951326269c01689ad06a601642ae85d103da265c23d89af135a134c2e589a887ab161402c40e3812624bc04a899303da265c081802d01060f544d180e3033a08c402a855303de15844cf80e5049a094c1da8c3c87ab02544c98093125e040c4d3808306762c041dd8c79076a26ac2ae85d103e226bc59284d1160e10a2071c093125e02544c980230206020c192832b065a0ed463c85530ac207bc28680e481b70ed41dd8494815b007c05680db09f2174c28b819c81b70264010801f01b601ac1da804f08ea067411882430c8226744cc864501c6159c2ac849b07aa2b1459282030c8f07944cd449b80d60e241928089065a018c24d4645931e042c4d44641849a05bc14e81cf094a290c2e9813c8c7b16dc2b0863704620944121898f133a041c0724637957a2aec4d1846908fe0c4231ac11700b5054e0a9842a8c6726740d089948c630cec2cd80028c5f012c04980888c5708c41218251131e03ec576462986820c3c588805a8c1f183c5bb416b809e2bfc02a8995004e05ac01780250c1e26822f1c30f0b3711bc4d6458f81222de449784850b0f00b402c4543805a2d2a24ac0f7131d04fe09f89a6861b0ee44d4413f9352048e09f89a1059a048a09fc00b0122012c09182cf134a2f4c09182cf134a12144d7846b061a0c441db813f13550c360f5899b03622674269846b0b7e17b424a4123890a048c4d781eb08d62dcc269899b0b7e06c42f684951339048e04884850a860c341da83b9076e263c4d581230716292a2a1c00b0122012c04485890b9a12141c589ab076e10bc277899b035a26540d3899708de07cc0b485870a1b184c4cf44ef89ae0e42263cc3d134512de5a68990896b002c4d6449b80b624ba244c391085e26a2242c337135111fe19f89a8866b0cd44bc833b15390cd619783351311112602f835e8833089c574804501a10a5614a841904e609bc43744198f9609d43f743f98a861c8a1eec84510aa0aac41c43c3906e22a41558852877f0efc40d82b310850efe15782ad10150eb642282af055a20321bec3bf078605c21bcc1bf0e2e1cb21bbc3dd037106fe0df871086e7203c5ba42b78fba21fa153c1b70e7d0a9615282a70eaa02e43a942a7816a02dc3ca42a58dee1b9405d86f0852b1cec38082710e350a3e3048a0484c7098c5058377134d098e1bc83731349086e314821a847b10d419b8390846b011c06b421b86e60e3a0e9c351072218ac02b41c1897e11220dfc7070e1106de3778bf90ebd06ce0bd87ae831f20bc42882ab110105ce3f4853f0f91056629f871882870d14553413f86fa0fe44994125833606da07ec0fd0ca5043603880bb029904161c983d9075903f6322869b0d2a1a3c33d81bd00de01a4036806b00e226f44d8836302661a12077c18b173903562a186c8819f003400d80148017047c005401583fe064a005c00b010a007456483e48017002c00a8a3f04fa082c067818b044d033e07786d701aa014c4a440158016109c00a8b690d11005600580ef01aa014c00a869f019e1a6200ac0ef001603540298015024a033e21382b700360674042806f00da01ac14581b5019e060c0b9852d0a2627940ac842b099e27cc0c78a9107e2070432b40158016109c15b80ef0036067406a80530dae19c414582ab036a00540c18659037a27ec36840ef80160f941458224819f033c2cd866c819f074c1558678802b01a403689bb005201bc0368a75169629ca005c0d507ca002c51f80ef051e041400a807f02c60af40068019019e2c74035813f028606cc07e810d142d06ce31e82af0c69050e0358a19136e03f4317413f80d604fc0f789e6820b006451f80ef051e2c740058053002a18dc330807f0032003403580cf02c6191405a810513c503be51f81b3044a28fc15e81430016014c042800d00da006c035819d036e06d40df80ef03fe064c38684cf031e05cc0e986510d15074e15682af0cd505ce51e846f146103be51f814300a6006c0ce81b502f206fc15e800b010a01bc03684cd095e03bc34386750dc219941318172837f14fc36c40ef891203bc334868b0dbe1b3c103843f096a061c11e865c81df01b403584b9147207bc520400b81de0a3c0058a3f03671a840a1867b0576021400d80730cda14b415985110a2605640ce842b0d26246c34a400b8a7e03bc1478143001619a20a1c06d00d6036415e8c2d054d002e14782bb147e1a2c037806900da01cc33c82ab04c62a0453f8a2114d227041a082cf013a00a40df800a81df050c00ac0ef010a0074006801b02aa1e0c51f82bd002a14cc29582610a2227940ac819d099e10ac0e9823503661a4c34a86a104361a6211ac085085619f433f868b0d06086e20e8aac836706cc15582ad0cf106ce00d819d00a614fc33c86690dbe1ad436086d90366) (ReplayFast.packedGroup 6 0x266056899f015e263c1248098815f154c056899f0ac2020c04c82310496090407283b50772131a056c243157602ae0f289988103266c05485590b3e014c040807f000a098408c852706ee08c430582c1133e0944129824d025614b439b81b9032e183c1af40a98b0e26540d0899d0232016a053c005076a0ee44c7825101ed026655d827680af06741958231076a2a1200bc47708fa13e2002c01f000a02b44d780af033a005c4c780a90156066200bc019002e029c05689af003e0014057819d098a02244d684bf08d2015c4d180990162037c073892f0682038406e810702060c444ce89930b8206842ae858f1329038618680e081cf02440d481a700c601844c9899b134e03ec26b83390e69037e18680e68163007c00280af033a26b42348057134615ac2e089a706720c3418840af842e08c405689af00ae268c0538005013202c44cd81e503d226644cf84a504a2094c12184f9131e2674057899101be24bc0488993135a03ec24940df820e037c2b38559026b11fc02d40b1833e06940d38995125e001c4d340ad80ae268c002801f096607dc0f5899f133602b44d282cf01620944121898f133a069c49789ad020e11ac31440b1934606740cf8469059626544978543135902b60fb899f057a029c0f88999095207ac4cd81f7133e0014118821704a2094c12184f9131e26740578991033e069c4ca892f005a041c12f4057814e001402b89a5016226bc0fb80ad133d02c6010801f0aaa11ec2518217026902b615e8057134a0e0405381f1133212a4002821704a6174c0cd8c3c80af001404c81750462085c0e7899f04a2090c02b898f133a02b44d781f103d626644cd8b8b132a069c4978107005a184406f40ad931e008423d8391073e02b405841cf842e029c002802103ee07bc4d7899908f6129409ac5d30721015e14981750462001404c82510486263c02b892f0122264c07d80df0ac615c40e78389070e26bc4d581f1026a266414e8990839f001401080170032022426e8063135e11ec1924057934e05d40028251131e08c404c8243133a041c06f85670ab2043c129821706c2008400b8057135e11ec1c8849b15ae0e7c1e74057814e003c00f84b303e22d744cc81c300ae064c218417586c2029c002801f033a15545a140a7800a026400b8019014e26bc0fb81f103d6267c4cc899b175e294414e829303b226444ca81fd034e26b4044892f005a269c1a982cd00b2268c2a98387070215bc4d581351349054e0ba80e6814f001404c801f02a60e241c58385134e268c4d589a5039e06741188485014e263c1dd8ad102eb2b3c5cb40a7803e00140e7819d014e02ac12a8251133e05d413b41cf82a60e244d18385134a0b3c1c589ab134e001404c8021001e005c00c8469135a0ce418785b90ae2073c1498219026a06640578990839f054c2348385134a0e2c4d583891346001404c801f039e26640f7899f057e2c2c1188b45131d054e00280170032007c0448153039e26640f2899b040211e41ab4201840613220a9c019002e0014010800f0432054c267819988ea319a0a9c0210526001404c80ab074602bc1cf898f06e226444d284cf08d211ec4d18313085626aa002c0170032007c4cb81f503ce07b44d7899b1332066400281c90402132a002c99703da26640f9899f04f20a740108019002e003c10c819903ea26bc00f84a5000a26ac0a9839f0c0e0f1c0584005932e07b44cc81f5135e129c4d2849903e6267c13c829d13220a4c0f3899b00320664317892f002e2c344c989a70132008421983f1026a15cc2ba85570b8616b41b2841f000a0b3c1da89a3064626a4196838c84f3265c0f982bb133d06664cb81f3133e0aec0fa89af070a26941c489a3059e0e2c4d589a703da26640f9899f01320a4c14e8991026a15cc2c484850bc5056e0fa8199132d001e016899d135a002c1a982b500b22c242a98095040616dc2b08993022a056c4c7809d000e1684266415b933a264c08a815b133e0b0c57b89a884ef07bc4cc415b84a20af204ec99d167e143406f406d83de266403685530b6e001c000809d03e607a44cb899b034e24bc2d0819f157606944ca89ad133a0ad41188b09027e02544c9413f8ab2167c2a985ab02060b0c0ad8279027e09da2d0c46908f62c0c4d1405789aa015a2c2c02d06ad15a627789ac882b02444c989a9086a156c4cd83890096105421b8569135a002c03180888ad315a45b6847b0aef079c4cb4569871226940f3899708f60c9416889a106fe18241a188bc8ab70e2425a862e871b045c02b42cb834e120a01ac9ad0ab60b6416889a105960dfc13189a7068a02444c989a9086a0e342e685b5006a26540d6899b09ae137c45f455b870e316c2ad899708f626bc4d6800b09bb07ac26e455b935a0e1c00581e709bb18bc4cd44d586a226a225ec01300cd124e0488993058a2bb42b485a10c1626a2218c02d1329106e0d2899c87230e24195438f83e226bc0f2899b08f2038a1c1cac51355000e1a0846f00050d5e0cf8994859b00b41a980590aba17442ad85ed0aa616c42db82b5135e134c2358b7307220e3c2498b47160a0b344d2837b070617144d585ff083612f40f88b4e856b00b41a980590aba17441c589ab09aa10c209fc14b0aee168c5a885390569048e0f4899e812304fc4d489a706ae)) (q (ReplayFast.packedGroup 6 0x2774088893c805b04240808934802f0cd41a38980800f02840a7400581fe042c08c8112800706fc1bc82af05661c4a000c007131e000c4cb80530002267c0f482330836266a000c003132e001c4c78035125e015c4c9810300020014027819f132a00b41c780551332154c2b08017034a026c04e404f806a015c0274053800e263c01a892f00ae264c081800500b2266c0f281e900a626644cf89a3135a0d0402d80170aa618644c840598006265c003898f000201644cc838f06ad016602c899f0006265c003898f006a24bc02b89930206001400b89910b0a097a02cc9a70006265c003898f006a24bc02b8993020607dc2c289af00aa154c0368b48802f0a7409c84050279000e0f981ed133e26640018991053a0aea001c007131e000c4ce89a7006a24bc02b899302062c9c2b38559002d000e0f9899f057a26b4003898f006a24bc02b89930206000402c899515fe154c579856103e6267c0418231048e08fc0728c8100060ed423484c680b3079c0d5899a80af000404a899b03d2267c0f2899903d626bc0f38997006a24bc02989a300ae154c31e80a71351015e0008b79006a24bc04a899b00a6268c19d81e7132e001c4c7805b0b1e041c319405383d2267c0f2899903d626bc0f38997000e263c000808300fe00d4497800508f62af4121824d04a6267461e8107076a05ac31e8552809f025c0004027841a08b200bc4d500b5001e0008035125e005c04a8993000e045c4d44007809e2bcc0008017134e009c01a892f00a608c428d8007132e07f40f680571332084c0fa89af15c613e431883c11345015e13c800780a6000400b8035125e066c003405380ae014c4cb4057809e17a40008017012a264c4d38027076a00d4497805713460f144d489ab08420af457b82b1133d015e02785b7134e009c1da8035125e0cec2cd831080a7001458e8001006a005c04a81a5025d013e2a98001002e02544c989a7006a24bc4d483510c69005e4cd8577002e268c01a892f009e00044d6834100a602044d44053800a066c58e4017806a24bc002804f163a093c013851b0002020c1e082db1352005c192832d0151013e4cd802701d6013c4d183c1079205c42aa8056809f03e401a892f009e154c09a404f8b6e009c075899b076a00d449781eb03ca26bc31b8998804f269c00280f701e2000401a80271336025409781a5048a021a013c035125e26a41a8800501e203e4000808303f2025c0b0805b0aba17442b4842f00a5000601380010aed01361fd813a8003269c027802703f200d449789ad00160d4c0448059015e268c0f589af01560e2c1c2819d13562694118800101c2263a000c3bb02a62e5c00085c10aba013202cc9ad004e01644d1847b00ad01662348035125e0d4c01384d703d626bc1c583851356269458285890b8217342ae84ef0ef2016c216899301f2059a013c0271335013619d8058804f009c4d6402f86a210bc59c8058804f00d4497800b004e11a40178027001611b423789af188a268a013c027009a013c4c78997012202643378237057a267a04cc027006a24bc02889a3068202440278997046228fc36a8099132a06ac4ce85271351024601a892f004e01444d18341009e265c02683fd012208c428c825d0356265404ccc81005a0f52048c027057a013c043c99703e6267a013c091135e009c0fa8996804f026404889af00162c2401389a301b60d5a013c005070e0c7c4d580ad004e056c04340ad806a24bc05689a68133002c01a892f016200be4cb8099033e265406d89a3005e269a06dc035125e0b344d340b183be02460058035125e269c0448389070a268c4d28b050b7e18945a5802d132a067c4cb8035125e07cc2868002806b00d44cd81ad132a069c4cb8169012626b400580911326012c002862f03ea07cc0f689a7135e267c4cc855b01be0e2c24a89a3134a26ac19c82cf08660c3c2de85bf0bd618940ca823101b6107c1f884b6806b269c4d6800b0122264c02581e7132e06a44ce82c5006a263c07d80b1134607ac07180e7135e10cc0308382816326b426b8091132602c40ae857f0b0215942a781e503d207ec0f58999133e07444d7816f157a2dc4315899081cf079c4cb81a90122264c01a898f01f6267416289ad0016012c19c81eb135e038c21989ab158a018c38c40e3867205742c184ee806b079c4cb8005006a2c74070c251024500d6048899303ce265c0d4899d058a068c4ca89ad09ae03e403289a9069e149c01a89a3047a17342e7859d0be2153c13d849702f607ea01ac0351356105402b40df870a18ba058c091132610d44d440af815e266a055c16f015502be1c4805783d626ba017c02f1356067c4ca802d00ae0e244d789ad015b0d4c26980590aba1744244402f870e00bc02bc4b5013100be4d48351070e013c4cd802f06560f141be898f16f6016c2a9856100ae26440358089015302044d6402f85a2268401782d9134a26a41a8821b09ae26b204cc0071611014e21489aa800f02544c98007022a106a003c19f132a02540298005000e2aec0d2899901c62c7c4c74007935a269c0d2819f132a02644c78251133e07dc00389ae8133269c1a9819f132a016c2a98561012a264c0d2899d046200b40718aed1332264409f816f133e07f45b84081815200144cd8081133a026407c8b1916f5) (ReplayFast.packedGroup 6 0x23e107808e80eb004c03a4095946e09d407b8b9d02f228bc17182f90a3a09fc1338521012a2bea07bc26b01ed041620388a0807700ec0c940f797b228dc08280f70342017c141823d040a099c29c877d03c21e3a0d0c105047a05ec0d042838a721da2082c28304ce03dc08285210176151429c8bbb11520bac43841058176099c63985930bb6041413a8521040a099c29c829b05c6115c207890c850703dc141805f0a4202ec29c883710760fcc415428380be14e43cf817b106d03de206851d15f614745dc827f0a3a2784133820518e602ec2c985db020a03dc1718521053503de13a80f70b760d6c18e8545190509fe02f827b8a8a09e629c882281ef0dfc20180f684a701c41294275845a09d4247892c84ef04c40a5427597021364261826484a702dc000409593c202545dc424388822e641688c1a836f0e7c129405f80be2e020c0c18d0302009207bcad506b1017e5de805f01ee03fe0c58aa281ef017c49180f709be080c26c800b00b2008407f8277072209e417b8b910486101c20580d30a72151413a81b7110109e661f846684ef0e7c12f80ed09c6109443242438486092207fc20301fe022213ac00104e7151460889c881ef03dc135c40712450996005824d846e137a07bc92300be03dc1264251840608ca07bca2f01ee0bd4220840904a1097e2218c3084ab0e4426c42538a3631b2128c4611652118a126c5390a8a0932127c445029d0936456848f10cd07d624881f4848f1514245824680bf017c125c545176500de021803706bd09266008b5b0c5a0e2426c405f8a8a122c02f82478a7222b2122c20b0832114c61841dd83fe07720fac53903e908fe1c48c0083eb2344247892482ef05dc25740f1897e1362066c20b048a03c404f822881830334060406395a6137a02fc0631702017c0cd831d0496002c164808880bf017c031c5450a72092202fc51d047e27842a2805f04c22e044918bbd03ea018c203853911021cb444788a90f5e1dd4070817b1742069a031c5451702248c5de819b03ea14640e084070a722204396888f048e2064425405f9702066c12584170a32002c02f82370249017e02f806303f230da125c4c30636120a0fac00b0506019460081250636080c0fa8b35025908fe0cd8519041609f411f8bda8493219c24888a880b70a0c02d4247840e09cc5f042438506019460a816100160224120c3191801085e0b080888183030401240e9842e03a211fcacd031200d4109800b0a32066c12e8111039e08d416d8c58847b14e43c440558312015211dc22d10ed059e2118166845b14e42a2886683330814054409d931a041c515408f813a08b203dc08f00f501fe0ab807e8097012c0cc406b809601aa0bac04b02e905c60258170818b012c0624139809604e2080c04b020108de0258bde846b012c17840a78096029a040c04b010108ce0258b2a8457012c2d4421b8096181a10cc04b0899080602582d683fb012c22540598096016205fc04b017d07ee0258c4683f3012c62141f78096188a0fac04b161907c60258ac68113012c0444025809600920f7c5d7075d07b6175872e83d70e4c285843b09d5079e60188f483cb09cc133870a83bf230c3fe88ce83b3012c22841d1817a073e02588a2837f0fb405b8056828f17dc2bc405183162d4a025c98500a2012c0a3835d0d49051e29f804b028d069e05b81048137026c3f982e50fd9068629c875682870ccc0a1417d95422aac1978ab480d701ac0be802c833b109c15d41998a360f4424384f702e10656396888110e222a44598775016e0fca0c2c2b3108d05c65248806818b01bc0b880c482fb13e40bac3a3074200920b8c2df138905be2a2854110d905ae29f8910814b02945c9413f972608d4232412b827e04ac3b6414f829e14c20b4c03d0609059e1cd83ce82cb09f4574405785d62f3402b40b1872e04cc058415d870a2bf20adc48d087629720a9caaf0e3905460db82a70f0202d43fb414f98b6121a0a4c133072a0fd414c414780a20d74346413f82561d8209cc17d030a0092095c12b02721dd209ecadd046904e61598762826b04d42d780b7016a1fd209ac73d0dda02ec381412f8f062282095c2ad05561da2091c6e702461d7413a875a82471b9c139826f0ee5046e1df83c2822f145c1904113842e313a088c00f0c35040e60e891e82031874255404d8142054402640ff89860c6c5eb4017802e0cd419f8337066225da00bc01701fe0d2c1a1897e81ff2a5c1a88974802f005c54c406d89da13d403640e78876122c1ec80e715bd03ee1af862d06b903de6318a2e81cf051c2ec40e585c628ba071c2eb072602dc2f34017802e2a9a045c26b0115031613f844b018a2ba2070c88101761dd206fc0dd047501fe06e807e81b704cc0ab82ab02922d5c14c40b186c6179424e40af82f617d42c68c7f08b502b605a80b90edd02ae1038abe8153122c55c40a789c60bec0768b7e813b004400f80d081371f9404cc7e105d61f8a04bc08d00f5025605d8bba81230bac6204087893e059414b4081841627143a4407f816a099408d856d0c7d01b616d832680b7066c4988a6f057501665118c1316b20bcc612405785d6116202ac20b04fe03141154053841609fc5af403b808a00ec095404f841609fc575403583062a8a016c0a1027500164b18005005a)))) (q (q (q (ReplayFast.packedGroup 6 0xffc0e7827500fa0ae4085811115f60ba454741118922123402389c711ca1eec038878a821708ec0e580930216044413b82e907ce240a0e7c0050582101c13a81cf03c301940f041cf8582101c10880f103ce0bfc0e7823a83cf024460241cf81220dcc002827500fa0b0420382b9008e2a3c4e3800b039e008c0e68a71031f24ac08ccbb90a7e1eb4038886e82230dcc1f4810b831e210415682af1011041e11288b481fb001455788a081e714fc42f407385ca0ba4471404785ce0ba446e4005823200145668189008d001629981e7000a31f463080058232001407e818b000a046445a80fd057201cc0798107000a046445a80fd00e603c426f84d9035a03de26080fa80e7001408c82c1116a03f40c482b900e603dc083c09106e6041c084c1ad09bd03de0c4817f01ee137c2048305035103f607e8449040103ce08880f2820f041c085810880e701140398111052203ca10cc42b086d024e08d821906e500e60ff85b2800b001401c809309be084629988b48293152429f88d8808f0834141810e800b0014106810f159a062408c8282800b00140c18c7105850016023822909e214b40238229045e062410884f109ee062c0bf811905560bfc15386150806024450f82c506e600140a442c584222c72023c119008e062c07e8466808f046411380470a660aae147823a84ef10ec22c815b05d209dc41382ab10d10b0e24088b48233101c1604107944a25bc0838a828217042c08c893e858314cc4504177965a2db40bb40f78042113c0688229021e13c462482d901ed0afe09d82a084af067c12b40e3922623ac493890501c61e4a0fdc08906360d720a4c6ed03f61d14387873d02921c5215ac94d02e1019e10481bd0976021a01ccb8500ce00e411741b7804206da129c2530eed0ace2228b2c84a72304461873704a61ec214bc3f715de0a3e159829706aa0d241a789768203110c080426384c60a3c50142b3852e0acc1a5834313150ace4bd8351153d04564c68115013a29ac5224297852e0acc1a2834713190ace4c4834d156900b60168c168563286c1b441fb8e821d1420e8750818307ec06042a786060b4c010844f0962071c068810e853f12b4257806f03b10a5e5508a9d06a625e2023c0470605027604e8a8884db2a844c683471569089e010801301a10806597822e805700ac014800081830304114416785d22f3451d4045844e08a40228ac2828b0ba422f8ae081fb0a5c11740e58a3603ac0b3409184f6200404880d58a3a2ffa048c5451246035407280cd08160ffc203809501fa080404840e58a8a248c0ca83ff019a140c04a851d028a09ac29c8afb01161f7c4818273177221c41028c73072a0d8c2c8858b0b8e15341bd80e518d1051628e8539011609b2048c5390a3a2bec45489c910e2240c2d382eb072a0d8c2f985fb012217842e48145184d0a7620487ca80eb01d41bf40fd884e03f2100c201031613d4231427987be303206ac54514c209ac06a426d8a7214744f0824b11c21eba06ac0d507da2f620f3cbbd116902b637580ad0e39040e26f84d904060e1404440d58a8a09e45c0854501aa040c0f3818b08ce0b8c5de829d012a09b429c89c90812304402189d484db140c28e88f30f0a0fe405b826d0aa20ec214ecbbd05fa103403e80950a7209cc4ea40d583ce040c0c5846309ea102c06a80be83cf092c14f80950a8a140c14e81e71246102429c8870853f09ac5ec429d84da2982148c4f101ee0c540fd40bf819202fa0e8c20d03a1093e220824e820714741488103012a2a2214bc047165d0a4e14983ed07d21c62149c71d07de2162141c0d101420a820b4c047060901ae03580cd977a2e02035c0ef02d201ac105851904fa066c12c825d033a033415d416982d2248c2038283081208b404a82ff0a3a2bec12583e917050a0e032835f18020c5c141840906090a0e144827583122e3a0b4c92304d6102413a8923081209ac04a8169046b08d41164275812a147413a85390a8a2bec1258af5111e21c41c989b484ff137c261823684ef0ba4173884e846b14742a2853915f6092c13d872d10e20fa4281826d03cd05a618e8359081205a2035c20b0a3209f40cd825900d62b3415d406b84fa14640cd820b04b2067413e8ae902fe082c28c819b04b203a402a80c3046a01ac60b82ba819b2b3406681fd8416146413e819b04ba03b41ce81f6839f0a240fd81fd003e073a107c06516b62e9418241d1851207440874169945a30a428b831d041e05a2084ca210212257a13ac51d04cf15141f140958a3a025445a423d83fe136a10cc48b0395083e16a8a1e83c30d741af8317060902565de809483970eb41ee41a9835a0d7a04ac1950129069e005818b017d025613a809512461364432838918022c6c1c58163086d068658d83aa812b02540cac40b1245064e62987ae81ef13dc1088a1e812b0254077851d17721514491809504ea017c28e819301ee1024144840703420f8c29c872d182221c4454820d1102065405b82eb02f20ec404785dd182e15f413b41938a4209d449181cb012a017c2918539109622a441187af1166082421e81bd0326069c2068037182226fa0d3c72d00be208c281888114da068444781a7072625820d0c00b063a30a42078bb5081206a4516821883270a2453640f7857a08345668ad9053d) (ReplayFast.packedGroup 6 0x14c0024021804e00140228051004201a4122402180a2023c0138005008a008402a8189007d014602280270a5e0412022c027000a0a0404780b3008a009c0028035009e041402a818b031205b460280790126014444d8afa80a302cc03c88b515660144124822706dd024e45a8a2d0492034203ccc0500f22bec049890703dd024e01c8af5120627d41b18bd512562d3a03ccc0513ea0b9c43b4047808e077a028caf5120627d41b189cd031e29ea022c027000a28fc04e88b5049202740138005006a014403c808f00aa22d40c4817f017e082c113804506be068c049409d804e001451f8027000a013c01a805100f205dc17f807310ed024e12e84ed038e0ac46244079804e0014035ca3f0209013e02780350005013e027806981fe000a027c0271702013c03580050a32066c0e0404f804e000c105804f00d22b34087817f00f200b42018003004e01a40878acd0416013c56d8079026202cc0bc805f012501e61058acd021e2b6c05080790195024e28e8bb9049614e457a82730282051c0a5406981aa09ac027800300d2030c0b280b30126010e29c85450085024e02f809280d3000c034804f00be014c28e8bb9049614e42a28afb18d221c40df872c8127147412585390a8a2bec634805710e1021e57d8af504f2223a034c0690006017c02a8179124614741ff8267010d01a6001805f009e01544918b81031204441ff806880a70aec0294069845a01a428e85390a8a240c57a836310e101a628e85390496151457d8af503261282027c51d17fe013a01fc03f01a1013e13580270006015404980bd009e017c1058b810a3a01a43a18195008a042417f8aa104da02740e74069804e000c02a8093017a01a40878b81018f137c0bf81ad035205a4516822b089e03dc25540bd831205fc105851b056a097412c844f01da06740fb4069970201540bf8189017e013c001805f004e147404784df035a06a4034408f82ca000a01fc20b007d01a63a1826d15122a8408a81ce809f03540018021004e01a40638ae88043014c027819d0042074415d406980aa06245c0802700d202f4049808f084e074406d84c1019208ca06dc1d909560d9c04480c9846e30ba047cb8100aa05fc0c480bf01b6023c06480730459036e03480bd00aa06245c4829e811f0e4463a811880d301540c4817f1702009c087808f017e03240bb810900d1032603281e6817f28b4182822b0231024e02a8b81033e137a047c4d91701021e29c851d049615144818afb00ef30ec4384069802e08b202acaa30005013e02a820b00a6013c0ce819703b205c2033cbe90465013644783d91101010e39683ed110100fe07682bb04b5009e13e8003807e001414580270006062c5a9809106e6118c27a8439182603bc23382b9039a013411784090086019c29f87bd0f2624ac47580711375019e04883730f5a22ac45888211172019c424404d831602fc06481a700d205f432d403f977a0842001c04d004e001414583730a8a0014013804d05160dcc08d8211045e024420580f10126072c29c843b02560a24001807710e206fc01f4077881208ba026c087009a08bc047840b000a0a2414587510f2620fc013885700ee036c05b803e811f14fc02640878a8a01361088bbd045e0134205808e809b0014145804d114e1eb441080271092082410888b1087a06f45f18086811f0134002828b0ee6229c01388491042084411780f1115610ec03b82091172142409982990b4a180c1ca803e809b08bc0138211000a0a241458261081614e445488230eea212c04880f1115a01342d28299026601de1ff8902809b122c41185030e5a188429483ed007f101c57d4027800a0a2c611804d0306009c10881ff03c600fc0e18225045e10244a28076809b0134002828b184501360028289011e0144026408f841a0784100801f02ae023a026c005051604141088005009a2fac013404d842201340028289044e08bc20484df036205a41af404d800a0a2c114820d042212cc1128289045e102417f804d004e05e40d781ab008207d41298c05002e0c2462a82db09f600e4246812c841f1514149404d845e0ffc2048005051608a41128289041a083c0598227009a2cb413a8235180a2bec48180390ffa2b942ec85f91736123443b4235800a0a241178225081207d611681f5046909d61e68742844b00141458c2304222ef4112422989b20842112c22f080e0834112800505120804114422f800a0a2c4504229841a023c0f0422581e20846002828b1169070e10681c3181d083e62f82a0809b0134150420195b2303a0abc401057d038e3a887930f7a22e40ab80e283c30af45fd411183c204420f3c1e706b507b65c684d882ef2db40bb80230231079e63a83910712008c16e8c4910c9073e39881ed0e6505f631c8a768287218c29d854910cd0016002840b058104b621d84730bde116a08cc44f189101860308161025903f608c89ce807322ac29f8928800b03f401c8427000a0744010820d00f20a8203ec53910d501ce03e833d00e62a7c19b8a9a80fb05f40a18a9d06722a62039c34306622aa201cc07d03061204450840900fa060c01c88b4808f011c03988f680fb14cc03e818b189501f61608409000a09d416084070422073c03e8111841e092203ec07d0217092c602407d84760014160840705fe)) (q (ReplayFast.packedGroup 6 0xc449d40678352137a032c00313c1018600481e518410176464853f10b501661db83bb1455015e29f871080ab1d9c3ce8bfd1051014e037810280a302345e8404f84aa0d6a025c00904d101060bd8b3280772e8c1d940258276305a007c329064e020c25e4009801e0024143811f07c9003e00180670013000c60f8bbd00820024028800f04c2016c03081b70816021c0758409004e00ec02a802480130104130804b001201941248125040607ea004c0510096003c00480a7081607b4204805300be14e40478545045a09cc447830b13a1002600780090495012e5c0800e80830204007c26100e201ac00780a91739003e035807100a2013c03e81a11826010402c800f00ad01060388c1300d6014451f8c23080e10240208055036e009620380eb027e27f402e802500960b44230406b80e2098403580a701820162035c04f00a201ac51f806d0492102c204804080db01c4027806b00a228fc20489e1017e01b46118afb00a622440508877058e27d45dc8039056e0312050c89110ee0e4c4fa8bb905ca3022020c2950142098409180d3026a0102027c261009d01c60048a3f1809010603880010b7601ec02081b8818b0c2c03882e5000204f44e540c18a32066c220811280fb304c221807d18262d4c12f8c5704562cda054c18d0336045c0fc8b310301029e28c8a2f0336090a036c06d0f8a118203ec21308c2118c024817080ef2bec57a80a913e901165f68b9a8013000c022800900cf019c31d406985d21faa004c00900cf14545e240098012000c022810500d222843a388b500ce01dc1ff807d072a2ef405089e10a7e05ec39580b9014e02a609b80c280cf22d403384d8814f102414a40a18f5a1be43cb407d8ff21d14137889680ef1f643a6826f116101a639e887f04de1fd2022c04500120a1c1f2404584c21154034805100ee01f41438061008901f600180a701522d6c2048b1680ef01dc5de807c812702ec603407d850e000c4f08261001201a4028807701820a1c22a80c50072224421d817b00fa03ac07284091206011c1ca845d0bf6176c1d780b30176057c094407d807202fc050809300f903161438afa818309fc26c40bf96762232050c8db122624a4049c48d0289022e3d9817b0fd101a6203806880ef0a1c45a4069850e2282004c0030102000c29280cd0012248c02f806901ca151429c851d13c22bec3d78903081205ec03b406181d60184044842506321752043c215032e2baa034c407080201a2004c9230812002201bc4fd0a010026001826b019a017c2928037010e092443e816f05d60022043c05f0a8a14e428e88b515f627843d78871111e03c41758adf02f6024a01bc26b045a00dc2a2808b0a7214740508afb01ce223a01bc51900be066c0434009977e227401b84f30011021e28e8087038222d2053c519033603a420b81390151028629c808e812714742ec85f902822bd2047c7ff04e222b2045c2e905ce21a2043c51d0a721514043822c80af02242128319014e0f2c27b8170805b00b429c851d0006022a016c00317020334048853901e2024a013c0270496030449184070a8a031429c80bf04c2023c02f851d0a4a015c28c819b014208b40018afb005a22d40b381c115e9015e001808f00be147457d88ad087600b402b40c58a7202fc28e80030e8d030e17583ae817f0304001851d020a023c02f85390a8a03343ef87af110200b41758ba6811f248c5c0851d00062ac4047809101e2091a047c0bf011d030629c8bee817f024407885390122077400180938a3a151413d89e1115a024c3d7408f8a722fbc5de8091080e02f405f808f0a8a06ca05fc51d16d6212a05ec003146d02ae038836313a502a60cd80a180ca06d204fc17b00e226e204ec70d0201024e0bd8198811f081c05580a905d603c447e40798cc60022029c07b09bd00de2a0854510fa2b7c4454027973a1474450840b1246101c28e88b5177a009a016c0e10fbd009e001802d0a3a31ac01b802d0a3a099c013800300a500de0168003004e00dc03c80818a3a31aa03cc04300f100de01680030a3a31ac5a98003088e00b4013808f09be00dc0e4808103620d7418c8864811f083c029c51d13c22bec02989c8805b00b45a9851d116a136411f8864805b119c016846309ea13b42228055167a0c9c01e83f70459020606981d5054a27fa03cc5390a3a1504401890100a61e42034c3990a3603ac61c405581d6093a029c0bb09c2087c294403f81760484639403582c208ca016cb530121009e5a98094800b237403887b4800700140138427041a000c01a827d0a32066c5f28ae91546027c0bf818903fa317404080c3018a00fc0168a63020d009e00280030a32082c013819b17b500160018a3f17fe0012010cc1901f50016013802100a20012010c40b0041014651f88a08043009c0028a3f17960082027c0d9116900860108027000a08340278acd02fe31bc087802d0312109c15a81d901da113c060818b02d202f40d1844f06be053a027c02700a204140278021041a009c0878acd02fe31bc016818b018e22d2027c021004e2b340bf820d18de043c01680410316109c02781050826014c45a84d90982085c10c4053808e0bfc3a180fd01c50086013802100a328fc002402197960082022c249116900fe0ba819d11d9008601380450042) (ReplayFast.packedGroup 6 0x116c273821d13c101261eb8006804f05ec1114017802e009a00ac049002a1c7c55780528093223c0298049111628fc40b80030f9e0154443853d110a00045de80070f4a05ec30285910bf22fcc010405580a630d4024888a80a7320c44640498a76223a023c50f01bd00ce024840b0065008659080208067014c0198047155e225a019c03300a61c82026c2e9000d00ce019890300a601544498c35009901563b8800300a61f4405a80550f4e0124481801502f6088c2c987830bb6220c4ec8407008501560198bbd0099014e29f8032809b14ec29f8894807b14fc021402786b6001a012c74b0a7e1c92003c007164208ea003c025000e0132012c23b16422354003c23b000e30d40a14007800600940b980530a7614fc4318055087608ec51f8aaf0f062044013800700ba2f9c0c8858b007a075c200885c80ab014c29d88630a7e05cc012817b177a1e82029c173004a219c0a48053177a022a029c025087608ec51f8aaf0f062094013805d17ba06442c588c503ae1004019404d8a7e2182021cbc9007b2ec45de800b007a21fc021801502a5010e00588790f46000c3e6803d10fe010c43d843b147e20543c1860510e6162c0eb83ff10e900f60018879008621ec245851d0f461f3401e80af17ee187c01b404396422eda01bc51d1142101c02f80090a72151444080370a52010c02683e9045a147445a811f0482093201bc545001214e4440851d09fe147c01b88ad00062784029805b0e59014e05c84e080a3061445b404b81320b9c0344049806614f43b5403582f61a5c5ee4033913200cc203803511e1011e28e8902806b240c00187fb0f0628fc5578909051a20c2019c54b1229001605b80048063101c097402f80f21812006c6e9001a1d9405c875880570fdc3e2828e8043243c29f88888003137c26c8533164206c4010800080532ef437d853f0de9009e0ac8738804b03cc4684023815a1d6a005c3ff0015007638e853f0e7d00661778462801700740058023010a10aa005c4df003210243c18c23177a10941b6823700f6002a011c83303e1002e08f800b0cb6193436e86ad01561afa00ec00109b1006626f80530e1a09445ae401581f2001a009c0f51451003605b80b50f85001e5fa80030095001637f853f0e090006001801d004a003421b8409081600140138051005e04241ff8407085a018c26f8001000e004c0448233071202540158ab71556034c052811d15e2016402e40138032002c5c98a14800f0e141b5836908c2008c00980148003018c002851d005e101c21b80070002002c0188094800f0074002802f0712001c51782b308c1001e26f80630816102401380cf0111000626f8063003a102c2048005004e14740178407086e000459b80cf0061000621b8409080e102c1ff8005004e04240288025001a007426f84d1085a00040698b93024e047400380a31682024415d8256800300045038a13127600a4504803303a50076012800d086e10242058005004e014401781090a3a0ffc20384d1085a04f4024815d0602000400e82d100c600ac0188095141e284c49d802906ea074c1f688ba806300d42608b3504e900ae0008a11127228340158b64804b00bc2058409000a009c0848407004a012414b40258812102c002802702120a3a006c407005e001437e8c7b081602ec2af4005801a30cc0068179005e0ffc2058407081210dc0028455008e278401286ad0ef6237c46e839501760ebc5f885dd11d2165401a8295044500964f08407081200bc0028455008e00340bc840b00ce009401880c309ca13a422e4031918600c42fe8595044608840048205105900c65be815b11fe12fc47d40258bb217742fc8595060d00164f08407001a05e401783ff081610240128055000a2bec05d877b05ca1dda002c00d02f2102c2038409086e05540028409080e0ffc017805500d60b8c517800d02f2102c21b815500da23043bb88d30062183403780610446164c2bd810d030e1ec2037c40911821a8c21b803511ae30ac46d406d8812101c1ff802f00aa01ac1718a2f001a102c21b84b305ca1ab447280310bba180457283eb06620d2439d803511d223ac21f850508e501ae47788df05ca232a02ac3ff00aa225c29f891880ab101c006840b081210dc02a8067979e2bea02ac1790816055401885dd18ca00163bf803d0446164c2bd814d030e001201ec009054500c60bc81550afa16541118221001208140c38054804b011c3c3891711ee0e5405d83af0bba165411182210012081441a400d805e0ffc2058407081212cc0068b6716a6119c3e38463173a111c5de862715ba0092006c40b086e137c569800d155e058a006c40b081210dc26f81ff012e00bc20382ff07fe00c41c483d3001a08da012c03d087213d41e583f7004a231c46087771196235c058884c806301cc23387e7119e23043bb87b1008e027a017c40907fe019c21b840b05c600c40b0802f004e101c0aa8bbd155e30041c480890c9a1ab433386af0d7e302c32d406796b600c2006c00d0032193435686670d5e035c05d82628063102c21b84df0406058a017c3ff0816102421b84df15a6019c0ae8163155e019c02484df15a6102c0ed8407081213440d681110356300404e83890112099400c8b93005e002404882ec805f25945448a8b150e2e1c01740298052))) (q (q (ReplayFast.packedGroup 5 0x6e00c854900ce20f200cc205003200ac0218023002500660158bc91786164c2ed8643009615240b540118a7e004425c84b300ce136440f4011800614fc00884b917c61f6a008c53f00960054013853f0022006c236847100321414102804b002a177c21d8bc10b1601cc0598ae705c614d41de83a90076010a00cc53f003611b400c8011097212cc0168043080e14f43d4823d113d00b62c682050a0a10ec30b8073074e0e945b0401b8a7e006a013c397072600b4021401b802210ec1028505004e006c2cc86170056010c1c98012804f004400c843b040a12ec25c85050966009c023802b0085011e02580150726185c2cc8047047a019437a4027855222bc3d58b1300a1006600882050a0a01640bd85910b1617e42cb8b6f08da14dc00d4011897212cc29f801109b22292009c04b0029004629f84b90976002445784b316aa06ec013858b0b462a9442380110b2e110c5ae869d040a0b8400c80650e52004c00a806d0435004e1188469076a03740238c7508da11c4009402780c205e45a9400d801a009a017c00d005d011e0068046807f003401f4073801a18fa030c00d17cd016e006829a80b300343024023801a2f8200fc1b100c1006e0068238800f006c00f805b000e25c200fc96d00b22a4a00dca8d12ce0174547400d84c20182002c151001a0abc0568023000a010a008c01f003600440ec81c5095901c629d881e801330d4004403b80760022037c52b001101b62898008804300243c1802080d7002403589f900c20a1415e81e9140101ae0048061050a06944fb81f3057a2802034cb210011014e0218bc71792002401e80030fee019c4178063076a010c55780010e7e014c03f400180020022033ca3f0011018e490804b8f060022018c04b013500ae2038547001214cc01884df00c606c401540638012137c29981b100c50196557800880c700242958511006213641ae838901f5018629980088057002429585110055002e1c985070a99002645a800900162282013c0b9004d002e005810a8093012402681ea80bf14fc00a404180061f5a013c0270cc60102003c347000d01761a9800680b70d140034059869a001a02ac3eb000d014e1f0800680730c2c0034033906e14fc40d402b8056001a004c8a1000622d41ff8033007227840298409080e2bec1ca800880a7101c0498afa80132bec02982eb09d2015422e80f10876002201cc8b5177a01640bd80648013002401c40598012224202ac00900ed014e00489f4806f1234003400992462e04005824b17022ef4004402d880200ca004c009017a05ec57c4009800600b401b861f0b1a17d402f80090a3a) (ReplayFast.packedGroup 4 0x36033803b0066019c006802b007a20ba006c469001a0b8c02682eb003e005a006c019177a003c037806d00ce0194002800d00ce019437983db0f35003e00c806700ca11a4002800f00222ef400f82e3001a009c3cf401f8032137c101801f177a012c208835b009e31d403a401180ce01940028029001a0bac00840298032009c0338bbd0f3d009e00c853f00ce2ef43cc401780ce0046415853f1025003e00c800500ca019c026800d006e0114004400d801a015c384400980ca00a2003c04d00b500163e9802b003200240238409004e0bfc032840b01a600c40258067002e2b2c0038005002201ac50385bb00ba24da003c02b008e005c03384090032002417f800f057a001a007c065009601a4007401780560064004804708120bfc00b801f09bd004601580470032002420482ff00ca102c0698067002200b4002826280632ef400c4011808e010403387bf0fbe142401d87d500960054018843b006e004401c84590bde11ca023c7d30096000400c404180561f4c01d87d500860bac14e403b80120062018c069008100660328018803700ac029878080331d3c001802b100a006405c8bc88033006400d402d8f821fc2013c02b0061006e00188048033019c00d8027003201c2013c53f0035008e015803c8037006400d80671045)) (q (ReplayFast.packedGroup 3 0xac47e40078056010c000800500d201940338727103a06440094001800a0034102800f000200dc0038049005610ec00c8043004600d400b4007800e00ac0314007801e00040068005000e003c0008037000a0034026802f00120062003c0b900aa081400340018056003c0068065000a000400e8019002210ec1028065002a1cb40058bbd0b16016437a4015802210ec29f839300ca1ee45de86fa8023012c0328baa80030064025800d000a00440c880150a7e012c00a854b0002242a008c02b008614fc008801a802f2ef43db40118056102c5d8400f8056003401d8065000a012c012800f032223e2007c05f1219) (ReplayFast.packedGroup 1 0x3000e01a4000853f0076002c0048925123a000c00280670042102441c839311ce0bac01f840b0f19002e001854b000d000600180008013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16703 : (runProg 6 (evenMask 217) (s16703,get4 s16703 0) p16703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h64 h79 h84 h96 h104 h108 h110 h116 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s16703 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5414 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1224,(R Z7140 u104 104),Z1224,Z1224⟩,(R u126 (R u110 Z2380 110) 126),Z3792⟩,⟨⟨(R u71 Z319 71),(R (R Z5616 u96 96) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1424,Z7735,Z1424,Z1424⟩,(R Z2661 u116 116),Z4396⟩,⟨⟨Z550,Z5786,Z550,Z550⟩,Z1760,(R u57 Z3021 57),Z4788⟩,⟨⟨(R u84 Z894 84),(R Z6865 u108 108),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u71 Z2016 71),Z3473,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5441 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7248,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2426 u15 15) u39 39),Z3860⟩,⟨⟨(R u65 Z418 65),(R Z5636 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7813 u108 108) u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4468 u96 96) u127 127)⟩,⟨⟨Z575,(R Z5851 u127 127),Z575,Z575⟩,Z1805,(R u64 Z3088 64),(R Z4830 u96 96)⟩,⟨⟨(R u84 Z998 84),Z6893,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u121 Z2126 121),Z3586,(R Z5235 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5511 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1369,Z7369,Z1369,Z1369⟩,(R u121 Z2535 121),Z4064⟩,⟨⟨Z476,Z5661,Z476,Z476⟩,Z1611,Z2854,(R Z4648 u127 127)⟩,⟨⟨Z653,Z6757,Z653,Z653⟩,Z1828,(R u64 (R u62 Z3275 62) 64),Z4874⟩,⟨⟨(R u23 Z1038 23),Z6992,(R u23 Z1038 23),(R u23 Z1038 23)⟩,Z2230,Z3651,Z5316⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5593 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1394,(R Z7621 u116 116),Z1394,Z1394⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4264 u96 96)⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5737 u127 127),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,(R u65 Z1704 65),(R u57 Z2940 57),(R Z4728 u127 127)⟩,⟨⟨Z802,Z6842,Z802,Z802⟩,Z1871,Z3422,Z4952⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z7049 u108 108),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2251,Z3733,Z5352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5421,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1248 57),(R Z7156 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 (R u110 Z2388 110) 126),Z3805⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z5620 u96 96),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u84 Z1434 84),(R (R Z7764 u108 108) u116 116),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2667,Z4416⟩,⟨⟨Z555,(R Z5795 u127 127),Z555,Z555⟩,Z1765,(R u57 Z3031 57),(R Z4800 u96 96)⟩,⟨⟨(R u84 Z904 84),(R (R Z6874 u104 104) u108 108),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u71 Z2022 71),Z3550,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7276 u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R (R Z2452 u79 79) u127 127),Z3868⟩,⟨⟨(R u65 Z427 65),(R (R Z5642 u96 96) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R (R Z7825 u104 104) u116 116),Z1553,Z1553⟩,Z2764,Z4536⟩,⟨⟨(R Z595 u108 108),(R Z5868 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,Z1816,(R Z3095 u58 58),(R Z4835 u96 96)⟩,⟨⟨(R u84 Z1004 84),(R Z6897 u108 108),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2151,Z3595,(R Z5240 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5519 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1375,(R Z7529 u116 116),Z1375,Z1375⟩,(R u121 Z2544 121),Z4100⟩,⟨⟨Z483,(R Z5679 u127 127),Z483,Z483⟩,(R Z1627 u30 30),(R Z2874 u87 87),(R Z4672 u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6772,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1832,(R u64 (R u62 Z3279 62) 64),(R Z4888 u127 127)⟩,⟨⟨(R Z1072 u87 87),(R Z7007 u116 116),(R Z1072 u87 87),(R Z1072 u87 87)⟩,Z2235,Z3677,(R Z5340 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5598 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1400,Z7643,Z1400,Z1400⟩,Z2613,(R Z4312 u127 127)⟩,⟨⟨Z522,Z5748,Z522,Z522⟩,Z1726,(R u57 Z2947 57),Z4736⟩,⟨⟨(R u1 Z814 1),Z6849,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1919,Z3428,(R Z4965 u127 127)⟩,⟨⟨(R u23 (R u7 Z1137 7) 23),(R Z7064 u108 108),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,Z2256,Z3750,(R Z5362 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5431 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1271 121),(R (R Z7163 u104 104) u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 (R u110 Z2394 110) 126),Z3823⟩,⟨⟨(R u71 Z365 71),(R Z5625 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1443 u96 96),Z7779,(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2680,(R Z4432 u96 96)⟩,⟨⟨Z561,(R Z5815 u127 127),Z561,Z561⟩,(R (R Z1790 u3 3) u39 39),(R u121 Z3046 121),(R Z4812 u127 127)⟩,⟨⟨Z910,Z6885,Z910,Z910⟩,(R (R Z2055 u8 8) u39 39),Z3568,(R Z5055 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5487 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,Z7323,Z1341,Z1341⟩,(R u64 Z2462 64),Z3984⟩,⟨⟨Z436,(R Z5648 u96 96),Z436,Z436⟩,⟨(R u23 Z1562 23),Z7841,(R u23 Z1562 23),(R u23 Z1562 23)⟩,(R (R Z2770 u118 118) u125 125),Z4604⟩,⟨⟨Z599,Z6731,Z599,Z599⟩,Z1820,(R (R (R Z3121 u108 108) u116 116) u122 122),Z4839⟩,⟨⟨(R u84 Z1013 84),Z6920,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R Z2162 u46 46) u58 58),Z3620,Z5256⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5550 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1384,Z7572,Z1384,Z1384⟩,(R u121 Z2551 121),Z4196⟩,⟨⟨Z488,(R Z5697 u127 127),Z488,Z488⟩,(R u65 Z1689 65),Z2878,Z4696⟩,⟨⟨(R u110 Z685 110),Z6809,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1836,Z3337,(R Z4903 u127 127)⟩,⟨⟨Z1076,(R Z7020 u116 116),Z1076,Z1076⟩,(R Z2239 u108 108),Z3696,(R Z5344 u96 96)⟩⟩,⟨⟨⟨Z267,(R (R Z5607 u96 96) u127 127),Z267,Z267⟩,⟨Z1407,Z7652,Z1407,Z1407⟩,Z2632,Z4352⟩,⟨⟨(R Z541 u79 79),(R Z5767 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,Z1735,(R u121 Z2957 121),Z4768⟩,⟨⟨(R u65 Z851 65),(R Z6854 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1923,Z3443,(R Z4983 u96 96)⟩,⟨⟨(R u23 (R u7 Z1145 7) 23),Z7073,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,Z2310,Z3763,(R Z5372 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5436 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1279 121),Z7179,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2404,Z3837⟩,⟨⟨Z387,(R (R Z5631 u96 96) u127 127),Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7799 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2719,(R Z4452 u96 96)⟩,⟨⟨Z566,(R Z5837 u127 127),Z566,Z566⟩,Z1796,(R u121 Z3059 121),(R Z4826 u96 96)⟩,⟨⟨(R u84 Z947 84),Z6889,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 Z2112 121),Z3574,(R Z5209 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5502 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1363,Z7342,Z1363,Z1363⟩,Z2507,Z4012⟩,⟨⟨Z456,(R (R Z5652 u96 96) u127 127),Z456,Z456⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z7852 u116 116),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,Z2830,Z4632⟩,⟨⟨(R Z646 u79 79),(R Z6744 u108 108),(R Z646 u79 79),(R Z646 u79 79)⟩,Z1824,(R u64 (R u62 Z3265 62) 64),(R Z4848 u127 127)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6951,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2198,Z3644,(R Z5297 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5588 u96 96),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1389,Z7602,Z1389,Z1389⟩,(R (R Z2581 u54 54) u58 58),Z4236⟩,⟨⟨Z492,(R Z5706 u127 127),Z492,Z492⟩,(R u65 Z1698 65),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z4708 u127 127)⟩,⟨⟨Z774,Z6820,Z774,Z774⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),Z3355,Z4937⟩,⟨⟨Z1103,Z7038,Z1103,Z1103⟩,Z2245,Z3712,(R Z5348 u96 96)⟩⟩,⟨⟨⟨Z296,(R Z5611 u96 96),Z296,Z296⟩,⟨(R Z1419 u20 20),Z7659,(R Z1419 u20 20),(R Z1419 u20 20)⟩,Z2657,(R Z4368 u127 127)⟩,⟨⟨Z546,(R Z5778 u127 127),Z546,Z546⟩,Z1752,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4782⟩,⟨⟨Z864,(R Z6859 u108 108),Z864,Z864⟩,Z1937,Z3454,(R Z5001 u127 127)⟩,⟨⟨Z1182,(R Z7123 u104 104),Z1182,Z1182⟩,(R u110 Z2323 110),Z3780,Z5395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5415,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1227 84),Z7146,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u126 (R u110 Z2382 110) 126),Z3795⟩,⟨⟨(R u71 Z322 71),(R Z5617 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1428 84),(R Z7737 u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2662 u116 116),Z4404⟩,⟨⟨Z551,(R Z5787 u127 127),Z551,Z551⟩,Z1762,(R u57 Z3022 57),Z4797⟩,⟨⟨(R u84 Z901 84),Z6866,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2018 71),Z3475,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5442 u96 96) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7253 u108 108),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2428,Z3861⟩,⟨⟨(R u65 Z421 65),(R (R Z5637 u96 96) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7821 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2757,Z4508⟩,⟨⟨Z577,(R Z5852 u127 127),Z577,Z577⟩,Z1813,(R u64 Z3089 64),(R Z4831 u96 96)⟩,⟨⟨(R u84 Z999 84),Z6894,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u121 Z2128 121),Z3589,(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5515 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1372,Z7444,Z1372,Z1372⟩,(R u121 Z2538 121),Z4068⟩,⟨⟨Z478,Z5670,Z478,Z478⟩,Z1612,Z2857,Z4656⟩,⟨⟨Z654,Z6758,Z654,Z654⟩,Z1829,(R u64 (R u62 Z3276 62) 64),(R Z4875 u127 127)⟩,⟨⟨Z1058,Z6995,Z1058,Z1058⟩,Z2232,Z3670,Z5317⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5595 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1395,Z7622,Z1395,Z1395⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4276⟩,⟨⟨(R Z517 u3 3),Z5741,(R Z517 u3 3),(R Z517 u3 3)⟩,Z1712,(R u57 Z2941 57),(R Z4732 u127 127)⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z6844 u108 108),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,Z1879,Z3424,(R Z4953 u96 96)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7053,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2252,Z3737,Z5353⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5425,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1265 121),(R Z7158 u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 (R u110 Z2390 110) 126),Z3806⟩,⟨⟨(R u71 Z361 71),(R Z5622 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1435 84),(R Z7766 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2668,(R Z4420 u127 127)⟩,⟨⟨Z556,(R Z5801 u127 127),Z556,Z556⟩,Z1773,(R u57 Z3032 57),Z4801⟩,⟨⟨(R u84 Z905 84),(R (R Z6876 u104 104) u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u71 Z2023 71),Z3563,Z5049⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5463 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1338 u122 122),(R (R Z7288 u108 108) u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R Z2453 u79 79) u127 127),Z3875⟩,⟨⟨(R u65 Z428 65),(R Z5645 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,(R (R Z7828 u108 108) u116 116),Z1554,Z1554⟩,(R (R Z2766 u118 118) u125 125),Z4544⟩,⟨⟨(R Z596 u108 108),(R Z5871 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,Z1817,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z4836 u96 96)⟩,⟨⟨(R u84 Z1007 84),Z6898,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z2157 u46 46) u58 58),Z3606,(R Z5244 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5520 u96 96) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1376,(R Z7537 u116 116),Z1376,Z1376⟩,(R u121 Z2547 121),Z4104⟩,⟨⟨Z485,Z5685,Z485,Z485⟩,Z1659,(R (R Z2875 u87 87) u127 127),Z4680⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6789 u108 108),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1833,(R u64 (R u62 Z3280 62) 64),(R Z4893 u127 127)⟩,⟨⟨(R Z1073 u87 87),Z7009,(R Z1073 u87 87),(R Z1073 u87 87)⟩,(R Z2236 u108 108),Z3690,(R Z5341 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5601 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1401,Z7646,Z1401,Z1401⟩,Z2619,Z4316⟩,⟨⟨Z529,(R Z5752 u127 127),Z529,Z529⟩,Z1729,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4738 u96 96)⟩,⟨⟨(R u65 Z840 65),Z6850,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1920,Z3430,(R Z4966 u96 96)⟩,⟨⟨(R u23 (R u7 Z1139 7) 23),Z7067,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,Z2257,Z3754,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5432 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1274 121),(R (R Z7165 u104 104) u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u110 Z2396 110),Z3830⟩,⟨⟨(R u71 Z366 71),(R Z5626 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,(R (R Z7789 u104 104) u116 116),Z1447,Z1447⟩,(R Z2689 u20 20),(R Z4436 u96 96)⟩,⟨⟨Z562,(R Z5816 u127 127),Z562,Z562⟩,(R (R Z1791 u3 3) u39 39),(R u121 Z3047 121),(R Z4813 u96 96)⟩,⟨⟨Z915,Z6886,Z915,Z915⟩,(R u57 Z2086 57),Z3569,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5493 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1347,Z7325,Z1347,Z1347⟩,Z2463,Z3988⟩,⟨⟨Z440,(R (R Z5649 u96 96) u127 127),Z440,Z440⟩,⟨Z1566,(R Z7842 u116 116),Z1566,Z1566⟩,Z2825,Z4616⟩,⟨⟨Z609,Z6732,Z609,Z609⟩,Z1821,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z4843⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6923,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R Z2186 u108 108) u122 122),Z3633,(R Z5257 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5576 u127 127),Z141,Z141⟩,⟨Z1385,Z7575,Z1385,Z1385⟩,Z2556,(R Z4204 u96 96)⟩,⟨⟨Z489,Z5700,Z489,Z489⟩,(R u65 Z1692 65),Z2884,Z4700⟩,⟨⟨(R Z699 u94 94),Z6811,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1837,Z3351,Z4921⟩,⟨⟨Z1077,(R Z7025 u116 116),Z1077,Z1077⟩,(R Z2240 u108 108),Z3707,(R Z5345 u96 96)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5608 u96 96),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1410,Z7653,Z1410,Z1410⟩,Z2634,Z4356⟩,⟨⟨Z543,Z5772,Z543,Z543⟩,Z1741,(R u121 Z2961 121),Z4769⟩,⟨⟨(R u65 Z853 65),Z6855,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1925,Z3445,(R Z4989 u96 96)⟩,⟨⟨(R u23 (R u7 Z1146 7) 23),(R Z7078 u108 108),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,(R (R Z2316 u46 46) u61 61),Z3775,Z5376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5437 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1280 121),(R Z7198 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2407,Z3840⟩,⟨⟨(R u1 Z389 1),(R Z5632 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7801 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2735,(R Z4456 u96 96)⟩,⟨⟨Z569,(R Z5842 u127 127),Z569,Z569⟩,Z1797,(R u121 Z3060 121),(R Z4827 u96 96)⟩,⟨⟨(R u84 Z952 84),Z6890,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u121 Z2121 121),Z3575,Z5213⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5505 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1365,Z7353,Z1365,Z1365⟩,(R u57 Z2509 57),Z4044⟩,⟨⟨Z459,Z5653,Z459,Z459⟩,(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),Z2836,Z4636⟩,⟨⟨(R Z647 u79 79),(R Z6746 u116 116),(R Z647 u79 79),(R Z647 u79 79)⟩,Z1825,(R u64 (R u62 Z3266 62) 64),Z4857⟩,⟨⟨Z1023,Z6973,Z1023,Z1023⟩,Z2207,Z3645,Z5305⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z5589 u96 96),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1390,Z7604,Z1390,Z1390⟩,(R (R Z2582 u54 54) u58 58),Z4248⟩,⟨⟨Z493,(R Z5707 u127 127),Z493,Z493⟩,(R u65 Z1700 65),(R (R (R Z2926 u116 116) u118 118) u128 128),Z4712⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z6822,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,(R (R Z1867 u104 104) u116 116),Z3357,(R Z4939 u96 96)⟩,⟨⟨Z1114,Z7041,Z1114,Z1114⟩,Z2246,Z3713,(R Z5349 u96 96)⟩⟩,⟨⟨⟨Z297,(R Z5612 u96 96),Z297,Z297⟩,⟨(R Z1420 u20 20),Z7661,(R Z1420 u20 20),(R Z1420 u20 20)⟩,Z2658,(R Z4372 u96 96)⟩,⟨⟨Z547,Z5781,Z547,Z547⟩,Z1754,Z3018,(R Z4783 u127 127)⟩,⟨⟨Z882,(R Z6861 u116 116),Z882,Z882⟩,(R (R Z1949 u46 46) u54 54),Z3456,Z5010⟩,⟨⟨(R (R Z1208 u8 8) u20 20),Z7128,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,(R u110 Z2325 110),Z3782,(R Z5396 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5416 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1239 57),(R Z7147 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 (R u110 Z2384 110) 126),Z3799⟩,⟨⟨(R u71 Z326 71),(R Z5618 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1429 84),Z7738,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2663 u116 116),Z4408⟩,⟨⟨Z552,(R Z5788 u127 127),Z552,Z552⟩,Z1763,(R u57 Z3029 57),(R Z4798 u127 127)⟩,⟨⟨(R u84 Z902 84),(R Z6867 u116 116),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u71 Z2019 71),Z3498,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5453 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1328,(R Z7261 u108 108),Z1328,Z1328⟩,Z2432,Z3863⟩,⟨⟨(R u65 Z422 65),(R Z5640 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7822,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2758,(R Z4510 u127 127)⟩,⟨⟨Z578,(R Z5856 u127 127),Z578,Z578⟩,Z1814,(R u64 Z3090 64),(R Z4832 u96 96)⟩,⟨⟨(R u84 Z1001 84),Z6895,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2140,Z3593,(R Z5238 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5516 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1373,(R (R Z7484 u108 108) u116 116),Z1373,Z1373⟩,(R u121 Z2541 121),(R Z4072 u96 96)⟩,⟨⟨Z480,(R Z5671 u127 127),Z480,Z480⟩,Z1623,Z2863,Z4664⟩,⟨⟨Z657,(R Z6760 u108 108),Z657,Z657⟩,Z1830,(R u64 (R u62 Z3277 62) 64),Z4881⟩,⟨⟨Z1067,(R Z6999 u116 116),Z1067,Z1067⟩,Z2233,Z3671,Z5325⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5596 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1397,Z7631,Z1397,Z1397⟩,(R (R Z2611 u118 118) u122 122),Z4304⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5745,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,Z1723,(R u57 Z2945 57),Z4734⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z6846 u116 116),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,(R (R Z1897 u5 5) u39 39),Z3425,Z4956⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),Z7056,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,Z2254,Z3738,Z5357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5426,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1268 121),(R Z7159 u108 108),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 (R u110 Z2391 110) 126),Z3809⟩,⟨⟨(R u71 Z362 71),(R Z5623 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1436,(R Z7771 u104 104),Z1436,Z1436⟩,Z2669,(R Z4422 u96 96)⟩,⟨⟨Z557,(R Z5806 u127 127),Z557,Z557⟩,(R (R Z1787 u3 3) u39 39),(R u57 Z3033 57),Z4803⟩,⟨⟨(R u84 Z906 84),(R (R Z6879 u108 108) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z2052 u8 8) u39 39),Z3564,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5471,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7295,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2454,Z3881⟩,⟨⟨(R u65 Z430 65),(R (R Z5646 u96 96) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z7830 u116 116),Z1557,Z1557⟩,(R (R Z2767 u118 118) u125 125),Z4548⟩,⟨⟨(R Z597 u108 108),(R Z5872 u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1818,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4837 u96 96) u127 127)⟩,⟨⟨(R u84 Z1008 84),(R Z6899 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z2159 u46 46) u58 58),Z3613,(R Z5245 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5530,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1378,Z7569,Z1378,Z1378⟩,(R u121 Z2548 121),Z4116⟩,⟨⟨Z486,Z5690,Z486,Z486⟩,(R u1 Z1663 1),(R (R Z2876 u87 87) u127 127),Z4688⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6799,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1834,Z3319,Z4899⟩,⟨⟨Z1074,Z7010,Z1074,Z1074⟩,(R Z2237 u108 108),Z3691,(R Z5342 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5605 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1404,(R Z7648 u108 108),Z1404,Z1404⟩,Z2620,(R Z4320 u96 96)⟩,⟨⟨Z535,(R Z5760 u127 127),Z535,Z535⟩,Z1730,(R u121 Z2955 121),Z4749⟩,⟨⟨(R u65 Z843 65),(R Z6851 u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1921,Z3433,(R Z4978 u127 127)⟩,⟨⟨(R u23 (R u7 Z1141 7) 23),Z7070,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,Z2258,Z3756,Z5367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5433 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1276 121),(R (R Z7168 u108 108) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2401,Z3833⟩,⟨⟨(R u71 Z368 71),(R Z5629 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,Z7795,Z1461,Z1461⟩,(R Z2691 u20 20),(R Z4440 u96 96)⟩,⟨⟨Z563,(R Z5822 u127 127),Z563,Z563⟩,Z1793,(R u121 Z3048 121),Z4824⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z6887,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u57 Z2089 57),Z3570,Z5198⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5497,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1349,Z7329,Z1349,Z1349⟩,Z2472,Z3992⟩,⟨⟨Z452,(R Z5650 u96 96),Z452,Z452⟩,⟨(R Z1576 u15 15),(R (R (R Z7844 u104 104) u108 108) u116 116),(R Z1576 u15 15),(R Z1576 u15 15)⟩,Z2826,(R Z4620 u127 127)⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z6738,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,Z1822,(R u64 Z3219 64),Z4846⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6934,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2189,Z3635,Z5275⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z5580 u127 127),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1387,Z7577,Z1387,Z1387⟩,Z2560,Z4220⟩,⟨⟨Z490,(R Z5701 u127 127),Z490,Z490⟩,(R u65 Z1694 65),(R u64 Z2895 64),Z4702⟩,⟨⟨Z758,Z6812,Z758,Z758⟩,Z1838,Z3352,Z4927⟩,⟨⟨Z1082,(R (R Z7032 u108 108) u116 116),Z1082,Z1082⟩,Z2241,Z3708,(R Z5346 u96 96)⟩⟩,⟨⟨⟨Z294,(R Z5609 u96 96),Z294,Z294⟩,⟨Z1413,Z7654,Z1413,Z1413⟩,Z2652,Z4360⟩,⟨⟨(R Z544 u79 79),(R Z5773 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,Z1744,(R u121 Z2962 121),(R Z4771 u96 96)⟩,⟨⟨(R u65 Z854 65),Z6856,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1928,Z3449,(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u23 (R u7 Z1148 7) 23),Z7081,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,(R (R Z2318 u46 46) u61 61),Z3776,Z5380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5438 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7229,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2413,Z3854⟩,⟨⟨(R u1 Z398 1),(R Z5634 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R (R Z7808 u104 104) u108 108),Z1487,Z1487⟩,(R (R Z2740 u54 54) u61 61),(R Z4460 u96 96)⟩,⟨⟨Z573,(R Z5846 u127 127),Z573,Z573⟩,Z1799,Z3071,(R Z4828 u96 96)⟩,⟨⟨(R Z969 u87 87),Z6891,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u121 Z2123 121),Z3583,Z5220⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5507 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1367,Z7363,Z1367,Z1367⟩,(R u57 Z2512 57),(R Z4048 u127 127)⟩,⟨⟨Z469,Z5656,Z469,Z469⟩,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R Z2846 u39 39),Z4640⟩,⟨⟨(R Z651 u79 79),Z6754,(R Z651 u79 79),(R Z651 u79 79)⟩,Z1826,(R u64 (R u62 Z3267 62) 64),Z4866⟩,⟨⟨Z1032,Z6976,Z1032,Z1032⟩,Z2210,Z3647,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5590 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1391,Z7612,Z1391,Z1391⟩,(R (R Z2585 u54 54) u58 58),(R Z4252 u127 127)⟩,⟨⟨Z503,Z5715,Z503,Z503⟩,(R u65 Z1701 65),(R (R (R Z2929 u104 104) u116 116) u128 128),Z4716⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z6832,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3359,Z4950⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z7043,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2249,Z3715,(R Z5350 u96 96)⟩⟩,⟨⟨⟨Z298,(R Z5614 u96 96),Z298,Z298⟩,⟨(R u84 Z1422 84),Z7672,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2659,Z4388⟩,⟨⟨Z548,(R Z5782 u127 127),Z548,Z548⟩,Z1758,(R u57 Z3019 57),Z4784⟩,⟨⟨(R u84 Z891 84),Z6863,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u110 Z1955 110),Z3458,(R Z5011 u127 127)⟩,⟨⟨(R u84 Z1220 84),(R Z7133 u108 108),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2347 u125 125),Z3783,(R Z5402 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5417 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1242 57),(R Z7150 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 (R u110 Z2386 110) 126),Z3801⟩,⟨⟨(R u71 Z329 71),(R Z5619 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1430,(R (R Z7761 u104 104) u116 116),Z1430,Z1430⟩,(R Z2664 u116 116),Z4412⟩,⟨⟨Z554,Z5794,Z554,Z554⟩,Z1764,(R u57 Z3030 57),Z4799⟩,⟨⟨(R u84 Z903 84),Z6868,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u71 Z2021 71),Z3505,Z5045⟩⟩,⟨⟨⟨Z35,Z5454,Z35,Z35⟩,⟨(R (R Z1336 u94 94) u122 122),Z7262,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R (R Z2451 u79 79) u127 127),Z3866⟩,⟨⟨(R u65 Z424 65),(R Z5641 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u125 125),(R (R Z7823 u104 104) u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2761,Z4532⟩,⟨⟨Z584,(R Z5862 u127 127),Z584,Z584⟩,Z1815,Z3091,(R Z4833 u96 96)⟩,⟨⟨(R u84 Z1002 84),(R Z6896 u104 104),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2145,Z3594,(R Z5239 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5518 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1374,Z7503,Z1374,Z1374⟩,(R u121 Z2542 121),Z4084⟩,⟨⟨Z482,Z5678,Z482,Z482⟩,(R u64 Z1625 64),(R (R Z2873 u87 87) u127 127),Z4668⟩,⟨⟨Z663,Z6766,Z663,Z663⟩,Z1831,(R u64 (R u62 Z3278 62) 64),(R Z4882 u127 127)⟩,⟨⟨(R Z1070 u87 87),Z7001,(R Z1070 u87 87),(R Z1070 u87 87)⟩,Z2234,Z3675,(R Z5326 u127 127)⟩⟩,⟨⟨⟨Z189,(R (R Z5597 u96 96) u127 127),Z189,Z189⟩,⟨Z1398,Z7634,Z1398,Z1398⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4308⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5746 u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,Z1724,(R u57 Z2946 57),Z4735⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6848,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z1909,Z3427,Z4964⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),Z7059,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,Z2255,Z3739,Z5361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5429,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1270 121),(R Z7161 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 (R u110 Z2393 110) 126),Z3818⟩,⟨⟨(R u71 Z363 71),(R (R Z5624 u96 96) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1440 84),(R Z7774 u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2674,(R Z4428 u96 96)⟩,⟨⟨Z560,(R Z5810 u127 127),Z560,Z560⟩,(R (R Z1788 u3 3) u39 39),(R u57 Z3034 57),Z4811⟩,⟨⟨Z908,Z6884,Z908,Z908⟩,(R (R Z2053 u8 8) u39 39),Z3566,(R Z5053 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5472 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7298,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2459,Z3976⟩,⟨⟨(R u65 Z431 65),(R Z5647 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,Z7831,Z1560,Z1560⟩,(R (R Z2769 u118 118) u125 125),Z4584⟩,⟨⟨(R Z598 u108 108),Z6713,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1819,(R (R (R Z3120 u108 108) u122 122) u128 128),Z4838⟩,⟨⟨(R u84 Z1010 84),Z6900,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R Z2161 u46 46) u58 58),Z3614,(R (R Z5246 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5532,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1381,Z7571,Z1381,Z1381⟩,(R u121 Z2550 121),(R Z4120 u127 127)⟩,⟨⟨Z487,Z5696,Z487,Z487⟩,(R u1 Z1672 1),(R (R Z2877 u87 87) u127 127),(R Z4692 u127 127)⟩,⟨⟨Z679,Z6806,Z679,Z679⟩,Z1835,Z3326,(R Z4902 u127 127)⟩,⟨⟨(R Z1075 u87 87),(R Z7012 u108 108),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R Z2238 u108 108),Z3694,(R Z5343 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5606 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1406,(R Z7650 u116 116),Z1406,Z1406⟩,Z2623,Z4350⟩,⟨⟨(R Z540 u79 79),Z5766,(R Z540 u79 79),(R Z540 u79 79)⟩,Z1734,(R u121 Z2956 121),(R Z4750 u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z6852 u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1922,Z3441,(R Z4981 u96 96)⟩,⟨⟨(R u23 (R u7 Z1143 7) 23),Z7072,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,Z2262,Z3757,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5434 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1277 121),Z7173,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2402,Z3835⟩,⟨⟨(R Z386 u104 104),(R Z5630 u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7798 u104 104),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2692 u20 20),(R Z4444 u96 96)⟩,⟨⟨Z564,Z5826,Z564,Z564⟩,Z1794,(R u121 Z3058 121),(R Z4825 u127 127)⟩,⟨⟨(R u84 Z945 84),Z6888,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u57 Z2095 57),Z3572,Z5206⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5498 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1358,Z7334,Z1358,Z1358⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z4000 u96 96)⟩,⟨⟨Z453,(R (R Z5651 u96 96) u127 127),Z453,Z453⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z7849 u108 108) u116 116),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,Z2827,Z4628⟩,⟨⟨Z635,Z6740,Z635,Z635⟩,Z1823,(R u64 Z3220 64),Z4847⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6937,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2194,Z3642,(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z5586 u127 127),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1388,Z7588,Z1388,Z1388⟩,Z2576,Z4224⟩,⟨⟨Z491,Z5703,Z491,Z491⟩,(R u65 Z1695 65),Z2897,Z4704⟩,⟨⟨Z770,Z6817,Z770,Z770⟩,Z1848,Z3353,(R Z4936 u127 127)⟩,⟨⟨Z1088,Z7037,Z1088,Z1088⟩,Z2244,Z3710,(R Z5347 u96 96)⟩⟩,⟨⟨⟨Z295,(R Z5610 u96 96),Z295,Z295⟩,⟨(R Z1415 u20 20),(R Z7658 u116 116),(R Z1415 u20 20),(R Z1415 u20 20)⟩,Z2655,Z4364⟩,⟨⟨(R Z545 u79 79),Z5777,(R Z545 u79 79),(R Z545 u79 79)⟩,Z1750,(R u121 Z2963 121),Z4774⟩,⟨⟨(R u65 Z856 65),(R Z6858 u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1931,Z3451,Z5000⟩,⟨⟨(R u23 (R u7 Z1149 7) 23),(R Z7102 u104 104),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,(R (R Z2320 u46 46) u61 61),Z3778,(R Z5381 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5440 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7232,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R Z2423 u15 15) u39 39),Z3859⟩,⟨⟨(R u65 Z415 65),(R Z5635 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z7810 u104 104) u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2741 u54 54) u61 61),(R Z4464 u96 96)⟩,⟨⟨Z574,(R Z5849 u127 127),Z574,Z574⟩,Z1803,(R u64 Z3077 64),(R Z4829 u96 96)⟩,⟨⟨(R u84 Z997 84),Z6892,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2125 121),Z3585,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5508 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1368,(R Z7366 u108 108),Z1368,Z1368⟩,(R u57 Z2518 57),Z4060⟩,⟨⟨Z472,Z5660,Z472,Z472⟩,(R (R (R Z1605 u79 79) u87 87) u127 127),Z2852,Z4644⟩,⟨⟨Z652,Z6755,Z652,Z652⟩,Z1827,(R u64 (R u62 Z3268 62) 64),(R Z4867 u127 127)⟩,⟨⟨(R u23 Z1034 23),(R Z6978 u108 108),(R u23 Z1034 23),(R u23 Z1034 23)⟩,Z2226,Z3649,(R Z5314 u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5592 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1392,Z7615,Z1392,Z1392⟩,(R (R Z2586 u54 54) u58 58),Z4260⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5730,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,(R u65 Z1703 65),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z4720 u127 127)⟩,⟨⟨Z797,Z6839,Z797,Z797⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),Z3375,(R Z4951 u127 127)⟩,⟨⟨(R Z1125 u118 118),Z7044,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2250,Z3718,(R (R Z5351 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5615 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1423,Z7734,Z1423,Z1423⟩,(R Z2660 u116 116),Z4392⟩,⟨⟨Z549,Z5784,Z549,Z549⟩,Z1759,(R u57 Z3020 57),(R Z4786 u96 96)⟩,⟨⟨(R u84 Z892 84),(R Z6864 u104 104),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1973 u104 104) u118 118),Z3471,Z5019⟩,⟨⟨(R u84 Z1221 84),(R Z7135 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u126 (R u110 Z2377 110) 126),Z3784,(R Z5411 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16703 ok16703)
