import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s24335 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452897726488) (lf 90117) (lf 90117)) (node (lf 2214830105) (lf 1117021364139409484) (lf 2214830105) (lf 2214830105)) (node (lf 55530505183301) (lf 7231844337501482516506) (lf 55530505183301) (lf 55530505183301)) (lf 9076870068535266394278)) (node (node (lf 1155211) (lf 16644137032) (lf 1155211) (lf 1155211)) (node (lf 32438747504683) (lf 7453151213295266594824) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 8560199078488010473528) (lf 1679437) (lf 1679437)) (lf 1108019663920054450)) (node (node (lf 11879587985) (lf 12214255640) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409680) (lf 7674701293364533772296) (lf 97318457409680) (lf 97318457409680)) (lf 8043744303020015894674) (lf 3244315)) (node (node (lf 31338296188937) (lf 1008918478797242420) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622839) (lf 7453160227091591118868) (lf 16711622839) (lf 16711622839)) (lf 1794263) (lf 3473749))) (node (node (node (lf 1204359) (lf 136349911965724) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 1053965472469172310) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 7305676353091263610912) (lf 1630279) (lf 1630279)) (lf 1630363545429098570)) (node (node (lf 112710479093893) (lf 14630838362) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695816810634) (lf 6125012661583527231496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 8707854109071898132676) (lf 16577781943)) (node (node (lf 14161240211) (lf 14630469656) (lf 14161240211) (lf 14161240211)) (node (lf 169328549208114) (lf 6272559594774731063308) (lf 169328549208114) (lf 169328549208114)) (lf 65426780905495) (lf 3162411)) (node (node (lf 8043618171440365453450) (lf 1008908583326662710) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844221082) (lf 7010483405318030360596) (lf 855787295844221082) (lf 855787295844221082)) (lf 6778806307) (lf 3506533))) (node (node (node (lf 9463472261) (lf 12080021515) (lf 9463472261) (lf 9463472261)) (node (lf 1876101) (lf 128658296356966) (lf 1876101) (lf 1876101)) (node (lf 44535120453701) (lf 8781695102167609573408) (lf 44535120453701) (lf 44535120453701)) (lf 15906726093)) (node (node (lf 1187975) (lf 136354878021734) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 6272640657369000624136) (lf 130303739125901) (lf 130303739125901)) (lf 16040730831) (lf 3187075)) (node (node (lf 117110136348821) (lf 1008905283046899740) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680295) (lf 6272586616372495335436) (lf 34638307680295) (lf 34638307680295)) (lf 16711950551) (lf 3359031)) (node (node (lf 103914386186389) (lf 16644489270) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325111) (lf 7305604289999667413014) (lf 12819325111) (lf 12819325111)) (lf 195720049893474) (lf 3473779))) (node (node (node (lf 1237127) (lf 136351656763446) (lf 1237127) (lf 1237127)) (node (lf 1908903) (lf 6493884492663606050824) (lf 1908903) (lf 1908903)) (node (lf 58829979639883) (lf 8560226092389193351210) (lf 58829979639883) (lf 58829979639883)) (lf 16040911023)) (node (node (lf 2214731789) (lf 1026906483658555416) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 7674611221371986198536) (lf 7449600047) (lf 7449600047)) (lf 123159329751184) (lf 3293453)) (node (node (lf 100615985488019) (lf 1035951070067343388) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 6789194529629104635916) (lf 135802505322663) (lf 135802505322663)) (lf 990912328639266970) (lf 3260743)) (node (node (lf 4228128799) (lf 14362001480) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 7674674279463350894614) (lf 1597507) (lf 1597507)) (lf 61029808136231) (lf 98965106622488)))) (node (node (node (node (lf 155659) (lf 16644104216) (lf 155659) (lf 155659)) (node (lf 88521290514576) (lf 1008926177526235220) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840311491) (lf 7305703371390492999706) (lf 125907840311491) (lf 125907840311491)) (lf 9076870067985174806694)) (node (node (lf 1155085) (lf 123159530496084) (lf 1155085) (lf 1155085)) (node (lf 58827831861283) (lf 6124994647185017716744) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388872717) (lf 7674728344649111994430) (lf 44535388872717) (lf 44535388872717)) (lf 2007221)) (node (node (lf 1204243) (lf 116553870278680) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 7674728314962298044424) (lf 3959873587) (lf 3959873587)) (lf 1531270608053633044) (lf 3375389)) (node (node (lf 50031738740763) (lf 116560312827956) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 6125012668180596998164) (lf 34638576050203) (lf 34638576050203)) (lf 1761439) (lf 3408215))) (node (node (node (lf 1335435) (lf 136350985707564) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 1026943874973335642) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 7231952427191074488352) (lf 56630687883331) (lf 56630687883331)) (lf 130307900334251)) (node (node (lf 7527046280383705464964) (lf 1835143) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 7010456377123196321800) (lf 26941055131661) (lf 26941055131661)) (lf 8707854107422429315212) (lf 16712016057)) (node (node (lf 29139004497941) (lf 1835032) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622771) (lf 7231790286609372577804) (lf 12416622771) (lf 12416622771)) (lf 1761491) (lf 3440941)) (node (node (lf 18143888236557) (lf 1117004869988352054) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107381) (lf 7674566191972782178324) (lf 12685107381) (lf 12685107381)) (lf 15504023779) (lf 3309929))) (node (node (node (lf 10000375941) (lf 837769595577647158) (lf 10000375941) (lf 10000375941)) (node (lf 30239724199971) (lf 1103490769484300296) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453641) (lf 8781478932684030279718) (lf 44535120453641) (lf 44535120453641)) (lf 15906480301)) (node (node (lf 1302667) (lf 136355146457194) (lf 1302667) (lf 1302667)) (node (lf 15906218125) (lf 7231871349203642138632) (lf 15906218125) (lf 15906218125)) (lf 1695943) (lf 3514795)) (node (node (lf 954862087519248530) (lf 100066027552796) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424633159703) (lf 7305604284502109274124) (lf 65424633159703) (lf 65424633159703)) (lf 16644833494) (lf 3359035)) (node (node (lf 103914654638221) (lf 116560715481146) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819292319) (lf 7305631311597431685142) (lf 12819292319) (lf 12819292319)) (lf 128108474425541) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 963872583899070522) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416508041) (lf 7305541231908302716936) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 7305793455477668479024) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 811091)) (node (node (lf 3288473609) (lf 819749693805658136) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 7231916385199915925512) (lf 16040468655) (lf 16040468655)) (lf 6107603027) (lf 3260687)) (node (node (lf 963870385950048390) (lf 128653330300956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 7453313345080875483148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832853149) (lf 3162443)) (node (node (lf 10805829787) (lf 15301640264) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 7453367393773962166294) (lf 13356277955) (lf 13356277955)) (lf 135805726957799) (lf 102263909990424)))) (node (node (node (node (lf 548883) (lf 837755301926486044) (lf 548883) (lf 548883)) (node (lf 123156108132496) (lf 15034122324) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840311429) (lf 7453376403172240179226) (lf 125907840311429) (lf 125907840311429)) (lf 197919140266056)) (node (node (lf 81000833945388945089052676) (lf 123159664713814) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 7010438362724686807048) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886871749) (lf 8560226103384309628990) (lf 130305886871749) (lf 130305886871749)) (lf 2040055)) (node (node (lf 10134659219) (lf 963886874261880856) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8560181037701221892104) (lf 12148170899) (lf 12148170899)) (lf 14295916693) (lf 3244321)) (node (node (lf 102815008792731) (lf 1053965470187470900) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 7231817312605183361044) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1843361) (lf 3359067))) (node (node (node (lf 1597603) (lf 954862086377865268) (lf 1597603) (lf 1597603)) (node (lf 1482915) (lf 125358956118106) (lf 1482915) (lf 1482915)) (node (lf 98531217821735768159698950) (lf 7305766425083811184672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407411765419)) (node (node (lf 385041) (lf 16644833419) (lf 385041) (lf 385041)) (node (lf 164929965760524) (lf 6125039683181291503624) (lf 164929965760524) (lf 164929965760524)) (lf 5436465223) (lf 1941693)) (node (node (lf 46732801187861) (lf 1053968763756265496) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 8559955859918876213260) (lf 103916265447573) (lf 103916265447573)) (lf 16577650887) (lf 3178801)) (node (node (lf 1279039888305635340) (lf 1008926175512969270) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058205) (lf 7674674278363839266836) (lf 12685058205) (lf 12685058205)) (lf 15772475619) (lf 3539307))) (node (node (node (lf 13221666949) (lf 963870384875814966) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1103490773510832196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 7674737338654227218470) (lf 57729259970569) (lf 57729259970569)) (lf 13503516619794991923246)) (node (node (lf 1433735) (lf 2031755) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8560036922513145774088) (lf 3288719399) (lf 3288719399)) (lf 12396576851988690042896) (lf 3227913)) (node (node (lf 30238650343447) (lf 112160655638556) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 6789122472035066576908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 190221619183690) (lf 3277119)) (node (node (lf 8117288054694580748428) (lf 125356808634426) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516153) (lf 8781370837496880168982) (lf 516153) (lf 516153)) (lf 15638241477) (lf 3383707))) (node (node (node (lf 9740205143287027277830) (lf 116557561364552) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1908913) (lf 5682263782215928414216) (lf 1908913) (lf 1908913)) (node (lf 129206375243971) (lf 7305793459875714990136) (lf 129206375243971) (lf 129206375243971)) (lf 2007267)) (node (node (lf 5436219409) (lf 98960878764056) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 7010591485112017682440) (lf 12819226791) (lf 12819226791)) (lf 14430150867) (lf 3195157)) (node (node (lf 13745439023113) (lf 1116994973712465964) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 7674737324360576057356) (lf 1515577) (lf 1515577)) (lf 14832804045) (lf 3490125)) (node (node (lf 10671579287) (lf 2031688) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 7674737329858134196246) (lf 13624729795) (lf 13624729795)) (lf 131407143526599) (lf 116557292929048)))) (node (node (node (node (lf 1138821) (lf 981870490002604060) (lf 1138821) (lf 1138821)) (node (lf 3422871587) (lf 1117021364676280404) (lf 3422871587) (lf 3422871587)) (node (lf 1026932878448541828) (lf 7305658338692754096160) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16712016101)) (node (node (lf 95118293082253) (lf 14362402902) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167055019) (lf 7674521149379438624776) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306155323589) (lf 8560226106682844512324) (lf 130306155323589) (lf 130306155323589)) (lf 2023655)) (node (node (lf 10403111059) (lf 123159664312344) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 5534689831825006821388) (lf 12550824099) (lf 12550824099)) (lf 14295802005) (lf 3227943)) (node (node (lf 120409073868947) (lf 126455917625396) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 6125039689778361270292) (lf 105015911276699) (lf 105015911276699)) (lf 15101206689) (lf 3318163))) (node (node (node (lf 1409359877) (lf 123157383012404) (lf 1409359877) (lf 1409359877)) (node (lf 1417349) (lf 15436873830) (lf 1417349) (lf 1417349)) (node (lf 1035941177349128326) (lf 8560172043696106668064) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1071986469458493610)) (node (node (lf 647199) (lf 136354743804004) (lf 647199) (lf 647199)) (node (lf 12684992683) (lf 7231844327605877866504) (lf 12684992683) (lf 12684992683)) (lf 7449731143) (lf 2023615)) (node (node (lf 117108525670547) (lf 2031640) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 7305586270103599759372) (lf 1499191) (lf 1499191)) (lf 16577650887) (lf 3424565)) (node (node (lf 88521223397517) (lf 15033876534) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341815) (lf 7674737328758622568468) (lf 4228341815) (lf 4228341815)) (lf 15772442787) (lf 3342703))) (node (node (node (lf 188423) (lf 1026920779659116598) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 5682227753418909384712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 8560118005998136262698) (lf 50033081294923) (lf 50033081294923)) (lf 131407411994831)) (node (node (lf 1695919) (lf 954848888546885656) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 7010528434717234380808) (lf 4228243499) (lf 4228243499)) (lf 123709085556881) (lf 3178765)) (node (node (lf 84022336846697872777953286) (lf 1117010365801742364) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 7453205258689818394636) (lf 101717107859607) (lf 101717107859607)) (lf 14832853195) (lf 3457347)) (node (node (lf 8117414157133615890572) (lf 13690830920) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 3825606689) (lf 7010591492808599076886) (lf 3825606689) (lf 3825606689)) (lf 61029942616135) (lf 16644104203))) (node (node (node (lf 106507) (lf 1105992) (lf 106507) (lf 106507)) (node (lf 15637881009) (lf 6789068426640514777096) (lf 15637881009) (lf 15637881009)) (node (lf 8043708269824413548682) (lf 7674737348549831868472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023603)) (node (node (lf 14026940557) (lf 12080021528) (lf 14026940557) (lf 14026940557)) (node (lf 3288719405) (lf 8560117987306438590472) (lf 3288719405) (lf 3288719405)) (lf 14430134467) (lf 3277079)) (node (node (lf 31337759301641) (lf 100067638165556) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639449) (lf 6272568606372032331796) (lf 3825639449) (lf 3825639449)) (lf 1843419) (lf 3293521)) (node (node (lf 1302679) (lf 1008926176989364300) (lf 1302679) (lf 1302679)) (node (lf 15235375299) (lf 6125039693076896153626) (lf 15235375299) (lf 15235375299)) (lf 135805726941351) (lf 117653515730955))))) (node (node (node (node (node (lf 155653) (lf 126453166161944) (lf 155653) (lf 155653)) (node (lf 10625473221738958618640) (lf 16644669516) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042054213) (lf 7305631313796454940698) (lf 55531042054213) (lf 55531042054213)) (lf 8781695141208057757862)) (node (node (lf 1269899) (lf 13690830859) (lf 1269899) (lf 1269899)) (node (lf 32438613270563) (lf 7674512142180183867400) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921925) (lf 8560226100085774745656) (lf 44535388921925) (lf 44535388921925)) (lf 2040053)) (node (node (lf 14027071633) (lf 123157785034776) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8560145008904202862600) (lf 1466419) (lf 1466419)) (lf 1744981) (lf 3277083)) (node (node (lf 10330428900450345598996) (lf 1117004869854134324) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622837) (lf 7674521155976508391444) (lf 16711622837) (lf 16711622837)) (lf 1794255) (lf 3490133))) (node (node (node (lf 1335431) (lf 1035922481624170540) (lf 1335431) (lf 1335431)) (node (lf 1859747) (lf 15034138710) (lf 1859747) (lf 1859747)) (node (lf 47833655337027) (lf 6789194540624220913696) (lf 47833655337027) (lf 47833655337027)) (lf 1630363545429098538)) (node (node (lf 112711552966797) (lf 136354072682586) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 6272586614173472079880) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8117504253868195217548) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 136354072313880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112869908) (lf 6493920523659648335884) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1540295949585891398) (lf 3195179)) (node (node (lf 8043618172539877081226) (lf 1116994974383554614) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844155546) (lf 7231844334202947633172) (lf 855787295844155546) (lf 855787295844155546)) (lf 7181492323) (lf 3539301))) (node (node (node (lf 10000343173) (lf 12080734260) (lf 10000343173) (lf 10000343173)) (node (lf 15369412741) (lf 16644882534) (lf 15369412741) (lf 15369412741)) (node (lf 57729259987013) (lf 7305739406784581795878) (lf 57729259987013) (lf 57729259987013)) (lf 15906726061)) (node (node (lf 1302673) (lf 15704580202) (lf 1302673) (lf 1302673)) (node (lf 11879686285) (lf 6494001586253917896712) (lf 11879686285) (lf 11879686285)) (lf 13893198023) (lf 3195139)) (node (node (lf 117110136283269) (lf 8486313007608072929308) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 6789095450437302304780) (lf 30239992635415) (lf 30239992635415)) (lf 16711950549) (lf 3408183)) (node (node (lf 103914386186381) (lf 12482838586) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 6272613643467817746454) (lf 12819325103) (lf 12819325103)) (lf 1603338648727339076) (lf 3506547))) (node (node (node (lf 1368199) (lf 136351656796214) (lf 1368199) (lf 1368199)) (node (lf 12416589991) (lf 6789032397843495747592) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 7231952435987167510576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1076488969238724782)) (node (node (lf 3288473613) (lf 1035913683047514136) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 8560054936911655288840) (lf 11879702699) (lf 11879702699)) (lf 123159329734800) (lf 3162383)) (node (node (lf 118209782145171) (lf 15033663516) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 7305703363693911605260) (lf 135801968320663) (lf 135801968320663)) (lf 15101305051) (lf 3293511)) (node (node (lf 2080595991) (lf 123159932780616) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 8560117995003019984918) (lf 4765294659) (lf 4765294659)) (lf 108203214782563847118798918) (lf 98965375057944)))) (node (node (node (node (lf 286731) (lf 810733698323546123) (lf 286731) (lf 286731)) (node (lf 1008894837821505680) (lf 119860995244116) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377182403) (lf 7305739400187512029210) (lf 125908377182403) (lf 125908377182403)) (lf 1908841)) (node (node (lf 42333143932933) (lf 1035944471588290644) (lf 42333143932933) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 6272568599774962565128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 8560172060188781084734) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986798679)) (node (node (lf 1543675923) (lf 589848) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 8560172030501967134728) (lf 12282405043) (lf 12282405043)) (lf 186922681532436) (lf 3440925)) (node (node (lf 85231410240267290920763402) (lf 117659824472116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 6272586620770541846548) (lf 32439015923739) (lf 32439015923739)) (lf 1008926177661403294) (lf 3424599))) (node (node (node (lf 1597579) (lf 98965375221812) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 1053965472737607770) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 7305739403486046912544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 130307900137643)) (node (node (lf 7527046286980976582794) (lf 1835019) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 164929965760554) (lf 7231817306008113594376) (lf 164929965760554) (lf 164929965760554)) (lf 8707854109071898083468) (lf 1121531563521933496)) (node (node (lf 46731190542357) (lf 16644833304) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058227) (lf 7305577262904345001996) (lf 12685058227) (lf 12685058227)) (lf 14430134471) (lf 3457325)) (node (node (lf 15944730714125) (lf 1008922876978036790) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 8560009907512451268628) (lf 12685107373) (lf 12685107373)) (lf 15772459235) (lf 3441003))) (node (node (node (lf 1155205) (lf 100064618414134) (lf 1155205) (lf 1155205)) (node (lf 10846928735012479320070) (lf 1103509461182251016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259986953) (lf 7305793449980110340134) (lf 57729259986953) (lf 57729259986953)) (lf 1067481769849749676)) (node (node (lf 1433739) (lf 2031623) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 7305658325498614562824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16040714439) (lf 3547567)) (node (node (lf 954862087049461892) (lf 1008908581581832220) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93694038668630720082395158) (lf 7674539165976971395084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16644833492) (lf 3391803)) (node (node (lf 121506840682637) (lf 1008926175781404730) (lf 121506840682637) (lf 121506840682637)) (node (lf 860289795624386718) (lf 7453205264187376533526) (lf 860289795624386718) (lf 860289795624386718)) (lf 130307497681093) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 981886979388424203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 7453115184498247565320) (lf 15637733513) (lf 15637733513)) (node (lf 113813212455107) (lf 7674728336952530599984) (lf 113813212455107) (lf 113813212455107)) (lf 811059)) (node (node (lf 5435957257) (lf 11543085080) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 7305703361494888349704) (lf 11745452199) (lf 11745452199)) (lf 5704933443) (lf 3293455)) (node (node (lf 963870386419851398) (lf 16644276252) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 7674674273965792755724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101305045) (lf 3195211)) (node (node (lf 10805829783) (lf 136354743484488) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 7674728322658879438870) (lf 13624713411) (lf 13624713411)) (lf 131407277777095) (lf 9060286488)))) (node (node (node (node (lf 548899) (lf 954848888546885643) (lf 548899) (lf 548899)) (node (lf 123156108116112) (lf 125358553464916) (lf 123156108116112) (lf 123156108116112)) (node (lf 125908377182341) (lf 7674737332057157451802) (lf 125908377182341) (lf 125908377182341)) (lf 136904835916005)) (node (node (lf 81000834017446539126980612) (lf 123159664312331) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 7231799291609604079624) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 7674737355146901635140) (lf 112713566560397) (lf 112713566560397)) (lf 16712130791)) (node (node (lf 10403094675) (lf 123159530078232) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 8781541966586139164680) (lf 12550856883) (lf 12550856883)) (lf 117112149942421) (lf 3277089)) (node (node (lf 102814874558611) (lf 15033860148) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559979) (lf 7305604288900155785236) (lf 105016045559979) (lf 105016045559979)) (lf 15101206689) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 963869285364187188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1876131) (lf 128657491050586) (lf 1876131) (lf 1876131)) (node (lf 127007486173379) (lf 8560145022098342395936) (lf 127007486173379) (lf 127007486173379)) (lf 129207851638955)) (node (node (lf 647185) (lf 15301640203) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 6493974564656153624584) (lf 11879686315) (lf 11879686315)) (lf 7449747535) (lf 1810621)) (node (node (lf 83418980732527781374738436) (lf 15435874328) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622741) (lf 8781316788803793485836) (lf 12416622741) (lf 12416622741)) (lf 14430036119) (lf 3309873)) (node (node (lf 1279038238836817932) (lf 119858981978166) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12684992669) (lf 7305793440084505690132) (lf 12684992669) (lf 12684992669)) (lf 15504007363) (lf 3244399))) (node (node (node (lf 1613957) (lf 981884780365135883) (lf 1613957) (lf 1613957)) (node (lf 12282290339) (lf 1103496271203270726) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874249) (lf 8560226090190170095654) (lf 57729796874249) (lf 57729796874249)) (lf 1648378493627121710)) (node (node (lf 1695879) (lf 819740897712504856) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 8781397851398063046664) (lf 4228259887) (lf 4228259887)) (lf 12396576851988690042896) (lf 3260681)) (node (node (lf 47830836387863) (lf 1008922875233206300) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 7010483400919983849484) (lf 101717107957927) (lf 101717107957927)) (lf 190221619183642) (lf 3309887)) (node (node (lf 8117414157133615939732) (lf 128655343566906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228259873) (lf 7305658333195195957270) (lf 4228259873) (lf 4228259873)) (lf 15906676933) (lf 9059893259))) (node (node (node (lf 9731907717) (lf 117657073008712) (lf 9731907717) (lf 9731907717)) (node (lf 1515657) (lf 5903624711100845686792) (lf 1515657) (lf 1515657)) (node (lf 129207314784459) (lf 7453367412465659838520) (lf 129207314784459) (lf 129207314784459)) (lf 2007251)) (node (node (lf 9731940489) (lf 963869282075574296) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 7231952413996934955016) (lf 16040452263) (lf 16040452263)) (lf 14698586323) (lf 3162391)) (node (node (lf 31337759301653) (lf 11543314476) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 8560181039900245147660) (lf 3825655861) (lf 3825655861)) (lf 14832803997) (lf 3539277)) (node (node (lf 12819095707) (lf 1008922878454431820) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 8560181045397803286550) (lf 14161600707) (lf 14161600707)) (lf 131407143526567) (lf 116553869885451)))) (node (node (node (node (lf 1204357) (lf 123155771523083) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 16644735060) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276495052932) (lf 7674593220167616217120) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136355080093924)) (node (node (lf 112710479126669) (lf 136353804247126) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167022243) (lf 8559964864919107715080) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 8781695121958818873412) (lf 114912724033677) (lf 114912724033677)) (lf 2023639)) (node (node (lf 12013723795) (lf 14362001432) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 5682263784414951669772) (lf 12550824083) (lf 12550824083)) (lf 9003002017000365523092) (lf 3260711)) (node (node (lf 6862900449933387776138) (lf 128654940913716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911211163) (lf 6272613642368306118676) (lf 105015911211163) (lf 105015911211163)) (lf 1859683) (lf 3514795))) (node (node (node (lf 4630585349) (lf 1026919680147488820) (lf 4630585349) (lf 4630585349)) (node (lf 1876141) (lf 15705309290) (lf 1876141) (lf 1876141)) (node (lf 1035945575395639430) (lf 7674737335355692335136) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1062978719843958954)) (node (node (lf 647215) (lf 15435874315) (lf 647215) (lf 647215)) (node (lf 11611234445) (lf 7305631303900850290696) (lf 11611234445) (lf 11611234445)) (lf 14027448523) (lf 1958079)) (node (node (lf 117110136283283) (lf 1116987276057215004) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930791) (lf 7453160222693544607756) (lf 34638441930791) (lf 34638441930791)) (lf 14430036119) (lf 3473717)) (node (node (lf 103914654638235) (lf 125356540198966) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228341791) (lf 8560181044298291658772) (lf 4228341791) (lf 4228341791)) (lf 8634112179769926238370) (lf 3482023))) (node (node (node (lf 319495) (lf 1035927978913873974) (lf 319495) (lf 319495)) (node (lf 1450151) (lf 5903588682303826657288) (lf 1450151) (lf 1450151)) (node (lf 50032947060803) (lf 8560172049193664806954) (lf 50032947060803) (lf 50032947060803)) (lf 16040943823)) (node (node (lf 7600842271574581133446) (lf 963856087935844376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 7231889363602151653384) (lf 7449468971) (lf 7449468971)) (lf 123159329751244) (lf 3195149)) (node (node (lf 84023517438318590189256710) (lf 1008926173768138780) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669479) (lf 7674566187574735667212) (lf 135802102669479) (lf 135802102669479)) (lf 14698569931) (lf 3162439)) (node (node (lf 1302559) (lf 136353132675144) (lf 1302559) (lf 1302559)) (node (lf 466993) (lf 7231952421693516349462) (lf 466993) (lf 466993)) (lf 61029942616103) (lf 85770966892568))) (node (node (node (lf 221195) (lf 589835) (lf 221195) (lf 221195)) (node (lf 15637880969) (lf 7010429355525432049672) (lf 15637880969) (lf 15637880969)) (node (lf 8634004080183119200394) (lf 8560181064089500958776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1859795)) (node (node (lf 10805715081) (lf 954863182198259736) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879504) (lf 7231979435594699227144) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14430134419) (lf 3293463)) (node (node (lf 18143619751945) (lf 1008908583192444980) (lf 18143619751945) (lf 18143619751945)) (node (lf 1405154423445291032) (lf 6789077440436839301140) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1843415) (lf 3342673)) (node (node (lf 1564831) (lf 1053965471798083660) (lf 1564831) (lf 1564831)) (node (lf 8338874188302428700867) (lf 6272613645666841002010) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143297191) (lf 15033491480))))) (node (node (node (node (node (lf 286725) (lf 1105944) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 117661971955796) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 7674566195271317061658) (lf 55531042086981) (lf 55531042086981)) (lf 9076843046387410583718)) (node (node (lf 1400971) (lf 963886874261880843) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 8559955857719852957704) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 8781695115361749106744) (lf 44535388921869) (lf 44535388921869)) (lf 2007269)) (node (node (lf 14027202705) (lf 12482723864) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 7305793433487435923464) (lf 3691421747) (lf 3691421747)) (lf 186922681647172) (lf 3293467)) (node (node (lf 1269787) (lf 1008922876843819060) (lf 1269787) (lf 1269787)) (node (lf 136351858475188) (lf 8559964871516177481748) (lf 136351858475188) (lf 136351858475188)) (lf 1794207) (lf 3539285))) (node (node (node (lf 1597575) (lf 1053936880133685292) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 125358687682646) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 7305703374689027883040) (lf 47834058006599) (lf 47834058006599)) (lf 1630361895557480490)) (node (node (lf 6346382602072256233604) (lf 136354072715354) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 6493947543058389352456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8707800064226900869260) (lf 16712130793)) (node (node (lf 1220629) (lf 125359358771224) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869908) (lf 6789068428839538032652) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1540295949585891350) (lf 3260715)) (node (node (lf 1286173) (lf 12214403126) (lf 1286173) (lf 1286173)) (node (lf 846779546229620890) (lf 7305631310497920057364) (lf 846779546229620890) (lf 846779546229620890)) (lf 6913024067) (lf 3457383))) (node (node (node (lf 1122437) (lf 136351522545716) (lf 1122437) (lf 1122437)) (node (lf 1026919682631024772) (lf 16644915306) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 40136939708425) (lf 7674674288259443916838) (lf 40136939708425) (lf 40136939708425)) (lf 15906676941)) (node (node (lf 1433745) (lf 15704342539) (lf 1433745) (lf 1433745)) (node (lf 103915728511117) (lf 6789149491433807593480) (lf 103915728511117) (lf 103915728511117)) (lf 1695947) (lf 3252619)) (node (node (lf 810733704834072708) (lf 98966515908636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307581975) (lf 7010456379322219577356) (lf 34638307581975) (lf 34638307581975)) (lf 15034138836) (lf 3522871)) (node (node (lf 103914654638229) (lf 136351924682810) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819325087) (lf 6789122477532624715798) (lf 12819325087) (lf 12819325087)) (lf 195719848542276) (lf 3539315))) (node (node (node (lf 1630343) (lf 102263910105146) (lf 1630343) (lf 1630343)) (node (lf 11879637129) (lf 7010393326728413020168) (lf 11879637129) (lf 11879637129)) (node (lf 99740291179273090748661770) (lf 7674674293757002055728) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974947)) (node (node (lf 5435957261) (lf 10469212184) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 6789194527430081380360) (lf 11879702695) (lf 11879702695)) (lf 1728595) (lf 3211535)) (node (node (lf 819742003734659206) (lf 136354475507740) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 7231952416195958210572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832853205) (lf 3342663)) (node (node (lf 4228112411) (lf 14630469704) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 8560145016600784257046) (lf 5033746499) (lf 5033746499)) (lf 131407277777123) (lf 100064618266648)))) (node (node (node (node (lf 548875) (lf 810733704162213916) (lf 548875) (lf 548875)) (node (lf 123156108132508) (lf 1117012568583127124) (lf 123156108132508) (lf 123156108132508)) (node (lf 125908377247941) (lf 7305793443383040573466) (lf 125908377247941) (lf 125908377247941)) (lf 57731273498697)) (node (node (lf 42334217805837) (lf 14228185172) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 6493929528659879837704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 7674737351848366751806) (lf 114912724082885) (lf 114912724082885)) (lf 7986798647)) (node (node (lf 1812111379) (lf 13690830872) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 7453376393276635529224) (lf 12550840499) (lf 12550840499)) (lf 14832804051) (lf 3490077)) (node (node (lf 85232590831888008332066826) (lf 1008926175378751540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 6789095454835348815892) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1843421) (lf 3473751))) (node (node (node (lf 1335443) (lf 954862086109429812) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 15034171482) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 7674674284960909033504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411962059)) (node (node (lf 7527046286980775231620) (lf 1835147) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458380) (lf 7305604282303086018568) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1695823) (lf 2007277)) (node (node (lf 29138736029701) (lf 15301640216) (lf 29138736029701) (lf 29138736029701)) (node (lf 103915996995733) (lf 7453151215494289850380) (lf 103915996995733) (lf 103915996995733)) (lf 1761479) (lf 3506477)) (node (node (lf 18143888187405) (lf 116560447045686) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 7231952420594004721684) (lf 12685107357) (lf 12685107357)) (lf 15369789635) (lf 3457387))) (node (node (node (lf 13221601413) (lf 100064886849590) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 1103463281961631756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 7674728331454972461094) (lf 57729796874309) (lf 57729796874309)) (lf 1957999)) (node (node (lf 1695883) (lf 2031751) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 7453232278088559411208) (lf 1433647) (lf 1433647)) (lf 1958095) (lf 3178761)) (node (node (lf 7822230220957683957892) (lf 954848888547246108) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 6125039685380314759180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1794139) (lf 3440955)) (node (node (lf 103914386137229) (lf 15033909306) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228325425) (lf 7674566193072293806102) (lf 4228325425) (lf 4228325425)) (lf 15369789637) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 136351925198906) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1515697) (lf 7674476113383164837896) (lf 1515697) (lf 1515697)) (node (lf 129206509478091) (lf 7674737344151785357360) (lf 129206509478091) (lf 129206509478091)) (lf 679987)) (node (node (lf 3288604689) (lf 136350984929304) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 7453277314084833198088) (lf 12819226795) (lf 12819226795)) (lf 6107619411) (lf 3326223)) (node (node (lf 7896026205551422750854) (lf 1116991675177533484) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 8560117989505461846028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305037) (lf 3244363)) (node (node (lf 12819112095) (lf 15435874376) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 8560172038198548529174) (lf 14161584323) (lf 14161584323)) (lf 131407277777063) (lf 9328721944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 126458065109076) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839618) (lf 8560181047596826542106) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 15638257893)) (node (node (lf 81000834017453136398098442) (lf 1026938372113596502) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129205167038635) (lf 7305586267904576503816) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 8560181070686570725444) (lf 130305886871693) (lf 130305886871693)) (lf 16712130775)) (node (node (lf 12013707411) (lf 1035944469373550616) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 7674755336560062316552) (lf 12282388643) (lf 12282388643)) (lf 14832804037) (lf 3162407)) (node (node (lf 120407060603027) (lf 136354475704372) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559963) (lf 7453178241490100633620) (lf 105016045559963) (lf 105016045559963)) (lf 15101305041) (lf 3473755))) (node (node (node (lf 1089541) (lf 963869282075574283) (lf 1089541) (lf 1089541)) (node (lf 15369412771) (lf 16644784218) (lf 15369412771) (lf 15369412771)) (node (lf 127008023044291) (lf 7305793446681575456800) (lf 127008023044291) (lf 127008023044291)) (lf 1071986469458690250)) (node (node (lf 253963) (lf 15301959780) (lf 253963) (lf 253963)) (node (lf 103915728511147) (lf 6789122469836043321352) (lf 103915728511147) (lf 103915728511147)) (lf 5302214727) (lf 134156258083004)) (node (node (lf 83418980840614172431630340) (lf 15704342552) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685058197) (lf 5682272791614206427148) (lf 12685058197) (lf 12685058197)) (lf 14430134471) (lf 3375413)) (node (node (lf 1279039888305586188) (lf 1117012566569861174) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 851282596235411612) (lf 7674728321559367811092) (lf 851282596235411612) (lf 851282596235411612)) (lf 15504007331) (lf 3285391))) (node (node (node (lf 1105927) (lf 123157517230134) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 5460866824533992112136) (lf 12282355879) (lf 12282355879)) (node (lf 12101532530700077023300) (lf 7305703380186586021930) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1648378493358686254)) (node (node (lf 1433759) (lf 85766739034136) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 6494019600652427411464) (lf 7449485359) (lf 7449485359)) (lf 1513254010252492816) (lf 3293449)) (node (node (lf 47832447000599) (lf 8486457122796149047324) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 7231844329804901122060) (lf 105015777091751) (lf 105015777091751)) (lf 190221619118106) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 16644522042) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516145) (lf 7305703369191469744150) (lf 516145) (lf 516145)) (lf 9003074085041039229124) (lf 117656804573195))) (node (node (node (lf 79174032212100) (lf 15033491528) (lf 79174032212100) (lf 79174032212100)) (node (lf 1908921) (lf 6124985639985762959368) (lf 1908921) (lf 1908921)) (node (lf 129206509461699) (lf 7674728341350577111096) (lf 129206509461699) (lf 129206509461699)) (lf 2023651)) (node (node (lf 10805715085) (lf 123157382332440) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 7305739390291907379208) (lf 16040583343) (lf 16040583343)) (lf 14295916739) (lf 3211543)) (node (node (lf 18143619768329) (lf 16644407340) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772813337) (lf 5682272796012252938260) (lf 31339772813337) (lf 31339772813337)) (lf 14832738461) (lf 3178833)) (node (node (lf 1302683) (lf 116561923440716) (lf 1302683) (lf 1302683)) (node (lf 15235342531) (lf 7674755344256643710998) (lf 15235342531) (lf 15235342531)) (lf 127008828350631) (lf 116557561364504)))) (node (node (node (node (lf 1335429) (lf 1035913685262712860) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 119861129461846) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 8560036935707285307424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925227)) (node (node (lf 112711552868493) (lf 136353804279894) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 8781325793804024987656) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 8560226107782356140102) (lf 130306155323533) (lf 130306155323533)) (lf 2023607)) (node (node (lf 14161207443) (lf 136353803845656) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 5903624713299868942348) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1761367) (lf 3309863)) (node (node (lf 8043492070650799079562) (lf 1117021362528796724) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 102816351084699) (lf 6493974571253223391252) (lf 102816351084699) (lf 102816351084699)) (lf 6913040483) (lf 3375461))) (node (node (node (lf 1409392645) (lf 1035926879402246196) (lf 1409392645) (lf 1409392645)) (node (lf 1482885) (lf 2031840) (lf 1482885) (lf 1482885)) (node (lf 1035945575865442438) (lf 8560181050895361425440) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1071985919098699946)) (node (node (lf 81605370723245044590002182) (lf 15436177510) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15906218155) (lf 7674566185375712411656) (lf 15906218155) (lf 15906218155)) (lf 14027448519) (lf 16510730430)) (node (node (lf 99516339626117) (lf 6715425576528734748700) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930775) (lf 7674521151578461880332) (lf 34638441930775) (lf 34638441930775)) (lf 15101255893) (lf 3506485)) (node (node (lf 121506840682651) (lf 128655075131446) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228309023) (lf 8560226080294565445652) (lf 4228309023) (lf 4228309023)) (lf 1876069) (lf 3359091))) (node (node (node (lf 581639) (lf 1035927979182309430) (lf 581639) (lf 581639)) (node (lf 1515687) (lf 6124949611188743929864) (lf 1515687) (lf 1515687)) (node (lf 58829979623499) (lf 7674737340853250474026) (lf 58829979623499) (lf 58829979623499)) (lf 16040943791)) (node (node (lf 1187857) (lf 981870486713761816) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 7305676339897124077576) (lf 4228243495) (lf 4228243495)) (lf 1008921229322190992) (lf 3244301)) (node (node (lf 84023517546408279848181766) (lf 119857237147676) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841255) (lf 7305658327697637818380) (lf 105015642841255) (lf 105015642841255)) (lf 14698569883) (lf 3211591)) (node (node (lf 2214846491) (lf 123159530078280) (lf 2214846491) (lf 2214846491)) (node (lf 466977) (lf 7305739397988488773654) (lf 466977) (lf 466977)) (lf 57731273252903) (lf 85763786211339))) (node (node (node (lf 352267) (lf 1138760) (lf 352267) (lf 352267)) (node (lf 1044936280432230536) (lf 7231790284410349322248) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8634058124478226456714) (lf 8781541992974418231352) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1859763)) (node (node (lf 11879456905) (lf 1026920777309929496) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 7305766411889671651336) (lf 11879702701) (lf 11879702701)) (lf 14698569923) (lf 3522841)) (node (node (lf 31338296188949) (lf 954862082686779444) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416639157) (lf 7010438369321756573716) (lf 12416639157) (lf 12416639157)) (lf 1843407) (lf 3375445)) (node (node (lf 1318945) (lf 15034056780) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 6789122479731647971354) (lf 1613893) (lf 1613893)) (lf 135805189808295) (lf 15032582155))))) (node (node (node (node (node (lf 548869) (lf 196619) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 1117010369559838804) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 7305658335394219212826) (lf 117111747289283) (lf 117111747289283)) (lf 9076870068535266164902)) (node (node (lf 1663115) (lf 981901273039798283) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 5903633718300100444168) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 7305793463174249873470) (lf 42336231399437) (lf 42336231399437)) (lf 2007253)) (node (node (lf 7674638256168252833928) (lf 136351924568088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 7453367386077380771848) (lf 3959857203) (lf 3959857203)) (lf 186922681647124) (lf 3326235)) (node (node (lf 50031738724379) (lf 8486457135990288580660) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 5903651739295679725588) (lf 1531963) (lf 1531963)) (lf 1761487) (lf 3359063))) (node (node (node (lf 1204363) (lf 11543085067) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 16644751446) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 7010591498306157215776) (lf 56630687899719) (lf 56630687899719)) (lf 131407546245291)) (node (node (lf 7526974222789667537028) (lf 126458870685798) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 6789095448238279049224) (lf 1417261) (lf 1417261)) (lf 8707854109071898132620) (lf 16712130745)) (node (node (lf 29138736029715) (lf 126458870415384) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328549208084) (lf 7010429357724455305228) (lf 169328549208084) (lf 169328549208084)) (lf 12618104419007622332438) (lf 3309867)) (node (node (lf 18143888236565) (lf 1008918478931460150) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 7453205263087864905748) (lf 855786745484361882) (lf 855786745484361882)) (lf 7181459523) (lf 3228009))) (node (node (node (lf 13221568645) (lf 136351522578484) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 1103478674856214536) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 8560118003799113007142) (lf 57729796874311) (lf 57729796874311)) (lf 15906676909)) (node (node (lf 1695889) (lf 136355146424426) (lf 1695889) (lf 1695889)) (node (lf 12684992653) (lf 7010510420318724866056) (lf 12684992653) (lf 12684992653)) (lf 16040714443) (lf 3318163)) (node (node (lf 954848892909928580) (lf 7822239228152575868956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65425170161703) (lf 7231817308207136849932) (lf 65425170161703) (lf 65425170161703)) (lf 16644751572) (lf 3178809)) (node (node (lf 121506840682645) (lf 1008922877246472250) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819292335) (lf 7010483406417541988374) (lf 12819292335) (lf 12819292335)) (lf 195720049893444) (lf 3252619))) (node (node (node (lf 1122313) (lf 954865381221548043) (lf 1122313) (lf 1122313)) (node (lf 15637815463) (lf 7231754255613330292744) (lf 15637815463) (lf 15637815463)) (node (lf 99740291233317385855918090) (lf 7305766433879904206896) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 974899)) (node (node (lf 2214731785) (lf 136349911056408) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 7010555456314998652936) (lf 12819243183) (lf 12819243183)) (lf 5839167571) (lf 3244303)) (node (node (lf 963857191810515078) (lf 125354795368476) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 7305739392490930634764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832853197) (lf 3490121)) (node (node (lf 4228112407) (lf 1835080) (lf 4228112407) (lf 4228112407)) (node (lf 97322144410151951708749891) (lf 7305793441184017317910) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 128108608643271) (lf 100064886702104)))) (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 286739) (lf 286739)) (node (lf 1008894837821505680) (lf 1053965472334954580) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289221) (lf 8560172040397571784730) (lf 117111747289221) (lf 117111747289221)) (lf 197919140266084)) (node (node (lf 80999653353768227677749252) (lf 14227767307) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 6789077433839769534472) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301387) (lf 8560181067388035842110) (lf 121510062301387) (lf 121510062301387)) (lf 7986667575)) (node (node (lf 1812127763) (lf 136353132675096) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 7674737322161552801800) (lf 12148170915) (lf 12148170915)) (lf 14295916741) (lf 3211553)) (node (node (lf 85232590957989897410068490) (lf 119858847760436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 7010456383720266088468) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1843409) (lf 3490135))) (node (node (node (lf 1597587) (lf 954862082686615563) (lf 1597587) (lf 1597587)) (node (lf 1417379) (lf 136354476015706) (lf 1417379) (lf 1417379)) (node (lf 98531217821735768226848774) (lf 8560118000500578123808) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407411962027)) (node (node (lf 253969) (lf 16644833415) (lf 253969) (lf 253969)) (node (lf 164929764409356) (lf 7674539163777948139528) (lf 164929764409356) (lf 164929764409356)) (lf 5436465227) (lf 1941725)) (node (node (lf 46732801155093) (lf 136354743484440) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170901) (lf 7674512144379207122956) (lf 12148170901) (lf 12148170901)) (lf 1761431) (lf 3522861)) (node (node (lf 1279039888305635348) (lf 1117009268034928694) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058221) (lf 7305739396888977145876) (lf 12685058221) (lf 12685058221)) (lf 15369789603) (lf 3506539))) (node (node (node (lf 1220741) (lf 954863185621057590) (lf 1220741) (lf 1220741)) (node (lf 10847144912193109417990) (lf 1103490771497566246) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 8560172046994641551398) (lf 44535120437257) (lf 44535120437257)) (lf 1648378493627318318)) (node (node (lf 1302663) (lf 2031627) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 7674593206973476683784) (lf 3288719403) (lf 3288719403)) (lf 1712209) (lf 3211529)) (node (node (lf 954862087519248516) (lf 10469572636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104730989123407855638) (lf 6272613637970259607564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 50033349713947) (lf 3506491)) (node (node (lf 6936696433977169445004) (lf 136354475753530) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228325409) (lf 8560009908611962896406) (lf 4228325409) (lf 4228325409)) (lf 130307766132933) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 136351925231674) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450121) (lf 5534689829625983565832) (lf 1450121) (lf 1450121)) (node (lf 120410282221763) (lf 7305766438277950718008) (lf 120410282221763) (lf 120410282221763)) (lf 1666396739890462770)) (node (node (lf 5436088337) (lf 819754091852234776) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 7674638242969750470664) (lf 16040452267) (lf 16040452267)) (lf 5839151171) (lf 3178773)) (node (node (lf 18143619768341) (lf 1116992774689177644) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 7305766414088694906892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101304989) (lf 3342667)) (node (node (lf 1319071) (lf 15704342600) (lf 1319071) (lf 1319071)) (node (lf 15235326147) (lf 7453376400973216923670) (lf 15235326147) (lf 15235326147)) (lf 135805324288199) (lf 112159246352408)))) (node (node (node (node (lf 1106053) (lf 981870486713761803) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 128657088397396) (lf 2886000675) (lf 2886000675)) (node (lf 954875284410613892) (lf 6494001599448057430048) (lf 954875284410613892) (lf 954875284410613892)) (lf 16712016103)) (node (node (lf 112709673787525) (lf 1035945571368353878) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816082649251) (lf 7453160220494521352200) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301381) (lf 8560199085085080240196) (lf 121510062301381) (lf 121510062301381)) (lf 16712130743)) (node (node (lf 14161191059) (lf 14227767320) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8560226073697495678984) (lf 12282388627) (lf 12282388627)) (lf 14832803989) (lf 3211559)) (node (node (lf 120409073885339) (lf 125356405981236) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 7674539170375017906196) (lf 105015911276715) (lf 105015911276715)) (lf 123709890896033) (lf 3490139))) (node (node (node (lf 872488965) (lf 981883680853491723) (lf 872488965) (lf 872488965)) (node (lf 1482925) (lf 15302656100) (lf 1482925) (lf 1482925)) (node (lf 963883583311200390) (lf 7674728328156437577760) (lf 963883583311200390) (lf 963883583311200390)) (lf 1071986469458690218)) (node (node (lf 385055) (lf 136354743771236) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 7010483398720960593928) (lf 97318390292621) (lf 97318390292621)) (lf 7449731147) (lf 2023663)) (node (node (lf 99516339626131) (lf 136355146186776) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 7231799293808627335180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14430134423) (lf 3391797)) (node (node (lf 88521223397525) (lf 1053965470321688630) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 8560172037099036901396) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 3309935))) (node (node (node (lf 73735) (lf 123157516566539) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 5534653800828964536328) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 7674674290458467172394) (lf 1663051) (lf 1663051)) (lf 16040943847)) (node (node (lf 1695903) (lf 918820090991050776) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 6789167505832317108232) (lf 3154468903) (lf 3154468903)) (lf 123709085573325) (lf 3326217)) (node (node (lf 47832447049751) (lf 116558702215196) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 7305631306099873546252) (lf 105015777091735) (lf 105015777091735)) (lf 1558295504352788506) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 123158993141832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516129) (lf 8560081966206000955414) (lf 516129) (lf 516129)) (lf 1892455) (lf 16644136967))) (node (node (node (lf 1138699) (lf 126453166161992) (lf 1138699) (lf 1138699)) (node (lf 1908873) (lf 6493920521460625080328) (lf 1908873) (lf 1908873)) (node (lf 129207314768067) (lf 8560172056890246201400) (lf 129207314768067) (lf 129207314768067)) (lf 2023635)) (node (node (lf 11879456909) (lf 1035926877187244056) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 7674674271766769500168) (lf 1450033) (lf 1450033)) (lf 14295916691) (lf 3227927)) (node (node (lf 31338296188951) (lf 7822239241346715402292) (lf 31338296188951) (lf 31338296188951)) (node (lf 3825655833) (lf 5903633724897170210836) (lf 3825655833) (lf 3825655833)) (lf 8265136760400524181660) (lf 3244369)) (node (node (lf 12819095703) (lf 1117010369022967884) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 8560226081394077073430) (lf 14161633475) (lf 14161633475)) (lf 135805726941383) (lf 117656804573208)))) (node (node (node (node (lf 1597573) (lf 10469212171) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 1117012568717344854) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839556) (lf 6494019613846566944800) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 61030076604459)) (node (node (lf 95118293049477) (lf 123159932780555) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 5903651732698609958920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 130305886822541) (lf 16577781975)) (node (node (lf 12013756563) (lf 123159932780568) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 6124985642184786214924) (lf 1482805) (lf 1482805)) (lf 47834326425623) (lf 3326247)) (node (node (lf 8043618172539944263818) (lf 16644472884) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844221098) (lf 6789122476433113088020) (lf 855787295844221098) (lf 855787295844221098)) (lf 7181475939) (lf 3457381))) (node (node (node (lf 4630683653) (lf 12080701492) (lf 4630683653) (lf 4630683653)) (node (lf 1876149) (lf 16644866148) (lf 1876149) (lf 1876149)) (node (lf 8486466157489704943750) (lf 8560226086891635212320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906726117)) (node (node (lf 1187979) (lf 136354877988966) (lf 1187979) (lf 1187979)) (node (lf 103915460059277) (lf 8560009900915381501960) (lf 103915460059277) (lf 103915460059277)) (lf 1712335) (lf 3162371)) (node (node (lf 117108525670533) (lf 810733699665920028) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 6125012663782550487052) (lf 31339772698647) (lf 31339772698647)) (lf 16711868629) (lf 3522869)) (node (node (lf 86322065875085) (lf 1117021362663014454) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 5903651740395191353366) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1603338648727339076) (lf 3424627))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (node (lf 1368201) (lf 6272523563778688778248) (lf 1368201) (lf 1368201)) (node (lf 58829174300739) (lf 8560199070791429079082) (lf 58829174300739) (lf 58829174300739)) (lf 16040911055)) (node (node (lf 1140957193) (lf 123155771523096) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 7453250292487068925960) (lf 7449468967) (lf 7449468967)) (lf 114912791199888) (lf 3260685)) (node (node (lf 84023517546408279781031942) (lf 1026943870812586012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 7305676342096147333132) (lf 105015642742935) (lf 105015642742935)) (lf 14698504347) (lf 3227975)) (node (node (lf 2214846487) (lf 14227767368) (lf 2214846487) (lf 2214846487)) (node (lf 401441) (lf 7453313350578433622038) (lf 401441) (lf 401441)) (lf 65428391780423) (lf 85771235328024))) (node (node (node (lf 614411) (lf 16644104264) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 7305577260705321746440) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 7674755362948341383224) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1728691)) (node (node (lf 14026940553) (lf 1035927976698888216) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 7453340364479616499720) (lf 11879686289) (lf 11879686289)) (lf 14698569875) (lf 3195163)) (node (node (lf 31337759285257) (lf 12080185396) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297269) (lf 7305586274501646270484) (lf 136901614297269) (lf 136901614297269)) (lf 1843359) (lf 3424597)) (node (node (lf 2214846493) (lf 125358016593996) (lf 2214846493) (lf 2214846493)) (node (lf 46734412161093) (lf 7010483408616565243930) (lf 46734412161093) (lf 46734412161093)) (lf 9076870068535266394310) (lf 125353386082328))))))
set_option maxRecDepth 524288 in
private def p24335 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33aa672c08519c9339e0428ce68573021415c4cb780ca32da2c9c1030b2511e60438478815b020405640a9810202a2654c063195111ee043847a84b3018c12c42a5810a0a9214ec08505390a7e042829e854302141504caf810a32ba151c085054510e6032843882cb01840b2416b80c205aa0b6c06102d9029e04080a6814b020405240ab810202aa0b4c06102d1059e03081668bab1a142ea451b8d0e146a19bc689066d1aae34186aa994f020c653419d810606720cdc0830335068604181a08877019421d443d80ca10f221bc065086d33561f88cd49997011c6654ca180c632826d2c2c70d69043603d810d034e062a6d1c5b7006536760308d9c9b43190435a4d9f8e761cae3dd872a9b3b07e40b24d4181d235026cdc0610a5e05aa5acc5ab0c75165e24e859683a3191435a41cf83a21acc0e740f381e606a40d38b2c81e72d640d58ba680eb011466540418082017c07980749b33174420c4d978a32053a6cac1ef0b22082a6c9c591041910fe032843e9b23040c2704d5387560e8a3a9c7990ea51c766a9871c9a130cfc68f476f8eaa1dba370c2d101c6342415486e09b1f042c0b781588e47020c0fa8d8a8dd31c8c146424d80b6093205ec6e90179363608284bd01b5362e0828d89897e036a6c3c0571a5134c60328d309b0b01f46a34d838eb61b326c0c48109bd358e1f28d629a5734ac05e4d7f85ae34223aec75d0ed71f343b54d7d810a0b8c06d447d810e11f2698c53302cd1b8e02b80bd0dc61f2c366806f000a34523afc0bd1a62056a373c0bd0dc61b9c3e587c70d9a1d7c0368007085535d605e86e30dce1f2c3e386cd0ebe35d4215447f810e11fa6bdc06305ca036a6bcc44f09a135c60f2807b1ae135de02b8d75800e01ba6b9c3451a3d35c60878d6f868a351a6b6c0e9096a357a6b4c4af00ae0f946b44d6b80ae35a6224842c9ab7035c0618d5a8ddb1bb405e4d67817a1b8c3e586cd00dd359602b817502b5358e30f84689ac31b443bb4d5f88961b1602b86c49abb1b8c05e4d159a2a0932370c08f0dc21c726adc59909c101c602b80709a6f05d407382d11a3f015c69b87990e3a092c00780051a3d34de02b86d50df634da695cd2b049d1d463da87509a43005405e8d210d851c9e3cc87269ab304446aa4d5781b213826aac06103f214bc0b347658eaa1d926a9c7990e091b9637280bc9a470e2405e8d2303150a2e1c4828a8f9f01f4145474b8f9e1d2a69dc7270dc31e6437040f7810203dc1618d3a8dd71bac05e4d51860e0c8a6a7c307071d353618383209a97130406d46c781e61b1a6a2c3071a891c8e05e8d210e451c863e587209a93085c2f082508e331f1c38c46d18f8e1b426a0c05b1a81351e02c80bd1a62057a6a2c32104520e3a3a4c7d10e91350e0218cca9a8300e403546db8f9a1b6a398c73105f534663378d190f3934ee02580a49a5f1f343914d2b9a5e1c6238ac05b1a751b6605e80910dc61f2c36c46c78102010405246c18e2a1c7436086c70d9a1d8c6954d3f8dce02f2362c0bd0dc61b9c36086c50d9a1d7c695cd2b00dd34f63e3875e9a77085c1264d398206166410846f780b203a40bc80bd0dc61b9c36086c50d9a1bdc69bc06b0006056269ac0870976036a696cd2d017934ce3e386f69a631bdc697c7c70dcd34b637485ef02b11cce36387329a57001c21647478e8e1bce3e586f29a5301ac3a2c0bd0e8a1b32381c7b50e05346e68d87149a4f078c0ac4d258f961c5237fc7cd0dfd1d6e3e5875a9a471bfc690c7cd0dc9067e041819e8df31be43da871a9a3f05640358d1d8de6346e3e586cc8de31f343784d198fa21ef2669c08719a5345e363871c9a2b1c7405e86c70dd5342610b824a8e6302f439887458f961b8a0d1c08303451b2e3658744845334243a44227844e08a43404d13813612aa688c187035d1cde3e787369a1b1a246864d0f8d16109c2914d0d86160cda685c22100651d063e887409a131f4439a4d0789d2141a682c155069d1efe3df866e9a071c2c3bfc7c90efd1e463c887d10e111e5e34886bc830705540c1474f8f2e1e6c3a74d018efa33fe3e8879099fb148c67dc77d0f0f1f443c34cf987420e8c18c829e8d930c8c39e86c90f06141a67bccef0d0133d638587398f921ce2679c4ed0aa533c62c686b499df00b401785ba99db15d404d820703a933ae11682ef053d33a634781550a49339e176829c99cb0bac14f44e38ae2191420684a089b7136c06384e299c7139c2824ce1803600bc20b4cdf87420e94042821f05da0a7a15cc21f05720a7266ec53b0a6a048a65fc3f1197d336e04384c307e211fa66cc2fb0e2a1f2c3984cd787560e922f7c7b50df1179e2f385ef0d01088e06680d30065088611082230d01335603284c3086d334e262847e99a3133406d4ccf8ada129a666c1ef0b15332e07d8cc980be01d2663c56d0955084e06080cf041d083610980c30419331632486b48b27164c661c4bf09c1330634886990c3532fe04384c308f1165e2cb86b49973021c1f58cb8997b12f403283e9087132ee02f80ff00e932e624684bb08f132de25e8436996b090c11a8032996715d41d986b4996315d435a4caf844a0a72656c56d0d6932ae22e8556995317ec6504ca782420672652c4f509ee00ca651c30907720e32650c22505d6096264fc4ed0aa1) (q (ReplayFast.packedGroup 6 0x20c6095812910613a7e3ef880d025e2052682c68f1a093a762cf828508ba189274dc4e9025e1b2274cc3231beb1cfc3c24def8102009c00c80831bea073a5c5c4f30ac12cd65c5834516ea2efc0d68b3497f703246f745e58bca1a02458c57b11612e2e040808317f22e240d68b3e96830204042808316822fec0d68b8a9d2f00dc709c4b51c253a4e0408083168b2d145a9ce93174206ac5a94bff8e961d0a5a2cb4517fd3a5627084a6969706b40d38b4a968b2e3c0d68b449d27069c0d48b269a3b34740ac4669809a02a2332c6650cd2148a115c22b045a1a02748c681045a0e92747c07d059e1baa746ce4f0766029a3aec4b507ca10c43ae84689d1712dc1f285e108613a2607180ed14b53a1e0f9839b03353a1608081ed01b512462b684910d693a0e08081ef01b53a06265843c9cff0b8c1598e7d843e0a72214c10f03c601643728d3f1a8e005438c842904a139ee2cf85c49cf339bc06d808307493826704842a8ccf185c21c4351820603d4597434b8696199c1a84d3b855234ea73bc04f029534ee0478d3b0f9d39d62fd82589ae314fc0a546dd9ae21b72739c275162d39c630f86529cdf021417680da9cdb190431b4a9d823e068a54bca9d0c3e2a5a3afc0590ebd39ae1548e69842e1f3a733c0530065399625c85d90859398e0f8811902d939862968e5f899210f220fc4c3083d39762968b7e9cb70c2c1d883369cb307cc1cd82ed0795395e1cd8ce69cab15d405181d89ca716742e0414f89ce141a0a4c14f00360522728c37f06d1107e1f88438882b105400f841e9c9f03e40544e4d861a0e92725c4f30a35392633d85d500a60fb420b4e4784523542722c29519ad390e3bf874c9c8316ac31a4e3f80f601fc71184e90f261dfc2834e3d827e146a71dc5af0b5a00ca71cc3ab0d6938de103820501b538d609881b29c671cbc1574e318e921c22717c2950c6d38b614a839e9c570c1c1c84e29843e0a7a713c07f00fa38962cf86249c4713a42ab4e2180b61d8c69e8d171c3f34fc005824c9c3b020407a80da9c37159c2b04e1987d210da70bc389077d385623e847f07d6331a709c3e50896360e2168d8300dd384626481e90a6a368c2ae82070b1536260f781031b11383e01d80e908a201ba706c5b10c69382e01d8445085a38266c1806c9c0f158c2b6819d0036029a702c2e90982198a701c0830afa15e406d80210339368e2ae8ca69a8b162c34d86bc8d7f0cf40ac45a583ce0d140ac44eb85ae085c02b807d0072350408586cd0d9e1afc69287210de235fc38a828d0d1a0cfc1a183450b4a35141c781350e9a13ac3d34b598c7e2d622fbc5b91b4517c62f885f70d0138062eb843c9bff15cc35a4dfd83de34526fdc3f507e61a026fcc7650855348e03e82d91a451ba603e82d907121ba268dcd1b049937961a28de49bef35b420b4df5829615cc0ea4df39a36092a6f8c4cb087135e616b8d789bdf009c0b24ded8c8218ea6f5c5ab0ba90b1616283009bd315f406d4de7803233226f2c10b02b21bec68b8d7e9bc707ec1e54de1871207940c54ddf85ce07ec6c54dab83f636aa6ddcdbb00d53776088816c9bb7014c20b4dd982ce00bc21b4dd79ada106a6eac2d10bb619421f3c3e70eb1374e1f4852d1ba3132421b4dbb9b761b4a6e7c3070719365e0278d969b9b0ce41e54dcb88361914667459781ea165a6e4c52d086d371e01884189b8b001c2154dc38d061ad266cc2d10bb633641264dc1805a09126dfc137046200ca6dec58f09c136ee38982029b730fa421f4db7834a364a6bcc2171a4a1c84125828d067235e26dac1f71b3536ce2b886b49b6308841224daf8da201ba6d6c6c30e6936ae17a8cd09b5303641e54da785ea369626580da9b1f00b408d8337048936362e8841a8f1f1e3c3de4d278de6349a6bcc387079535c6368806a8d971b2c33741cb8c860b2a0e4c1c903961ad26b6c3ef07da1a026b5c04b0592127c0544d65859236926b1c10309b935762c884dc9a9301146644d3799fe15422cbc4e10b2e137a695c533086d34562c8821086db1c64125436586ca19e41b646e180f21b823e8c05b1a291f3602d8d2a8f97010c66447c980fe35b2360c05d0d810a2e03e828a8f8f03ac6bc47c580fe358a3e1c2dd1ae11f0602e8d488f7f077c6c747bb80ca36323dcc1df1ac91ede0ef8d368f6b12c46b5406f80ae01ba035c05700d501b602b806c831701ec0c5424b80b6092a049c0790125063603d818c831f01ec0c7442d80ba10b2047c079011d119603f846488570174215443180ba10c2217c05d085d094602d8250849f016c127415f80b2057a0adc05902b5057602c815c82b301640ac446380fe118a233c07f08cd024603c8090812b01e404a428d80fa0a32234c07f08d11e9e3e487be8f171f243c5479b8f8e1e9a3b4c7cb1ab91afe3e586be8eaf1f2c3b4473f8eae1cfa397c7570e5d1bf63ab86fc8f1f1e6c3c747838f361e0a3b8c79b0ee11d9e3cd87668e1b1e6c38643e78f760f9a3d6c7bb0f591e963dd87a48f3f1eec3cf46c38fa21b0a3aac7550f711dee3aa877a8f331e643db47a98f321ea2389c7b50e2500563e680148cdf1f1433747bd8f8619ba3acc7c10cdd1b0e3de866e87cf1d641f340158d86005235fc6bf002935fe02d8d7e9a4f043c02c8d26821b07740864ceb810a) (ReplayFast.packedGroup 6 0x5d4402421b81a603046de421981a6030410c84490896086c6de8bbc8437086410d8edf0892033c060806117061fec0ba8f108437086422480610b1e2ec4354859117523bdc40442198432086c2a087e0843708642bd88ae84333bec02f806314ea01845378a7901a61644539858f15063be478384b1088e110407786a91136109c28f85210432086c78d807900fe01ec52a8a8114e2157c767421b80be018c53a82d104f229da10cc05f14f21aa40318a75043608643ce85d10b8622da78dc1df0fa1086610d82190d853c662218b089e2f008400b814b028e3c563448cb09e271dac38b460785ba35ca301c6070cea180a788c21117513c3e7878451088a31ea787cc71089631da786cc791b1b111463a4c03804a005c6c646dd8dba02425a4cb49180606ac5ab4b49835a069c5a44efb8fc21522775c17518693b860328061179205c45d24a9f80c6019402f8acb05be0b7458986bb15f9296e1988384912321d45398a55035229c243ac87514b606ac54f4875835a069c52c483f819e03041088bc48fc3033c060805f0fc222443548875107e3b841088eeb089211045798519178a1fea775c6a91dd61fea770c06500be009400b8efb15ea3b8477e4efb80be009400b844908823bea781cefd15e920fe41f885506ee1fea41fce550ff60de441f48918fc22014448853f10ea033c06082110042005c7818f011e0a05dc0b78f0702960e0c785c06500be2bd42238af89e0f019402f8f069e130e044534f07950a111c53f4891912221d26c1c013000a360a448c0cf0182201410887e10d221aac78188911e0a05541c088549e0b0194030805f1536111c54a4f0380ca0184229844917e605d461e4f0180ca017c55f844715753bfe2ce85be9dfb11242278c709df73b845794ef980ca3be45d9c449089e2eca77cc06500be3bd653f844114f92f16030805f17893ba634886aa9dcf191c35a4e558d2e0dfc7744e0b87c6382a5e2cb77178a395453c8e5d82ee29ba72ac06100be05f46b8c16f151d2f160308b7700be2a1c539817315692dee0108017028e0ec40a54b7796ee06040ba817b16f52dde5e28b9f02f22dda5e2c17102fe2f12629c2510df2057a40ec83d19622072620ca9902de2a0a619c0cf14f7030410848a78d2e1aaa3f0c7e11009222600b80230c8a19241224839876639523f0cc330fc23b9c1c086910d520e0c032806310aa20e46208c53111229ec45386bb0c0d314e06980c100c2017c29f889102aa138454c4c4180c6018402f8021002e2a240b7815514ea35c4448488980ca017c0108017029622240978a7f0bba2a1253dc06100be008400b814b111204bc537834514f530ce3f080cf01820844069805f1837138455e47e190ea008400b8ee70706314c0a580cf01821a443548211070201842a28ef5114e1f84402817502f62e142258e5c8fc3008400b814b01a60304032806300c2306c26e87e1179e30f460e8bab0bc205c462087e50d760d1461947e18042005c0a580cf00ca0184225845117922e9461a858102e21f8424d849703b2073c1d681a2983701940318c1b1876177461f4ef581a603040308025002e3b9420d84e1100a3bd477bc17502f62e0a77acc3708a230fa629c0c10d223b9c354838101a614fc27080cf018208446298ef510e9314e032806300c2314c64e8bf7187e05d43f287eb068a181c35d8c909deb033c060821100ca01842258bf1187605d43fd4ef39dca106a658c3b119613bc62b486b49ddf37d46a84eed80c601841e0831306dd3bae032806100be2f7457a817518551fae40087eb084e1fda774c06300c20c2c1b54ee781a6033c06084e1100a0844030805f1dce2f8457b817518593b9e030805f1dce2a640bb8abc9dcf06040bc8bcc9dcb01940318ee38b521812770c61908351e3e345878f1a1d3b7e06980c109c133ee2738edd19f633a276ec12f029d1d863698761089210ac003806c9db718c431985fe9db30b443e84d0982f23422360c6c104993b5e1d583a09dab07c46984daf85be09323bbcdaf0eed3b4e1118438983730642248c1a9da3035c06382109d9f124c69dc3eb08f11c1634e86bc8dbf15740d1408f87120aa4047818b0006003c69d408f8e0a1c0c39386df051600140474ecd875a32c269dc2cf1a753b2e0f1810f02bd3b261fc86809d8f157c65f4ec585ae0942761c1e702bd3b0608981a28f2b1eb43ca47e18fb61fc409887e08f231e440d84eb7811a3ada335c4f10d461a02192c4030a161e043c2879f0e7e171433583249d7f100c75ec59f0b7d3aee35886af03aa074c02480a89d730ecc32480a305953ade0da8d030a113ad602680ac9a37346c0374dcb810e020401580191b96128a759c12b029d3ac62d886570c793abe1db86bc967b04942834b379d5e2cf42418b369d5f12142438bea9d5b1a4c3554eab819a02fc04380810c8a3a52749c087010a2d64040802b0032190474947bd8f7a3aa63c185049d4f1e0c3de4ea58aea129a5c6cb9f171a06a45924e93883612a259acb411d260e2459a4ea38f3e1cea750c30502520c8a74fc3050645116e22c845b1a412cd60408083166a3a4a5a7c59f0b812d060428b41169e06a40d58b9a969f2d0404080851642069c5a74b8b8b3e0a14311483188ba15423fac087010615945c547e39d3e20c43f181310fe9))) (q (ReplayFast.packedGroup 6 0x12bc6a086cd03fe1da2163c021034a033c0e0810d089e114c1ca819d035a0b1c03280c100c6005c1a18b5d1896029c24f806500c6159c52786b48687077c0e0810b034a0084086844f08a60e540d381ad02f6039c01c806500aa1f545b38b7304f22d8c3a28d410f6e35cc36686cf06920d0c5b786f31d0e1ee45af807d09d61fbc3b484ef08be169c1f34567804a005c2b38515082d1f56163821b021a22dc0608017014e029432480cf004206742b3806509261f5435a48b78182005c05380a50c92033c010819d0ace128410c86b48e8b019401082d105ba0b5c6338e8718a90e560d381a502f6039c03280c100c6018402a80171692301c6058bc1181a305405381df0926304413c807f095e30246a082d10e890b1e0e080650182005c1ca8a49034a22dc5a482c70149294e0ef8a52949304340e0817b072a039c01c806500c222dc03586d30e26080c0ef81dd178122de2bc88b6872b04340e0817b0ff50b1601c82b783be039c529410d80ca017c0e080d1018201845248a9502160e542148abb02de077c0ad8d330e220adc5bd8b0f0b2a043407080ed14d22bac1628b12821b165402f806500c22a540ef816f1492080c08681ad162629a25bdc05f00ca018454a81df021605bc0ad8d330e22292406780c1002e03bc101810d034a06b40d38a69155a029c0528e0719890ade02f806500c22a540e0839508522aec0ef810b02de056c69987111dbe2c3c0778203034a06b4534805f00ca018454a81df021605bc0ad86fb0e66030400b80a5054e2dec15b8adc96f703bc02f806500c22a540ef810b02de056c69987110dea34bc0318acb019e008416b82170f9e0e1c101819b034e2ab215bc0c1002e0294153806300ca017c56582b715d60b4407682fa8e1f06b438742bb8182005c15d80a48fdf01f410b80148e1f038404844298b2230ca1cac05f00ca39cc0e08061152a0e540b7859115750e56739859100be019477c8b0f1ce6147457a81c1157603bc0868eeb00be019452485470fde1aa42b68b7b15021ad2086c05f00ca018454a81df0216018c56580d1019e015421482030e221c3c69986ff0f7e169419c8afd07960e1c1ca810d155910a6032805f035a29a406780c100ca017c0108017034a069c21480a49df339cc02f806500c22a540e0859915763bb60b788048fdf1fc4032805f004a005c3f7841707fe2c12767c5d50cf6146a739c51d1df5343e032805f19632ae455e844115752dee032805f162a2c14587844d16212c5654f8b0b08822c5a589c6b501a6030424e84de95b70194031869f0c092aae2208a98953f111c78c4a5b868a1eda529c1751b7529462cc8ede949716a42ea4a4784f231aa463c3390f9922fe1428ca2916f033c01081a3075a0672457c1751749228e3c2873f064d21b653c8baf08922ec23ecc0e905a21da43af86cd000601aa3eaca53089e294238ac2170fa1148616b871488532ab41d5819a86db0f2c57e43318cae1af210cc025002e1a1c342841a8383147c2c782190a3e22bc3ea87d90b221634436844100be009400b8331038222dc579433180c6017c0128017116e2b220e0c4b1004a005c0e08001000a10a419885191e2e105a198c52100c2017c02a8b0b15262ae435a86a903be03bc19882d714b634fc19c836c8853017c21441c180be0704214c42904ea2c2a214c5191501070629084290d6a1aa40e083308a43008400b8689118d0cc6068805f0042005c011833116f6051428c83b3075a0a7456d442980be292c4518b0a8383070413c88be838312c407881c10d1214820e0c21705ae01f4030805f0042005c0a581450d0e146435a8a930382296c55583390851231e343814a917f017c5748a47114714645bd86b490db1f54457805f04322bdc3ec8e7290d32c542438a6c8fb3017c0128017088e110c45b8b088fab22bc10c806500be009400b8b0f0faa113445b8b048fab1f5465888af00be019457a8b110d52147c2c88abb01de08640318acb00c22a540678021153e21a43ec8809114621140aa84ed10c21a7477681a310da2ab46a883070e761cd43d687490f0e199468788bf118e193425986bd1e360edc10b838c918f019402f8b130d76195c57e88c70712188a434c05f00ca0ccc57a47d5996222bc02f806515ea2c44354851f04321f5419c833307091f5602f80650b222aec0778061152a077c4348afd00be01940308a95019e00842bd8a9f0d761ae43ea885116263bb425981a31a8e043c556486980be01942c88abb01de018c5658061152a0344067802100460edc2bd88510e0a1a74776886903462ab43e18389095e2b745868631054932c62bc851e915f147c10c806500c222bc22784451962150c2c78bf10b2230ec0ba88089963113c1fe858f00ca008400b8cb11e1922be28f82190b1e01940128017115e22dc77e8c74915f086428f88af1d9e3bae2a188089d9f008400b8cb18666052a540c025002e106c322841694ef30b42248c2a94eb30d42248c36916f146420d84170c8a3c5a457c0250042005c45785190836105c0a581470d0a191465848af80ca0184457844917ce164477548af8b1e2fac2c88175186d226e2c78c748a430cc435a451f8fc222ba10cc51f0432019402f8a7f00c22dfc06780c10ff605d41088ba48a3f0864032805f14fe01845bf8591174a) (q (ReplayFast.packedGroup 6 0x89417582a4841f07a4107408f85a6023a3edc0531b311f5611e8dbe8fa7079469146e983ca1ba23e2c1111b1d1b8602d86e08ec303ac3b047c185b2385a3dfc1e71bc913be33e84ee8693133c1a447b188962a7a3d7c56d1b9519ae343866a8ee70b9c74246bf83ce1afa145c2d905151dc625a87c48eaf0b6c3e0424983ea0922387c03d0e1d1d162b68e928e67046476a472d81d23a22393c2f31ce91c8602c87be8acf0c342b347138c7e39021a1c1f50685084e17682128de307d46d146a78c5e33aa2d2c2eb195d122e245863f1166169403c807f00fa190c41382af0d4e1cb2373c04b04891b7e2f084248d8301ec03e8e2a891723142d286c1104e01e403e848b1c661dca245c8cf00fe01e424586df111e0ffc43d46df8a8622aa360c07f00f2191c4598e270f5e1a9e3b8848b080221ea2d3c6130d56097430045a58b4a191444145a5916601e403e85a51106190446288271c4e38cc3d845a58c92220a2cbc31306cd165630b8ee88acf0ea41cf44f18dce00040068e0889df0e841d383ab19d513ae33e8604893705d4303445f861a0ea41d04429898e0bbc3188662884b360c3604423842e3b120a6c04f02990f9e2028e7a872b24b44868405122d0d26224810c8687048436f42fb8d0235b4163c5b500650b161f48cb68437089467242198c8216dc23886348383087412c40f7809a0292067c047199102462f08dae80ab15d40ec40159152163c02a809100c2017c54c801504ea3c12048c05500c203dc224844b058a2fda02ac0f700ca0864067844504360b1c02a859114e9015600a80f7019e1114224844b0432086c64c8063189a07040b880550122291a163c0cf038205c43fd420b8d0e1a0c2a540d38ae2146a067c1c101ee005410c82c702de033c2c785911a1d033e06980cf0a91034e02f86a9162a133c528834308862ae2067c12501a6033c06082fb0a9613c428d85730ae2082c26e8d0e858f086400a80f703820b1c77d834905f6152a1a4c125019e030402f8021002e13c428d85730ae2159410587db033a029c43a42fb80be1aa476f8b14858f086400a80f700be2024354858f1629086600a827504310aee274850484330aec00a80f703820b1c40281710432034c060805f05f614f46198c1a85f705c410c82fb00be15242c8858f1579086610c8025002e106c20b8a81069216a47728adb0d4e151a1a4c06300be0d0c1a485dd159e29445584349911604bc095881c8687017c58b8a51157d0bee2a187e0858f07040b7801501ee009400b87fb058e1a9c2a085431de61faa163c1c102de202215dc1c11dda03dc00a82bb1866112413a8f00857703dc22482bb058b09d400a42bb8b223c0215cc58f04f315342c542498abe0672109c393057107fe0ef80ed0ebd04ce3e787271d1d034619c8e5881271654270409183be039c0858d4105a21b3436886f31a4a1ee421384251c3d005600a81c1024a2f142c8883e802b10a400a805f04362bdc78580f7096207040308a8f01a2033c0608055156a1f4c0ef80ef0ff6024405e8713040606940d38e03154d024602f8063158a0b441388ae4802b03dc06980c100ca1124225801501be039c0488f0f19062db4617849b1ab9024600a80e701d2037c07b8449088a09c46328c6316c207fc6114015838200e403580f7089611240e0803901a60344060806500c6018402a80230d9a1b3c3ab86db01223c3c6238be3190600542cc810b09ba1204246849b19022db425a83e508ca024c3f7861d054e0a7c62c40918d9e09e400a8249057616440e080f7089201845f0810b0de21b6c01c8025002e024420b8503042604ca048c481092602445b542bb838203dc224806117c2042c0318c450d9e1bc401c8055004a005c63f83e50fde315c60185d10a06145420c8133026a069418f82bb1112129a124ca51002b0b140e080610fa61b3437986cf01ee112401c806300aa30b45f08c450f7e077c085815b084610941248014858b163c3fd424984921da213cc0f70892111444d80f7088a112476f8c7481230244109c1a5042507fe10c80d30182005c2cb849b1d1903de21480f6821b04342278451193904366498453192903de03280f7185604341368c24821b0704032806101ee2f240858063183230ac092810d1dc2033c0108d4105a21b3439086f30b4a30c40ff81a504f22d5c5a48e87033630841c38e6a84f3070408680f700ca30ac0ff81a5024a3b840318c191a821b5439982d101d2030400b80a5054e0bea0ffc06500c22f2408581251dc2018c60c8d410d9e1bc436d80e9007204cc28181ff187609e461a845104ea30f213cc065004a005c20b8481093602445ab41ff80ca133c227845314ea300c61e40f780ca018407b81ff04f2077c1ef8bd484f304340e0817b01ce00e46dd41ff81ee043407381c10072019403081ff14a62f720ffc1ff021a114c07b81c101ce00e4529806500c209e45f941ff81ee086c08681c100c201941628bf081ef086c08681c102f6039c060806500c2005c0d281ad034e07fc5f88b711826077c05282a701ee0084067819b070e01840328bf100c6314463687451a8235cc3668c8d0e423a1c7348c5c83ff07040d681a5021a05ec07380650182018c0308055002e113c2298395058e2f745e98b3917ce2fcc053849304f22fbc5ea874500fe) (ReplayFast.packedGroup 6 0x188a11ac235147914266fa85088f1338cc39a43e7880a100c4ec423587ce08d451b43e7936e16043c48b630d0614dc29f83e71322283a1f3c53f130226c41f387a30e7e28ac4d543e787ce269a4d8c9f9136126064c089f30e76275c3cf8e7a945710141f38a2198221e824dbcb630d0608d41d689b70ae63a9a4fcc98d13f22db44fdcea31cf526de3c48b630d0614dc6058a0f144226464fd8991136e28ac2028e9396da1cf4608c7830575302e60587890d0614dc2cf8ec898171a0c5b18ed493af101420189d696c71a0c51d853713721e244c98b6d0e761e7c73d8b630a7e284420189e696c71e244c988ad0d0614dc4dc8a3b0b3e1a4428f8a231d921d645b18a108eb30c142cf84e70d1e19bc3ac873f0f3e0c846058b4e8f130eb41868e930f1228b451d8a1109d230444f34a49949239ea749c1411ce51e261d681970f112d8e2b9819709e62d8c2b08a9f1d253b5611a83ad0ad23a9e32586b498233044604c38318111e261868cde8a4b0c8c3c48524944326443418537136e2db439e878313f616045108b5d141d27767538508934f39ec20089dc930326045b689a6935726ac4c24325825e0c9262ac31318aa165a703c3ad005a381a4fcc9f90802278a764c9b9145a264c5118dad860a13b43478dad16d93b16746858a9d7f1a3c754c3051b5926ae5b689aa9d37100c3de4e9989da0c1434787a69b83013c6e04d9f855e367c1934e919d2230ba74ac72f0f453a4e2378dca9d1b13343cb4b638aea160c1d68243185e0e941d0801d004600b4176822b078a036c2798b629d130074016814a9d0b1e543104da580ca369273ac0310a0139ce1c183369b070f0c3cb82ef0acd33ce18283751d3529ee6c18a7a97931834729488388ba101415d88830f0206143d68bc9074930ce61783a5005a30ca3c5c78b19e536be6fd843e986700c4280822a93fb101415d8a490b8d08d651e823513fa2842364c4e90d9127f63428537047e39cc5168ce513fa279c4dc8993060a0ffc6d782bb0f0a1cfc61983229ce708d42c0854489bb035c26e45a78b52169a735c6990d7939a627c8ada9c83005443c4e3d89f21a02719ccff0aa5389e35586950a89360e3c9877f0575348e07a8c5d809a075a5b7c21b06aa0e7a353c12f16dd14de1d683130782360c632879718ba1a9c29b8ada996b131423d4c33825e24a253dc4e90aa503d60e981d701ea02a2334c01d0062105a2e5c081010e02fc0668e948487020c0148c2e846b0eb42b98243081a102c20985cb061a05046df823519be19a470b819114f5090e2b983ad19ca090c2e5c5cb132522a6262847c8487050428d8dbf09ea13dc1218cb5018230cc45441ed875a36641d081ed03a522a605481d88b9715cc45485cb09e6065c2c18d230ac1172e4548413081610341d685730d0a28f434886b50b96143c34085190a7e16bc18d866904463332712c083010a0e8a70fc0bf019208446f74e17875a372c0198e07832630ba701c3ad1902064c1d68c811b0606440b34de5818e162a334c3ad1b7e07640e98669032603040194dcb86320c6c0194dbf810602040eb4dbb842207526d1c53f147936660e981d701ea0842675c4a901f21382454c3ad0ae622a427987f5032e160c2c0851b0ac232040928ce508f600c461783030cf236bc19187350e8236646d189b891530eb42b988a90a3604e46aa8d8319d636be1b989b899d715cc454851b024a0eb409c8d551b060c7c51e89b90a7e0c1419187350e82368c67587969b470edc6d14ceb899a33342c58def03ea33aa6d1ca231a0a24a2454c241115222b41198ca49b3333e41d18d8f85de1af26c1c31307821a7462a836e9ae7133435e4d5d81b2162a6a0c39f0d4e1a02691c40d1a270fac23d45af8d0a0c642d786809a1f184c75642978a360a5c6524d018c0a1804265843699d703540fd8cf899cb1a143228ecc98bb1a5c18983ad073e0e8410d819103263172662c089055932be30b86aa99030c4c1e083a098cb0c4c1e0839e98c7186477447898e6e1e223c5c7930f1633a262ec16706dd31665b689b498af16d43404c5584360e7a617c3a507420bb414f4c2580a21062610c0531837013c28d4c198cf21812609c313074d30366068ebc9823100c75f8c0d9d521e82605c3711813182c7744c078aea344a601c7990ec52fbe029841a97ab03d40524bd38d2a1a025e4c27f1c492f161828dad0ff52f06182868d0d852dee182832096e71e6c69f4b718d420daa46ac12f11a92d8e04d8b6296df3a6476e4b6d860a0dcc190404b809602b25b3c3f71d912d861918b610e792d8e0a581d696c31e0c2854b5f87f216ea5aec40519c52d5e1cb8680962b0fc4261847a962704c471f4adb8d361a02553c6930c1124961008924953f15c42078e3c951f044c0a2486190fe21841b9801487231d3c1c8483f8b4620fa540c02f003e052a282cdf50a09294e092832294a313e40194a4f87f211fa525c56d1b8529263c187a0921b131c177890c948f1a64304490d854a00c423f48c586d222de0f88119033922ce3098a4a91371aa455a488f8e720c9a445c0330636222627d8680910713a47118d010a0921ee06a821090eb38ac1148d4c907f1e9c3d58624903b100c6714809886e18223fdc3731d3d1fbe4b5813114351fae097813111bd1d2e3a58ca28fc3)))) (q (q (ReplayFast.packedGroup 6 0x5a2780c1f702d53bee0988e9e9df312bc2694ef380a60912776c1411cb53bae33d856107f232d2772c4c508f11d3e0298a1e8aa71d3c2a94ee18bc2176c63d429985320a3c11a409587ca12d402e807f03c61bb4372876f1a5e1b6c23187cf030e025276fc0f109a514d629c8535045506fe0df819c9acf015c6b34ed5867e35fa116c2a1053a08b431a4ec98b5618da75fc0e900dd33d62d88d2c835f33d40d74ea9888a3262753c17102de2afa717c3070d853166032806300c21a8462c867d06dd38b61d58e2c9a5b190c71747c183ca1f02085c16f02152436318890c949f0ea4527445b80fe116a2d3c0591a59129634985a68947129435784a28217077c0854e09889e00ec03647618e361b4c0358005049900460ba8761089217bc3dc80110006382274dc2011a053a5e34c86610d793a560988d509a970ebc35a41038206352a4fdc6bd05de27ec1d1811f0339340e274812b0a0e340c6884e9385d23a0a73cc04d00a2073a739c6370b4a18225b1c08301022d8a71ec081010e12a270bc083010e1582703c16306d5380e1b4825d06dd37a64c188889b87020c43fc081017e032443f4d8f8cee19e40914d718b521a8412b8d00881716b420585d48dc3037c74b403d807a1b82636c5f90d0131663508604936b372c2b989b5006521ee062887a83d307a40d14c3383b207540898e76982301440a54c0d8d4638f2605c28505552ad65bb8ab51ae229e25f5c3ad0f492f6e20584f50a352d8e05f80c91b75287e0438a1e953f07ec1d04a7787720e3a1c6c2850719137606184dc83e307c40b34a4f861a0cda524c1f30345287e1f5803282b7036414e410b8216056a1fbc3f708f1286603081f7023a29440b64a0f843a28361b5836703ee059a503c4c90871280614282ae93f32bbc635844518d927ce53b8ab4937f13ec09149b7996a15824dac139032607b24d7c6a113061a024d0c36b133b047434048898d4622224cdc1370065264618783110065260e18a831700651f6602d87d8911b22346cc44f180ba13c2461c56f1b85045608a81170d01228632186b491330c5c1b3488d83de074a441c307060a268243fc211039d1ba610b86e890c3190c1d987a58ade1ad2235cccf1c2a11ac6694537804e220a14bcbeb152611245f3424386f224e2050c3e90875008e29b8023046a15bc1d686870d6a192c050867f06322a7c12240a1846a15bc0118687075a1ad432585430a6e14f470187a504861d64430839f0b2215f42c7887f03b2028404d849f052e036a43fc3ad074227cc11a856f0d0e1ad4325813f0a3206fc251847f00620912430c3ad046a15bc34386b50c9621842c8887e90c308d41d6856f0d0e1ad432583c30a22146435c886090ff0f0c3ac856f075a076404d857d1cf1218611a83ad04861d644f9868113f21314527485f8c1a290a29bc023075a08d4343856f0d6a192c1d6830d02820cdc1b88e07048608d42b78543047a14dc00a887e8a6f08c44db89a68a4f055421385268047008c43082350af60c4c18682350af229144cf888d0b3e14dc655885e8a6f287c2738536911b281c50c89af141a13b444648838032052c6df4861846a1504430823506260c342bc8a17133628cc4f789bd08063a4a430c883046a0c4c18683030af2226445088610806242c4f083790d4d2286274859f131625fc4bc868f1d3522666f4898e91070c4c18689f31416167c70b898880472114011486194920aea422c57b04691e9643088448f1b05541bb838317b50ac674a82b08a0b1e943c640238a0a008a42fc31f10bd1d661d683c503220e82282c6910a8d008e1d6802311321d6465588a11186380c4418a01137e10142828b6c9107167c44189f70f1626a2461ca071432167c3c58e03135d228601188990eb208d41d6856f143622843448ea69143260c441899c913308d41d6856f0c96370a280cbdb0d522fb2011c0230eb232ac2808689133e380c42f488d8b3e1e2a42fca45144e26444e0859f1d7d1e2e3478ea916d914061d682350486381c4f98c330a02302c1e081850f161d664f98a348a6f26d475f8c58804727cc11a8e07075a090c3418537186614046058681078622844468023141e2264461875910bd283e0c8868313e60eb412182351822363c2dd801d08362d8a011c4e90d061a040118a0f181a266a011c023004a16ec6578e3386e23902606c3ad046a1a0c60583c30d0206444f98243141e30446c7899912fe100c3068c0c911b228411a83ad0486381c4f986831866140429b888d046a0eb41218e0713e630cc28086810b36385e4d68dad140922364c4888d141d228611a83ad0486381c4f986831866140429b8a0b114228cc6f4ca1d0eb226ca450c9f31142283c4c74d8f846a06441d685b51c2e02842be8e37149e015402889f8995713a42768a068f17286c4e08939144e13a43c54c119ada0fe44fc4c0b9a821af2507c6890d0206444f983ad048608d46c18a0f1ce52d8e66989f8941f1a2409e857d149e375c4fc450183220eb433b8501004a35b41fb89f913f70f0c6c7839e93f315bc26b84a3013637a226bc4d909ae036a4f9c57904691e563ca8caa93af27ec19045558c421e542aa42c78b660b1a4dbcca51363101c28d49ab87821a7462a49a7846208f40194991933e2db44e04133859e04ca4c0c27f0c9a) (q (ReplayFast.packedGroup 6 0x21c30582870512039c0ba834b17022dfc53782d7096a1092144c08701022e9458e86e1174d0a1e346834d069e1774457418d870e032c06480271e1205941e5813307120632099c08516822e6c0998b78831b02045a98ba116fa04ce0ba87de821f112c04a40e5819a03243fa85430a7e162a02ec0e500b903861d98dee811706ac5a6405d817e032c02e83010115017611d805c81170a2c045409596922e22045c05d0476022c04a860d070e032c01482591eae03240438077004e0214041816501c204cc411818d021e2bac5768ad5154a2b0c54684b505ae085c0f187d0821f3ce402e8f570b7a021c03b808501060be4154810f15462b7c545860f03c612d45b9418d810e020403b80850106297c5358a6914b2298452e8a57042e12d40f18ed8826702040c6813314d2177452e418d95d617745614133819a032c08785d90bba198c569410f9e72021c0428083161a2b745568acb152a0b5c10b82a903c6043c41287cf02661c942308703031d025602e860b0b521a6430288d104ba3ba2045c05d1eae021c0408077010a020c305828b0e0e1f5c43188c90b4610ac5fd886f06da0ee45548ad914ca2bfc5738a91050e0a1414480e3096a0f940f1810f012a02f4690845d0e06022c0c6442b90c63d5c04080851c9a2124215884710520dcc12e8ad714c60aa457245a380ba3d5c4648863019602140148083118209642d1876f10de39341d383a3108e19fc3598e17114a2db439a8bc109da22c444e476f86da0ee42ee8ac68e0f017430587070f2e3d5c06680cb0cc50db6042808315ba0db455647078b521a4c302825d0d550176145805c8c1b032c06483ca89d719e4275442b8c06021404183a709de3062145c0bf1bcd017602e80e591a2023e3058f0880bb023c14580cb0052096402e80e515a6176445e416d952e2a2a02ec05d01cb177445e405d819600a412c80c9004e0174460885d01ca225c0b68a8902aa200a072c02b003214fc43b841b08862b2202ec0cb00520964064802700ba0594544405d819600a412c8087159a0f9425a808114ba020c55080851582017406680c900ee043c0f186bb158e0b641c4842b0a3a18342c5854d031e1c1c381876f017a11a407180e50c3a2b0c7028ace8c1b163c2c88acf156203940d487d288570214560808315422b1c1c481e3021e10ac0428ac101062a84563838900560064421860d088622e444a8ac90a7e106a421c0851102213443988650ace14fc3f6882b19e621c2215c087159a0f9425a8083154200ac00c818f0e021c1c69e876f0856118c221848108322b22396c5190835023e145860b116a1cb4421808f11a1212604280831aa5023e3058ee9063e006404280290106023c1d183ab0489023e1c0826d0192009c0b285d700ba021c03b808301c22b840478ae715da2a9454682d903ca0e2425a83e51a7e1fa44248d3d02aa10c2047c5d701c22b8443e802b0032111c04785430b1e106c3d8408f819a032405f8081010608442708b0114da2abc55e81e50352023a570c05d017e021c03b808501062a8c56f8ad915aa12d41f281e505a634fc69e842d088e2b847afc58f1985210e3058f5f1dd20e0c4214f5f9192211c7b0837d1ebd3d86041845f10de021443183b915b20a1411b88289ebf032c05f860b04ae08dc180827c9c9b021404183a91c991cb63058f5f1dd22342070c0c901020384530872d01e234e453640e181c603940708aef1a722aca7afc25d1ebb182c79ec6bb0c0522d634c85b11e790a2e45a828b11a10db61c48afc8517182c34986ab0d26182c1c1838104ba175c0418aad010a2b7406580c9003200a45658605042e148433e87171a5e09141538cd705160db245ac8bd10fa183445a4f5b806200bc18e4f598c8a175262bc69918ad3d5e042808716b13d561ce86808a9715ec2a548ef91de23ec09888d29ea71a0c34385469ea3157c6664f4f8b3a346668c85be9e9b16745e04f4b81d63822488c21f0e9d23ce47988db026224427a4c6a106dd155622e85549e8f190c2d886369a830e743788d409e8b16c432b86369e871a1c1d98dfe9e8314b466a466b8d0e0d9c1b581f7134219ac0b34f3f84560a7a757c64d1d5d3cf632b85fe9b8f00746e34de99bd200ca749c4cd1d252a7e0fa8a9e9e771a6432b86009e73015c02c805d152933f635786b103a9338e34385650d692ff62b1856f03392d0e67184e719f920c627688308493190c14a83a3073e19f408f82490c7506b60d68b4303562ff279bc5730a3506b60d68b42967f06b40d38b3e9e6b1a243404f3385ba093a36fc4b90dbd3cc6266866298030bbc1524b55897a10f25a3cb470356069c5aa4b47968e06b46004b8997122caa5a8cb51163d2e265d281a917252d465c481a917312d0e5a881a716853cbe01584189e5b08ac14e4f2b977a11245dd4a6f94de112c5c24f298a9a0672793c22b19cd3c961f284b508593c8e25d8d129e43066c78ec01b1e393c7e017801b0c8218fc20c438f86120e3a72ec1f503352dd60fc816a82fb05f472e4a7196ea05d45384e5d83fa2ddc72e8ab49e3b00bc20c4f1b806200bc18e8d6c9e3305bc0bb8b249e2f0ecc32188c283e304640f84f118086052a787c0fb04213c3626183f1087d00360068f0b80261f42601cc030ca13b2631f8ec89e0f11cc70d4f058222) (ReplayFast.packedGroup 6 0x2c9c1af835516322c943698a5d14a91b4e0bc81590bde1b4c038826110f90b6616a8b2304b629a2159c2b305b22c9c53786bb16660b6c16a8b211cfe2c8a16cc317043629a40178a4d05c20b645998b210bf618bc44488c894df0f04159ca69005a1c9c59982d51181086e5348a6f16660b6c16a8b2116460acc10d4a7389922caa537c4cd14d20b340168a6f054a2c8416788c094df009c166802114d200bc00d8a4d1b9629bc3318a718be631b2537c02f004e008400d8dcb14d2048435d83a79dae086c1d34a6d8a3a38645954a69963e299616e8b2705be22023ddc4b3097212dc5978b2b165a021c3dd4a61963a2c8c1ec8a5f84ba2c9213dc5dd04f62cc22accd17084503be0778558935f113c24dcdd31651076e7a08b2a81df126c59781db01d703ac0778a5e8ab329540618d4884df09bc591449b818615640ed80e71ab62c720edc9af163e076c0fc81fb03de2c64593849b163903b606b80c309c103a607680e914bf2c7403a8a5494bb01d41ec8b1c94b3250c58e4a579c022caa3e7c4b9096e1f3c59549af83f626ba50cc7d7163926be4a181ef163926761308b3092ab098c5924943964e096c3ebc3d316451de670c8b2885ef019401b80db1cde0b3417882e716422c7c591807d042e1f5c12680e91db21c7c17b875508a63754597861f0ef22cb2464c4cb087d17a616685e90bae07022f4c5e91183096c59145e988960f9405d842d0eca1b5c21080b1006e182c52682cf1c2601c45908035044a32842fc85f304ba2c940bc8b190bd228645ab48bd8b22041a45cc26716450996132826b1646195459848b188a222be21c83e916511f5e01b85dd0bb62cac6d38b32886b0e240c740f1966612cc07885d7059a036428e8435163201640f38251163e0bac59087d71d1d09460f38059068a22bc69f8d470e32003c12848af8012002c62948a585e2203458f4435886a34aa44ec2cd05ca0b9c58f8b27042e0d1412886f91d95225e2968b2a912b046c4ce48818d762cca3adc175085f059458c415d8eb61bcc217833906be0d5458c8b2502f20572217cca919422cac2eb85ed085e21f62258b3090ef003c12640fd80be03f406d48739afe2c82438c0b3017212c425784b316562cb459980871e1a3a4c3f18b2290cb35b4733485d80c629340358035043a00ec0198d6d165121360f78f0e908704646aa482b83f2059a412c6bb164d208e2668b32903303ac03744d581e2135240ac449088229546658b288e2b01f438a48119642396458d4045808a32ea407c0130121203632a8b310fa2200e13b8a548fa303c416f84490dbd193e594848d1e450bde05785db0a421c7c3aa864f0c3a187c59682f719b5193e2ed82d10c9d0a862ed82d10dc601f403d800b16422c6c66c824d07360bb4153871f05421d54328c61d0ca11b8e168805b0fa21bac3988215042e1e641538b210ca2084c72b8ce70c3a0e5c61742f783b602e417b84cf0ef20d4458e81dd0dc51de626180650bb60b447378b210a421c7c69287550d9a194430e8b15091a2ca470785599a92295217bc0b9165e195459582f70ab11b8e2af8b1a8ab30fc42618cbf08fe120430e84d31baa1e643bc42f7965e195459583f100ca176c05c81db006e0b44526855f1636078c58c853b0ab61564786816702d6006c19c89af049e16c438f8eeb0ef6120476f4067965e175c16887ed006e019c17b86e3096212cc5958b3300ca1f8c58e81071b562c9c52d8b190a7633523f6c0010016346a3f1c5d703de132403285fb0bd62c7c59882d1006e19846c480db165e03ec52a84530f661f3e7a08b2c8f6701fc25786e28e67079c3998b188cab0b542ec84b10f9e1ecc32a47cf8bb2111c3cd86108ec72c8c16a84b101e211243e78b310fc61d8c36a8d771cc91f8e2ec87d78f3219523e7c2d501e2112436f8261163d1dde0ed8d9a8edf024459543e38bc20f8c25c84308e4b0e4c1d98ce68bd30d7c65088b50fc117962f485e48e0f0ecc04c81d8835b06b45c6436d87560db2099c4ed02651b862ba84a08b4703ac3bb846189063be2215c1f302450db666b81f3073d0d2e4718955025e250a17cc0ff0f9505f65bb8ab502fa29cc0b98a86855311242208b0a85170074018841a851305041d885731b7d0636322818c850f13a40958506831b15c42068e3c826711747428550821f114c2288bb4806f03340158dc9006d03ce3248cb2806f00dc60488d080bb19e433e85fe806f017401b88d080ef309c0ba8bd8806f03cc047803700ee0a1c1d68dee80ef03240138165017e020400c8083028a08240878067051605c40bd8bbe806f0324013808f02ca03cc06580bf00320f2c144814504120634043808100ee020c0998b1b172a2e3c5c98b8701be00dc16c81e1089612d46b34289804e020400c808305110a2e5388b8681e702040138019010603cc144c287039e03940a54287819202fc68a410d8c16112c08640f3819202fc10480f3031b03943f1410f8fbe043c3f640f38032009c0a280870102020c0c6809501e6112c3f6844b1056032c040802906f2080458e8b9f01be00dc1c08e130bae177412c8b98831b006401381450c1620340c688111e121f7c1bc80c9004e02140418165101e04cc18283230e6a1cf43a08783050e0edc1d383a30cfe1acc70b80e51032341c40a428780ce))) (q (ReplayFast.packedGroup 6 0x1f32081c021004e03bc16c405d8042009c077805d01d603a45978b2305ca362a02ec10300ba0bac17882e516422c9c2168b2280bb098c599807b00b62c640f180b1030a0174081843f1656042401680ef04b20ce418b82671a8e048c597851d09fe0efe25f858f0b15098e03d805b1632078c058818500ba040c6c78109005a03bc179825906720c5c6a381230a3a13fc266858b0d7616445938369163a098c3eb4103887e2cac010802701de12e42588b33165e0bcc0818d8b14c101760c2805b087e0efc130805c877f1aec1df8b310bda03a445c45ed877e2cc445c805b1632175c59383bf166217b45998059087e2cac25c81e3016201ec3758799085a2c840c583870ca21f820c5c05b163201ec0f181090162016437286ff07a6062c6db8b1c885b016c58c807b03c6042405880590dca1bfc6f081a507a6364c58e43bf964e061421f8b2b00b6008401380ef0c16017417983bf095a12c406d835114b10efe02d843f030a182c02e82f30d8a175c58c81e300f62cac02c80b10042009c07786eb0dda1da43a987650d9a17fc26680db0566111c21683e5165a1f041df8b21070e18c43f045ff80b62c640f1807b087e2cac058833d164a09a46af8a5480bb363c02e85ff0cf6048a2fac2e705da2c8c59080e90e29179e3e78b328b470d14412453b964e39bc59044d380b62c64010802701de377c0828b271af60d1458f44bb807603ac2d184d3165a1204763443f899200bc6e4436386c601ba21acebf06c7001412543598fda1f3219dc101163a05d468f421b8e021c6410b80bd868a092a02dc02f04362ccc1ac805b0e362caa02dc0bd04362ccc1798b1f00b60bbc5908217016209342ee8b3105ea2c9c6bf833b03bb09d4592405b817a086c59982f3163e016c08c8b1b05ea2c9c1778b210712085c1748b2301d2077406c807b0162042401787170e3234bc37f8d3f051a063c25a861d06c50d6605e821b16660bcc58f82ef1642085c1748b2301d20bd459380d902322c6c08e811b016229342eb85f116560d6438e824c843702f410d8b2305c60b945908b1f086a1c5c21f85d70a4110fe21a8717017a086c59182e5163e0b8c59082170ede02f408c811b01b200bc66e843e886b046458d80bd04362c8c1738b2705c62c841c482e5163e085c0ee80d9016204240178d2f0dfe0a340c7861d0c3e0d8e2a6847f1659086e21a8b2b04360d8c58f443584362c7c21a8a5500ae046458d80bd05e22c9c1758b2101d2031408480ef09721f4c0d283d304122c7221ac21b04be2c7a022c80d008a2cba1a0c03b115d086e3e780e903ba046458d807b016202f406c802f01de34ac59585e10f9a0ce46cd41dd817a036406281191636047408d802f0042009c07780b903ba079458e8b271b5601d43b982f1166629545918b1f04362cac3e88d39165d086e0778a4d05ee14ec59885e7087d02f60178341017a34ac59540bd886a2ccc013802101de0d0406d80dd017a2c9c10d8b1f02322c6c05885e1097217d458e81dd097517d606e807506a2153e40a86df14a912ee03d87cd067236d221ac0bd10490d063698340868f34e458e4341895a086c58f8119163602c41a081dd163a133426484bf00ea2ccc5958b2f14aa178440a8424868312b410d8b1f00b6046458d807b0162006c3758d3f1a2e34f42668b33068e130c25d8b2b165e178440780c70f6a0d021a3c119163601ec05884ad04362c7c02d84cd166634fc69e80c700362cb426484bf16562cbc2f08d690683332452a40bd8bea133405e87030bea1b1408c8b1b076e086c58f811d023600b452683410bae17c45958359068e2c821acc1e501620424017821707121c54290818f096a1c5c2a68b2d1a5e11fc30e828c868f195c1ac4341817a1c0c2fa86c502322c6c0f283b704362c7c08e811b021200bc016866306822cb443e835919a62c842a68434868300bc2fa86c502322c6c0f2821b163e016c08d811d0cc602f43a88703076e04240168a4d0c5e0d6459086b707121f4c3e08681031e0d1c1a0859b0a9e1e9c38583d7036918be02d8a4d0c3a1adc340862f0dd121f602d861d0c621ba63748b208cc7293438d8b2b0cc612d4596471b8a76232205ec02f023604742fa81191636079403d80b104362c7c02d86c5017a12b438d83b7005a293443e8b2b096a2cb433185d70a422c8431883588cc7198c444c62d0d6e1a0243eca4d0be237c2362c021004e03bc06e80eb01b6130459745f58042009c07782d91666046458d81e504362c7c02d807b016217d43628d3f1a7a21f428e853316561784785843090fb1b14017843b16562dd410d8b1f0bc2046458d807b0162079446346c58236046425c84b716562cb466e8f0c8beb03bc2fa869f0d4205aa2fac5d71666046458d81e5076e086c58f811d023602c40168a4d0d0216c41ac8b210e2a046c08c802f096612e45978b2b19ba32da1acc2a51dae0a7a16cc0dd01d60b6406d421b84360d7c5938359164a0f3446042678972099452a87630892099c36285d916610d8e10d811b023a29341b1868102c600bc2fa843a8bfb17d42fe86808da703ac16cc4bf165d0b367418762843703bc6cd40b1859a086c16c8b33005a29a4058865704b10ace597835101fe2c7452a8175089601c2058c33905662cac53480b70162042412d8b2305a6) (q (ReplayFast.packedGroup 6 0x2c60588b23164a133c59880b306a22c7407f8a5504c22c7c08180eb1631040e19f87b681d700446aa40b3898236f2058c4c1020a36f2057c5430c35024600880ef1a61017652a805b81ce2c740758b2f01de34e202cc1a31635004e58e8a5502ea004c41280b30172018c022c607163d004e02280ef00260ba46c54045802200a400c802b010e00dc5968b31096a2cac2f58ed280272c7452a8b2300262c7c35d89428027296c4124011949a00bc21f8b2b00262c6c08f8121002212b425c84b516662cb42af888908fd00460098b1b00b62c6405881090042009c0778091015e057c5998045099a036c0088b2f06a21c8c07f8b1d164629540ba81fe802302bc0af8b33008a040c048805d163e10fc595805b163202c40848059163a077c008800d0ebe295413d8f1880b310fc595881502be2ccc03a8a5500b62c640588059012202bc081804501fa35d20afc0af0042004c58d815f16461c8c597843f1656017458f85e10206024402d8b19016200340ef8b1d00ea153a0afc43f1656017458f85e1015e040c048805b163202c40108027001a077c58e80751b1229543e88b2e815f024402e8b1f087e2cac02d8b190162062c0578195166617841288b2705ce0bb45918b21114a1484597871f0eca3a2c1f18b2d19722ca2057c0d90122017458f843f1656016c58c8109015e03ac0748b2f1646134c17482e302be2ccc59086fb0bc215620cac09100ba2c7c02d8b190162042417a82ef164e2c840f383451b09062e048805d163e004c58d805b163202c4084855f165a01fc0c5819516660bd459381e71add06560c580131636157c596854d0122017458f843f1656016c58c80b10bc209443ae8b270c3e0bb4590418b81b2024402d8b19021202bc07580e9165e2c8c26982e905c6057c5998b210dea1dac0c5409180ba2c7c21f8b2b01de147404880eb01d2040c5978b2301b2163c26982e905c6162c5998b210bc2108c789818a812310fc595805b1632147402e8b1f00262c6c0588021004e02440ef81e7163a2c9c03a86bb14aa2ccc0ca8d89165e205436f41958b22031406c8ccd032a083a048c05d163e086c19c8091164e10fc595824f00ba2c7c0098b1b01621c5472c8b20849f1784440421b81222c9c10d8880812310fc595805b1632017458f805901620d14048821b1666011469f86d10e32093c2ee842716620d8c401424f816201743e68b1e8437017458f843f165602c42f087cd087e2cac02e8b1f0bc219340098b1b005e01f403f88bb16422cb4262855f08fe18cc523409180ba2c7c0098b1b087e2cac01780d9012201f403f8b21165a0bbc2af847f166618cc2f08a471175024602e8b1f00b62c6402c80b11a7e1c640488b3305de21ca048c43f165602c42f0824e80bb01741728b2305e22c9c048818e8317004c58d843f165615342af87711659024602e82f105e603640628013163603bc6ca8591032a351202ec0131636048408f805b163202c4084802d149a040c048805d166629c402282590672351c07ec1e71049017602e80fd14aa10fc595825b0ec5024602e810300262c6c21f8b2b00b62c64058851d0122054c10d8b3301fa29540ba8b1d0b22062c596807f04cd086e02d80131636048408f802d149a29c412c86bb0d3a380a048c05d0206004c58d8121023e016c58c80b1021200b4526809114aa01d458e81df01fa2ccc538804504b20ce42d340fd887e09945954091887e2cac02d8b1900ba040c0588109005a03f404881df03ce2c74593821b018e16440778210843710fc59586bb1666008401382cc831713147a840fd887e2cac2248013163600bc03f8001165a01b4262855f08f21b5c240877b09a1024602c85a70dda361c19c8765000e09642eb87b480bb040c0098b1b087e2cac02d8b1900b202c40178021004e03bc5978d89097e2c7406d81df01fe29540ba805d0a3a163c2c5854d0abe2cb403f83e50dca1da46c3876b0d9a00ec23182b3165212043ed8b3080bb004c58d843f1656016c58c80b102121d7c278807f088a2cb4594855f197101160098b1b005e00b403e807f16422cb42638631054a066423f400d9c4200342184013808a004c599805d163e016c58c81e300f610fc59580b10212008401380ef05d21b1404880db01fa04040828a55163a2cbc0ba84b10b46169a048c013104501165918045164e004c4404045808a03a40098b3300ba2c7c02d8b1903c601ec21f8b2b00b202c401680ef01221b943e1842d03161dac28e8b21070e1334152861d0c622cb41f284690a9a162c2c8818f87a62c72048c43f1656016c58c8021004e03bc25684b101b62cbc07f835114aa296c58e404581d2004c599805d163e016c58c81e3087e2cac0588109005e036417a82ef164e2c841c4821b085a063c25a854d165a197423f401380ba2c7c02d8b1903c610fc59580b10bc212e40098045164603a413183450bea2c9a022c01301b210fc595805d163e178402d8b1903c6042407782e305ce2c84593889d07120d1428e875704c61c5c07586ff165e0ae40c74013820610fc59584b900ba2c7c2f0805b1632078c03d805901621bac3768d170eca098c16c8b23008a024452a8013000a10c40aa8d2885b3016c58c805d163e098c19f826d1649098e21f8b2b0972016c58c81e3016201ec02e8b1f0bc2) (ReplayFast.packedGroup 6 0x287c1f48b2d04c22cac3e48b30812303ac58c8b2703ce065452a8057000e037402e8d2900db05e452f405b832a295401d805a80bb016459380eb1632001c060819514aa004403e807f000200240058b21165a087c3a78b2900b61b343798d25017a2c7c12e8b2502f21afa02dc00701ba065452a801101de040c035835100b9016659380070182004402c8b1f00b601f403f8b21165a0894036874f165101b602d800900020ce40758b1903ce001c06e819514aa0244591810502022cbc58e844f02ea34740364091800e02441a8818e8123065452a844f01221b5c3bd84d4812306540818a5480b703ac58c81e7000e03740ca8a5500ae1da4366806700b6040c5944067800e2cbc1a881051431016e0758b1903ce065452a80070672030405f8011149a096c59186f7164a0d4c1ad821d10c901660758b19164e079c00380dd032a2954303833901d62c6459381e7000e0374063819514aa05d458e835102022c8c02c805b16523864595844904c600040058df31d7d016e01d8103089e359c366800b1a4a092a02cc19514aa001c0758b1902ea2c741238b2703ce037400880ef0a3a1a8c3e1836f16360c4c0d1852d032a2954003835101d62c6406e8b2b0892098c2af80b2801b001c06e819514aa015c00680fd165e11246ba800100dd001e0038b2b0992001c595819514aa024458f805b02be2c640f38b2700ce03bc0f18b1b010601946d58b3305ee2cc47378b2100b21b346928ed503b901660748059165e001c595819514aa040c3bc40e9800e225a02dc059165e019c0038b2b00ca016c0488b1f05a2065452a80e9002203bc0c58b2101e22ca401d844f0206359c366807f00163494596824b09860ce4737820f164d03c60038b2b07d2062c590808500b22cbc0038b2b00ca016c07781db087239bc06d8437164e0bbc07841db80ce001c595805b01222c7c07484cb09862ccc596807f043610ec2eb81db0dc62c9a10dc05b01222c7c16880e9032a295402b8067000e2cac2618b2d00fe1bb43aa84cb16661cc415380d903162c8452686530c3a14ac2988f3e831701645978067000e2cac02d8091163e0b440ca8a5501d2015c03e87151d1e34fc2eb87990da2040c59483e9083e37c45968e711665040e01d844f1031016603380071656019402d8091163e0b440ca8a5501d2015c07784bd00b202c401b80db05de2c8403e81031a7e1c5436885d71c1e32f4594410380b2001c5958065097a03bc058803701b60bd459381e50e662c6a02cc007165612f4032819514aa016c0488b1f01d203bc10d81031cde2c8402c85d7197a2ca401d818b0eda1b4438c806b02a235fa0c5c007165612f402c85d708720f840c58b2d166603bc032821b020639bc590861f00ce3604232421783be2c7202cc18b165a2ccc0038b2b097a03bc032821b020639bc590861f01222c7c10b806700b60b4400885210e2e34bc3b5828d070e137c24084670a9a062402c421b83162cb403f8007165612f4033806500b6024458f82d101d203bc10d871503b614ea10dc05b01222c7c16880e903162cb403f819514aa015c0338007165603bc2eb8cbd16aa2ca401d85331a522c640ba834683b7019c02d8091163e0b44074801101de086c3e64103964e0784081418b800e076a033c7cf1666057c58c80b9000e2cac02d80e9032a374c2968b2900ce2cbc00987e31d01019e0ca8a55007602e40038b2b00b6024458f84af089e206459686cd00ce3c320afc0070315054619c801101de05442174153802203bc28e8153049d040e2c98b1c81fb17842ee80b11665001e0038f5f165d001e210805b01222c7c168819514aa03a407787d102be11242588b33084a175c0038b21010a0bbc06d8061163203f4081826380ae1da469f8d671aea1b3438c800500e20554125400781222c7c0ca8a5500b61f44599882501222c7c10b807d0962065452a844900b60b440748057002203bc0038d3f1aea1c6428e824b068a093a003c4b1032a2954224805b01222c7c168801101de079c58c826304961c7c69286cd1d7e001c0b3851d1bf1098e0f38b1906721dda048c05b01220bc4593825d079a2c92048c091165e018c07784bf01b600dc4ce409180c6016c0778261166200dc06d84c916561954411405b80b62c8a037c4491031016e02d8271166101763ad8b1c80b709bc02d803701de176c2ee8b3316560ba46d2405b80ba065452a805b00c22c641368b2502f2200202dc05d00b601940318f5c80b7065452a8063163e0194595806100b62c64305801101de2c9c62c82dd03ce099c30384b10eb60d1c597405d84c62ccc01b860b032a2954077806f04b62c7c30182df04ca036c02e82e7164e09ec0488b1903ce0d143e7835884f7065452a8451093501be037826f84b62c7a037c2631666065452a80ef05be09946be8b2100ba148469286cd00de2cac25c826680df065452a88b1032a29541a0806e84cb0b7c0ca8a55095a0994539826788961092132c19500b9098e01b80ef05d23342128c3e907e22ca4596844d08c106560ca826e849f059c58c421b8672083e1a2842e83ff1304270419580ea2c741ec82731649062e0488b2a82bf2cac58f880d1045019e26782d101d2015c2eb87b30fda2cb43b4806709662cc42f58b3281632cc413a80b0820710a4059c07f1659))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c382421b880a139c0958eb6842f0774650839e80ef01dc57842158cae383431e86430b49084e34e8a0c841f1acc1c186ab0cf20cda081c5190205078e028872c8297014428c8ce102950776178825883b7061c10083b91a2238c41c741bf88ba1e5431041958c823b320c7c2570bf229c4113831c83170f9c4ef840113e9057e2978b7482bb185c07780fd0c05054e2ce868b0cdd01c6262807082a32c242428b06820b2cdc5f4410380a22a0420d41019bf610da00ec01d005a051a07ec2f11bc503c61998e7681df185c78440eb869603ac095813111ed03ae48a8129130d03a60ea804903a5034608b8a508183044c0ce40bd86fe343205dcdfb087502e64f880b790be28fa05ac031053a0a8c177821881670ac42e040b1881e034a048c4ab094e01c61f5847e80df00bc00f814480db01b4095812f128901b64ab8129131101a64b58129133d019e0338b8317c205fc54c406780ce2a0c0bc8bb080cf05cc0b88af680bb07d40d1405b8d0a3b9a02cc64909bd015e16b8714808b04c4777850a80771a246a5403587fa171a009c643052a18ea008c4a10952003e07c80a4801b0eb43438dfe8017044c0df4009868a1c8437c8f32800f013450f400588da000e3208e0c800303ac58c800100122c7c0058003164e0b4c19e89551645000e0048b1f04b6002c19c8009163e03ac58c819514aa001458e8175000202ec00380dd1646041c16a82cf00062ccc5908b2b016232842f4860b0bae17e45968e0b1db6193a005c009163e03ac58c819514aa001458e81750002001c06e801101de0034591810705aa0b3c169800316662c845938b2b01620894225807100161b346938b1a801b0024137400b87363a1c72b81a30ad21c1a004ca6500010016000800702022c8c1698b2705aa2202001c00105a62c9c1678b2105aa2ccc1688b1f017602dc0758b19000e037406380bf032a29540088a4d0bf632a41aa835d06c22c946d781790a3a21740ae86cc8003001c060800100122cac001801306a1000e0008195001a001c0838005165a2c740048b2b01d62c6452a800f163e000c36686f31a4a335420f851d0bae21dc3dc400581d62c640ca84b70009000e58e800f163e03ac58c819514aa05d40068007020e002c000800916560374035805b00062ca465e82c50bae14743b085ef0f71003e005800100122cac10e87270bcd003600080b901d62c6400380dd018a065452a80ef020a04043dd8b2f163a2ccc0068175163e1aec3038b268017000405c80eb1632001c06e819514aa0ce40058b1f0676000419c800b163e003c26780091656001c0608195020e004e2968870801f03ac58c8007032a29545978351020a2c743db8b22801b002459584b3166617ec730400b80122cac12b8e60801303ac58c8007032a12c425c8b2f06a200160098b328003001458f800101d62c640ca806d14a900060758b190012085c004800f000a2c7c000804500160d740068b2b000e0d440ca8a550ec62202006c00701d62c640f18b1b149a398470885fc8017001c1a8800900d21b543d48005163e03140ca8a55038209842eb8b3108a61842004c00f000a2c7c0008045164603ac58c800701ba065452a80571a5200d4001803b0b4e2ca419c80b2800303ac58c800701ba03140ca8a5501de01f403d80b5000200245908b1b00d60e6c36686f31b9a0562002c0eb1632001c060819514aa004402c8175163a0d4400586cd02062ca4002871f0e321d94006807d00fe2c844888b2c801b065452a800701d62c640ba8b1d06a2040c59480dd00ae34fc0a98dd3165611246e2806e800b001c0758b19032a295402c8175163a0d4400586cd02062ca402980050eea0404591800f02f22c9406e824d0496175c0a8815504ea00345988b2b054209446f88b32800b065452a81031652001c06080bf00220854002803300de0fa4595400b801e065452a80eb163201640ba8b1d000e037402b8011149a3494005876902a2078c1258d7f163608545908e871cae084c0de82bd0d69002e03e807b00162c8458d80d10495016602c8b23001e03ac58c8007032a295402e806703be2c741a880690d9a1b5c692877b01222cac3e888808123001c0758b1903be2c741a881e31636031c06080bf032a29540088a4d1c22024405e84bb165102f602983e900660854110824d0a72175c6dc4091800e03ac58c81df163a0d440ca89af14a901a600380eb1632077c58e835101ba065452a8e0900e22ca440a8dd31655019e02c8b2301d62c6400380dd018e065452a80570ed234fc69487d90d9a1c64002851d00e209342138a5680bb03ac58c800701ba065452a807d00f602d45908b1b01a2347a02cc00f01d62c6400380dd032a29540808b1d03be347c19c804500fa01ec408404581d62c640038101163a077c0828b2f01ba031c0ca8a5500ae1da469486cd000600ec038875f16521124536400f81d62c6400380dd032a295459381e7001e2c8c0808b1d02ea0114460800f800e03740ca8a5500ae03ac58c8b2703ce017469f87191a661da43668059018e016c5948091163e0d1430387cd086a02f403385d700d2003c0378ec3165614746dc409180b203ac58c8b2703ce065452a8057000e037402e87690d9a016c5948091006a02ce10e8007018a030405f819514aa004412c85d70066) (q (ReplayFast.packedGroup 6 0x3c02047c08f0af2279a149c2a518020bb435e428d8b6239ca143c3b7066102f60c382871c860e3a047c9df13e21a44047860b138630244f2897f05b204bc485408f93e2023c4e180bd12fe242c4f3830706f21a9c2bd89e0817b0a344f284e913d225cc05e89a507720a4c4f786411e2a0b8c4a742938612167c1428ca30e9a279c3d3857b0d1e278205ec4e9121602f474d894e817b3c541d88641017a27bc3c0879f169d0a3634183af0c9232b44f340bd967a02f2047c9d913ca27a40478a2b13bd085627482bb1a6e1df2047c9ef13b2277c4f289e9080a270c0478215051a06144f682bb0f021df43cf87491dfe0b4c1c5428d8d221a0c2d8834303ea2a743404215811e085432b85b10d321af40fd834314922a7401786811dca1ab431a421593b6277c05c89eb080a27941a389ec811f023c33986770cf619fc4f883e90526195c17a821506623ac421f864319ce37ec29a84c905190a4e4ec89df13d227c425d89e482bb00b473a408f811e1abc4f8829305ea32fc0ae429393b2277c4f889e9080a27944f684e90b3a0aec3c0877d0f3e3bfc3058ee91e120e0c4d28bc112fd023e1498cbf13e21a0c34884c508f20fe4340830302ba023c4ec415d8cae05743cb408f93be279427489e9080a27b42ce87bd05761a343c089a50f3e023c77f40fd8d3203f435e429385260b6c4ec89e51d6227a44ef84bb880a270c4f689e70b3a13a42a082bb13c21e043be868b0f3e1b0c77f83090717182c78489a4868f288477f42db8526276c758841513ca02e430d89eb13be1874274840518b6303c64b8459138a0e241c58c8b0d7618f464d859b0b6e0b6c68c8a07192a177c6018f2485270a4c19889f10d061a443cb822b0cba189c14e86b5007601141d989d9068e253a198c69906610a4e14984bb0d061a44793864300760bd435a804513b20d1e4f489df138627b44bf89e10d161674183834689770a4c25e82ed053a16e435d86350d5a12ea25ec9db0c860bd44f2841513be186c05c89eb080a303c0c389c285270bb414986ad0c8612ee35c8f2c85270bb414986bb04590a4e14984bb0d061ad4392894e897712ec33886bb0c6912ee1a086b4897319f435d8636815b02b475a80490a3512d632084730d7618e2259c9e113d227644d28b6d1bea2d72258c0150bed12b632b8cf4893700544d343e1802a08c44d385b707c111b61e184698cba1af20f4c1e903b1119e3228cc688cb005409e899a88c704440b34461912a059a21fc5b10c8618f42d28aa682a305445334435888a3132218c687085f15ac35a4065888a30ea031c155060a1492030c5770d69017e0a08f36804b159472540159c660054466401782820ec479b867f066d005600b8e550d2e018403188a706d60c0c43c860b002a147c2a085430c32185c012880106f220f2012c01500be0de43ff87f7004a1fc202fc833107620b4012c4e70d1616742018d18802f3ba430c86171c8210bc425885b0fca21542a0854310a2109c425885900ca018402f8025002e106c4278403160a05e45f3442f9c820ddc402442d82ee2ae2214c5b10cae291a14dc29b074910960288c5c873b1a041ce8f2c85530aa458b8ea919390d2631a863b05de3cb2154c34905522c42211c6570949103e322840d0ae23b3a010c02f00421f541a843f780aa15d435884aa834f069c0d581a91751069e00081a716b50fce046800087d3156c26283f687cf329428d43e5981a37a21f1cbcf17ca0f4c5eb43e18d0213fc27e8032879b27041dc89d485ab19ec16a4105966e041459d848917e90e6e30c8f0886ff1ac41e08c6513021af21b1ca27084e290a1b0c58f09b5072e1d5829503950d763438db286b720ac1b7435986be07721aacc851dc2311a1a9c06d11ca04c447c435186fa396a1a5c4f509ee269a1a3c13109ce10144ee4341876625aa19ec3c71d2d0bde080860885af13b43c74045876615ec02289650af6160402282f70756273c16b837912550b5e16b812912550b5e51781af830e354439a873d0e921c346a783d71a2101162c0857b07660eac1d7853f05ee06bc4ad8a091396278c48f8379008a08ec51441af8a7e06bc4a589c7026208340a4890306f208045cf838111061b220d7c1af12a61fac46f837905ad06be0c3833d035e04a448941af92260de40d7433d830e13a419e87891d290cf61bc892885b30b6435542f78af60ecc1d782f71282080447a42f785ee15ec2c083af07660eac29f897b128226344c28d0311e9024635986b101210cee2bd8a3c84531fec11482d285ef15ec1d7899485eb195c70642f183ea067a175c0191e5d0b96013814482c719f433d816302450b8e0c384e90aa60e3a16fc22f047200ca16cc37105af3bbc68341af9aa208040d742d582460b1a034c06912710b4e1dc838e85a32eac7538bce808b100c02242cf9cba15820d0c11f03410b367128cf8842b16c410a4251832a0942154c447055109261d58248858b0a2470f40238b7a008a15cc57113610ace2d88f3a856318fc6f542a3878627ea150c31713410a36349880884f7006c3e2426f87d20fcc28d4267809e342a132c55f19a5098e7818c7884b704fc09c82c684970ddc1dc824a84a308d4127c6491d990936349825d1dc5092e1848d04848f1a74640831307822312112c3c30745087e3248e38843b) (ReplayFast.packedGroup 6 0x286a375c6950d5518863108a128daf28dc2018a10885b098c066c6d70859024e04085cb010e02fc06680930945176e32085cb09610d162248bdc8117022c1a28b4485a330fc2248c3c82eb0b440bd8175170917662ed85d9088a113c64645db99122bec2248c868353176c54d4001812a22442228b4700021bac0d48b908def2ecc5da844517711bd622786f3889231a2376cef515051bae5d1844517491b46250841f021918f6017841a880f0a2420380168c3f15cc2ba84148bbb3a9c54d45db97ee113c5f645d995fa110458045b999aa18f20b6c16d02f206045e58bc30c3e2f4226fc6eb15890cfe19f8297852e1b4426f442d996210b40bb84df95562a52268c4b30b7112a62b884a885df105420d83eb0c82086401785b70c760bbc14e8147149d130626085db0bba31f2260cc430bb231220a8c4df0982134406681508c7b3a0431e46eb9886112462245eb99aa17ac38946df85de0a7231bc6370c72021c258405180a2106a21ac4350dbd1ba649a8969137a285c4e980bd14651b96017801f028d1b8e086808e86af0c2c35083568dbf2b3c5648441159510d621a844f0892312a21ac43518a10aa6574844115d5043608682a882db05b40bb833f15611b5e0bc86d1052d10b621682968da3113c2228bf08a27132470c426384c61b446c68af6880f146420385128dab19141ae43fb8cfa0fea2dcc5b9066d1b4e51c8a23084e279a368cefd08822bca0f1c05103c600bc0a346cd9cc20fea364c693070632ba362c89b157d0ef627986c507d615821a7c2f30d79055e1de8157069d144e28983368d8b13cc4db46bf99a6128a2fbc20112c5131e09f8139098d16b66778ada86a717dc0a3406d86a601b448b44858f4a28f21f3c58909090be617c844515f10e2e1c583e7127d13d604c80da80bf13d402f4567924a257a289c67f0acd045e289811686eb0dd475044f585120d2a204c5ad08110ae627a82b88d4f071c28b814885470354151424d8c260932346c6150c61181663b8c7b0882320a13dc27b06d50bde33b82f68beb0fec33b860488f717bc2fa847a8ce732b451e46719ada1076028841c858f1a64163454b8a96151a2f4c34b0572119201ac035002d0b1e16385e88cdf14f451e46638cfe0ae42b3465f8512119420380168cab0c34344823d1bad159e18785b9016212ca22fc69907521a242b3845f1a821af2329c3ad03b109f634c827c8ca30c040e0464f917e241213ec6610c0107060e0827c81172d4459f808b17f1119611e82310762119425983368c6719241ae46318b521702086c10d0f622c142268b0e8c5f15e427f44179e36105a310c3ff13fd18460f88e028c0f0ecc02d46039c9e33f2204c4091eb117fe08a81468bfb1a741b782550a7117062068f58848309041198032822f045c608440b8036104c305840b0d0a00dc2ea867b0cea17022fdc44b088e2a0a2fcc46506a117de67781148beb13142f7422d845a18e22f7c4f30aca17b616781130ac10d5e1ab836a8bd3065434045e7809a07622f0c68709e61a022efc3c701b50d5e185835702ce044419b45b9828616e21d3cbe102ea2bda171c3130b2e0b8c1d345c184ce146a29dc53b1aa116e609d80328b4f07c41b745a38cc2197c06d458b827200ca1f0c69d07820f84123457782220daa150c2a11419157e27485091aa10e462b6803a85b30b64706430986120a141c8455b916e0dba0c1c3c10306210c22f45599e3a00522a7c18709da153a1c8c45d09da061c1c885568aa71e442ab454f8f2a3a7229dc1870f1114e679886bc8a6b19041ae43e187c23152290c6570a4114c609180b10065149629585250f2d14ae0fd8d5d0795149635d8f3101aa3b1217ec2fd05fe036a290c219086e22d228fc1eb02d5122606380d7041112162c380da82a312c431e40638d1e0dd40314105820a05440bc851f091212142418b64891331cc2448b6882a305444348483091229aa28fcb6b18fe121c63a44ff8afe068a0f4c1e903ad13de2c481a289e305041a844d78282293a047c9f1011e13562a189e689a73d6c08042f78cf619fc17b43e78716235200ac01507cd0b5600a82d487cb00541f24267802a099a1a5c01506950b7e00a82de84b7005412d40d1802a0342163c015058d134600a8d34800f005400344cd802a2192263c0151c75130e00a888a897b00544da44bb802a287a259c015132110fe00a84d687f300544c142fb802a0bea1f4c0151cdd0e3e00a8e1c86ff005471b40db802a036a019c0150065065600a8ca4811f023c4ef4183861a1a441e08e50811f023c4f3414f861a0ea454f408f832a27c4047894f029e25fc098854113c2242c76e83791145053e4a789e90d221a0c1d4890b040204ac1c78cad0a8219044f089ef029e167c3c087850f5a1bf41bf89a506ee060a1c7c90b129e27a44ec838f0a8227821c7c201043608dc4b9438b826204ac4784195832a279a1a3c5b71cd1065604783ad13e21a0c2b788c30a8227a40ca841503160e2c4bf8347071e12ca1a3c6830ade06541a389d887171a0c2b781950a8227841d688c3061a1d64485838b0c960e3c4d2816b0f190e2e341856f032a0e2c4ec438f87823194313879687173c5c1a3c9ef145615e44f242e383e20da201dc64900750b6e2588d2c832b087c0ca802285b3335430442a586ae))) (q (ReplayFast.packedGroup 6 0xa411f85790a8a159401285851e420ef2045ca3d0af2005601486750d120054106808b06161a7412a80ab041208fc7748e5f0e62136c1358539011e151428c825306b21662104c015147902ae33a808b0616095434e8237002a08340148689047e1cc4130825f1dd2153c0be835f0a71022e00a854501163c1400a820d0cea050c11f8e5f09b6023c28c815b19921662045c0150a8a19d411b8015041a00a43448549047e3ba43488e5f02be192c04784db05e2056c055823104c209dc0a88f1d05d61454266832b0d69005601486750d1208fc0458ee9002a0c2c0b4c2610e61005604586910cea08fc0478015082a00a472f86890b22163c0b483530086076e13183dd00c905a604586750b22163c0af82f1047e023c00a84151cbe3ba411b804b04c209dc0a8408b847e08dc10d8015846e00a411f85430d12192c00a8335085d00562b5823f0052022c185869d046208f4468801481170c24014c029065e022c057808b0a8a00a40d08675046e022c188830b02d20c3c33c81dd047e012c05e8ee91cbe09dc20a808f0b22163c0a8408b80520cbc045415b81863792045c6750116150c106802906163ba4188816904ee05660be892882a305f4000833f11a5022e0148311061605a4187867d046e08fc025808f02b61d5a014c08b005202be2bc8544811700a4045813b02860e94348862a811708fc014802509e61bf411e8418805319d40458029047e02bc34e81511dd215142bf846304c20daa0a8c237043502be04580290dca08fc20e801d0cea049418f8f0503b63ba43488e5f0a8a023c2c881dd047a09dc0a381090b1e098c14b8065067e10b40ef81590e8e0dea042c0af12cd00a604586750d1204ec0a1823f083e1a7412a866b042600a404280bf0192088c104846311a23ba4135808f05d605442a18599885a24a220fc08b028604ec344841f0d2214442a18681096203243068ec4883f022c180c12503b5022e33a82370d1208fc11e804b05e2022c10d8ee91cbe182c13882770dbe023c2a2830107c725744ab895113fa259a180c0010b32098c057818b07b62ba43798c6a815f27445098a311d3624b2045c08b0cea0cdc359823f015e3ba41308213004e3c7438040af811619d411b8231047e08f419b86b1147a1a7446886890ab21b32045c675015e3ba451e8675046e02bc77480bd066e1ac4025823f0462107c17881dd16ea11d405f80c9019600dc306882110c60c04104808b07c502be33a8237009608f411f86890c1609dc0578e5f0dbe15140478b7505e21644000817d11ae237447089fd11b102be33a826104ee08fc057820d147a1a440af82f102fa11d430687e70fbe2cd43f44475866e1ac411e8231046e1a241a581230d99107e20f84748e3b1c7411a8cdf033a16b627d85ac8ceb0e0c33a8a3c8d6f057c09146758af619d21a7cef7188109662c881d283bb09640ee834e8ab315ac2ac421b927225ac100821a8ceb0ccc33a4309948a280c4e08a2712ea25ac51a830913a919d63a9823f070602e41c1893904ea09cc1be8b750b2205d223ac56b0cee19d435b851b0c76106423a8d3a883f15ac33b86750d6e146c78e8dc70976107a3aec57f07951d2e3a587428eb715e406047579406290c0c08a2712ea25ac046842716711d561e585388ea70e0c51e4469853a339c23440a99b7e02a23a8c56f1479076e4b589d503b624e205ec3cd01791cb6313872c8e9f3c9c48686bc83b727040ed8a348d6f007c33a86b68e9b05bc54947338d36151a35bc6b71dca18d2398c69d042633bc15040b5896202d40194717828604ec33542558d3a0f1c12a83668d9b12c40198b670c6a18ec32e829c8b773cd428d83ef0b7500561a580151e6a33bc38b4187830e3052335c69d09621a04335825303290e963fa83a48c231a744d58c8107820d1c30843e187523934185868907c1003e00784a08c5715e451e46098c56146436642ed8d32195c2d88e6b01fa15ec2bf8609079633541768eb081fb195c07e472d9e4e1af2393c5810a911c961d487238e4228f2001c6410d32195c0018cd50519169634c85a48e431904656471f84ea097415945e19e562a12060cc2f0e3a03021d2c4b10bc107ce1d281f3018101966588a75089e019238ec0d5053e07ca2d2c5b11cda169430041f3873e07cc1d245dd9606322c2278c90817b27544b589c11272286c05e8a348303060449c417582ea177454241e9876202a402681e88e3715c46d047199c7a1c0238bc6890999078e28c81e28dbf375c36f84148e2b150c0f147039d7a3bfc49847018696146a37fcc3118ce0f6463746fb9cf62f2452046df883619d405a42239bf6088c6d7460388a2114c64445f58b32180a054c31103d208b407a80a90186068a2dcc4f917a50fee33f83fa8b67068c6dd44718b6e02d605a8470896716cc2fa433f84c60cfc21a441f8dbe18d20e0c3950a16245a0c0c9c102aa289a0bcc0d50b72186c0e041778c96338a03bc07702f206040bb8a9082f32f1c0bc8ab6845b0c3425980b50df5036621c8df1083e036411646fd805e159423b82ce8b730354061830082b710f40ad85b88a9f24dc473891d1246241c497890f0a9e23b210dc975043624e237dc67d08e212ca37cca1b127225ac51a8d0313a9086e5018a1b12d628fc10d8a2688e311c46f64405880a) (q (ReplayFast.packedGroup 6 0xc7c0b2834b04e2098413b849b1cfa0ff434083670212058c2cd8a37041a05cc09a81798bee24a20b9c5c30f421d9c0b984cf0da611520b9c3db07be27ca09acc17183e2acc5ce8c231af205fc01c86ef0269034600a80af0706000418582550a861d142bf843f0ada08fc0478ee91cbe08dc3208231047a09c413b82ef012e12ac1318bd507b2019204bc9f90dea0aa2000c237002a1a2400080738e421c6c2a24001802a11c40578383047e023c72f86910c821a24000867f0cfa0cb41a48087098a11cc3a78663045a068473685450cba1aec2c8815f0afe163c06d809700e605f40608b4511c903061e883d713e5000635980af002a190411f8001003238f42e585430835000635980af0d22005434480010a8a030409d81430a22176c34040c1815e0e0c2a2815f0d223ba400a8475046209c417880c119ce12d2060ce5f041a02ac36986fe80030cd40578691002a15e417883830b22150c0af823f011e3ba472f8231047a09dc24d82ef08d205f4091867b1cda197406083cb0186029400088e48183163c0328263079e1762059c43f199d02be05983a9015e0df411b830d1c9a1a24060861108c9030605980af075208f41be8237061a1a741e08c8107c204641b440af846e08fc05780b3075200543448723061a0ea4344857b0462160438e40af802a1a2405780f3016602bc11f80c1004628fa057c0b3015e1a241d480d1002902be2a38a3d018202cc18683a904621d6c11f80c10166186c05c808f07520c3466f8e63002a0ae421d80ae81831a2400a872501670cec0598546816f18bc12c40b3802a02cc2ba83b10d120504144823f0572198c24d80b71b4216b205bc015016613c411f828902820ae42f4861b011e02dc21d80c082c705842158e02816b08c42dd40b3802a1a2405983af01a1004635986b107ca00cc05a8b5f07de0042059c33b016505660b183e4816718ac11f80b306161a7434482f1011e02e430d80bb02b105962b88d0d0d621c620acc96b13aa28d41b18186819b25ac49c82010df102ce19d8a3d016615e41188015047e033430d816502e60c040ac417798f631dc17c860482b30d2c331815882e702fc0658d490ca105960618d4902f1056615c816b033e14c2068c6490ce5033619d8275047e0df4730808f017203065218a27079a02bc21382a5191d02ce2bc80bc815f06045218a27084e2fca00bc5b70469005605780150cea005c5278137024a08fc18682371c9a119426b83b10d121d643088165016615041a3823481671a442a287a50c9616dc34084e5082a023c774860b0182062c2e3879d0f421e1c3c185070382281405989ac818326ec4968a250c420ddc0aa8500816728543458526815f005433a8017061a08dc72684650d1202bc1a38844815f005400b867509ae151a00bc237002d0186130852f06d5005e030823f002a0ec434480170c961ad430f86751dd21e9426d808f015e09dc05981c71ab214b42cc40b3847e00541d88689002e192c35a861f1de222a43d28675066e0c4427b80b310fe1192059ce6107f502be11f801507621a2400b864b0d6a15cc3d2854480c328f4344801507621e9400b8035847e192a00bc237002e018400a8689006a0c2c1a38231115a17e201ac675002a08fc059808f015e10540308ee909b600d409b813d002e1a246ac8231065e098413b834708ca3b4c05f80c9067e098c10880cd0fcd00d633a8015047e005c34d806107621a2472d83370cfe19f41878311047a160401a86af069207743a786370cba02cc1078587010e11e469d83f104ee136c0478263086a367435d83e7052e176406e81e705ba34243768173125102ce0308a3c815f018400b80150cea05042b9853f0e4e00d2030c57b002f018400b854481531aac1308a0c80c300542b783b10d12005c33a85790f4a190c01a813700c20c2c10982611dd2151a030c0150cea15bc2bc868907621e943218035026e04f431f80171e0a19d400a868907621e942b78415011e151c7748e5f0c16098413b84ff0b2207542fa842d0112098c032833f11d223fc1ec88fd0b3a02ca01ac3b1066e08f40544017802a0ec433a8eed0282005c144823f0ae608dc19b8d231e3a07a41818579030a1524774860b146e00d43ce874900c102ae4e683b9137101864e68a77137100560308581002a02bc030401580c219d400a823d047e08c411b8a4f0182160405540c1875205640bb40ab8a9215e4030c675002a08c47268a4f047a02ac068830d046e0ea406081f30d120d1c56d84d10c5215ec03040ab802a19d45278231047a0c3411b83a9018202ac0ac81f30d12151434885ff0c5233c20acc30d1c9a1a2409d819509621a4434040ab8a8e1a2400a830d0cea08f47268231032a08dc52783a9018204ec25884d103e61524304842e808717b45af8680802b08dc33a8015041202ac51e8ee90b0e05643728439024a182c33a8015047e105404780ab09b61a6c34481db008617fc2cd8a37031616fc3d087830a1628420edc20d03b5056600a8581015619d451e8ee904ee005405582090cea08fc51e82f11dd2182c1068415011e012c10d853302b1086e00083e2841302ac6d18014815715ec00a408b880a280a014c52b0f2d009631d86350cba39f200ac01500521a24012808b0d2215e42a2847b0bde0cbc5b34025802a) (ReplayFast.packedGroup 6 0x18546b840b7833e28f201bc257006e10a435684c9016d067e1cd814d146d06562e48092831f265c1bc892c83171a5c29f813702a209147798c1a830f15d40e841838976129a0c0c657051905fe09c81d882e701bc137416d927604a44764169862e381a0b2c6f70dd9058e2308cef02cd058603782b882b715cc09f84251e6d054634b86830cf619fc150414d82b200040a6854102c21504494414d829a16f40ac83711dd2023c30b800102b605940b4854302a2058a0b4c00102c205320b2c379131505361b881590b7a3ba4047861702ca100c499814d123505960ac89170a8624a20b1c379131105861bc899282b70de44cc41598002053a05bc2570d3a00dc21486570c86335417b80b682a3100c0a6414f8486267a0a6c4270d162d0a09dc69d0275051e18983c11c59003e2b8800f0951050e0f88f068283013c122413d8d3a0f04171413b8782165a09bc02d062a283a09ac0470835028e05183b30aea20e40ea81131821001e6e38f1d000d042632b85a481fb01141da40d98afe0084382857d0bbd00de34e865704ae00da014c4ad005102d62de80b480770c5c01d40d18002063a066c687058d03060008db0817b0e5c25c40b785ea3ac4356872c816b100404740af9eb62d9a055c3ad135502a61d68c64814b0c4c2d383a0812719ec2638f36811304540a64085913220ac1b240778262142477d40738ab63b5a030c5e50be21b8a01dc69d0075017e0ae822680931a7406a83c90a71010e1e485de80770f240b0836e806f16c416c40358c92027424986390043197432d80da803b08ac149400b8ad62f6a000c0010d920cec2a386890002002c726830d003a050c09d82c70a22315a00ec0010d32002c18683a91c9a1a245278231046e1c7c13a825d19be00740c9849b099a37ec5b384b2803b1524344800b00021a641868237149e097413a857d08be040479e400b80021b2451e857b00021b2451e8579006a000400e86a10616002c12b8a0d004e008406640358af215ac00e80010d420c2c005825706ce2dc40fb823f046e1a241508a0d06ae118c33d859b0b6a16c4013801b0d62146c2ac83fd00e21a8412b836716e207dc12a80b30112275451f85c50f461cbc5228a0112e90076005801d006a197c2a340358a8e00742bc82f116ea234418080010d120ae41a5866318ae14c200ec237003900a632b8f471cd60a443ae401d80021a241768579003a0ec401a87a4803b000417683088017002c51e40178d96092a005c00b002e151c1d886890f4a050402f849f0b22015200bca3d046e00041be800b07621a243d282ed0069002e194800b1479005607e82b2801715e41be8001046e002c49c82f1017a0df4199825d04ea09cc000823d0d322dd415c85911a0205d401b82d480170bb42bc830880031a2400a80af070600042a0800b076215d45b18465003a0c342dc8237002d0076057838300020074185869500c23ba200ec0af0706002c00a8575000215041d88b6308ca007c0178695047e1a24774808f0b023c546d085891cc21d540628211198633242d9849f002309c4014400b815e002c0c1800b015e000434a83830022150411f808f0caa08344dc89290bee1b5c1bb8c28802302bc29f8000801702bc0008695070608fc774853f0016004411b830b047a0cd4130827b028d00460578383000214fc00586e5003a08fc0f18ee9011e1a542a080150d12356411b823d066a09c413b83531b42190406c8641041a00443cb8ce70c72123c014c09700ca0f641314011841a1aec05580771251002e05783830002150411f80150d1208dc005830b1a1a1ac4359858105e208c411e85cb02b20042005c0af070608dc0008541041a3ba4305853f047e023c34a823d04c209dc00585810b1214bc73082f10eaa05f40628cc3014a05441fe820d00760212005c23d046202bc1c18237000214fc2a0823f002a1904238858105de0bc4049849b045a13ec35b4001815e002c0c18000801702bc1c18001149e08c418682370752393400a8689042e360c7748691029e397c13b8ddd0052337c29c8e290226126c2668b670016094435d820d125226e43698a3b0bee05b4615400b887e15e400584a2805300041d480150d1201ca000c0af07060004014830b0d2e0d4409b80a8805300540008575076202bc1c1823f0d22397c04784071e2a00a409e813702be15142c8858f0c5e1ebc67681d508ca332424f8031085a077419f8900805302bc3448015000215d41d88da1047e0e0c203808f1cbe36fc19b84650cfe0c4405b852508de0fec70d83fd030a28dc37d879d0f421d243c18029103a288a014c9ad05a62722000c0af070608fc01486970d560c2c000868902d100a60148545015e00040148691047e005434485790b1e010c38a83530dca012435f4043800202bc2bc83830b1e057c11f801507221644014808f1dd2182c72f826104ee05f4496803b07fa100c19f88fa80771c0c3ce874901821ba4480864f11d500a60578691000208fc00a86890ae2150c01d80e5016a04ec0a181e30a2208c4197826700862d9c014815b014a07fc25140b5802a15c411f8663069602d2000c0d10a8a0344057838300020c2c00a86410d1215c42e58717015e000400a864101a215c42e583830a0608fc0478ee90c16397c1858255046e11c434b861d0d12)))) (q (q (ReplayFast.packedGroup 6 0x318462f815d15c5066e1c08543000d05be01e81750336114c223816f14fd038e12b81f11e9102965b780a481131a14044401d803a038a0a2c01d1db104c63548262825704ac51689b3124200044c785410a86287467d8a0a825704ac1cd8a30825700044c7813113ca04ac5058325124104c605b8373136504ae2a18a2c81e30eb4461407f81e20ccc6e0407d8d3e3b8a03dc07b0666013c2d48149028a1a1c34c811480f70ccc6cb81490a7a09d42b5803504e6018c2c7810c80f31ac424f8cfd03b2044c0e3401d80f2007441340799156201c03f807b00f201f40c681291b3d01fe000807b119e150414b8543105d01ee150881e803b0a84095881b0256007444f812b119e04c429f807b00fe01e444984ed0aa608043fe4131825600044c9812b003a04c45088b13113d04c609582a1103504ae4678543119e01ec03f812b0e161c2439c8cff0e9204c4711855709da15044424131919e000400e82a1102e20dc44386c1026221ac3fd83ab10a60e04123412b80020074150807b00f204ac40b88371c6a221a095c001054201ec03c81b3036204ac10087f283670004405881305221f7200ec01d000215e44c9401d803a0a4c03d807903fe1cf438682a9036507fe15487fa803b08a44678683054215e434889cd10ae0eac6408c6507820c4c0a381990aba0904147801d0b0207fc2f9853885270a841494229854208a4149c579103508a603d80010af2264c1548293045202dc42b42a98af200044c981290ff90a8646782a111550a960978a10852b391414a831b07460f1401042a18002150c15083ad05520a9441742a99082201c0c6812f1c7e0a4c2bc886a854b01ec03e87f310ce0de443a42a18916230a14bc12b0e161ce43bf82970262141c33684e7064606343fc429791f23acc41a412b80f601e471a81b3025623e2149ce470d810a460978e3e851b0064172418d86ee0de405b818c834f0b041d1403d869e00f200ec1a700390a260198e1f028909ee29f866e84df1604524416d82da25b2135c2930595099e0628d5681d323bc0748947025e24f212fc49909b505ce0b9843684b71ac47a18d92812b0ba404a4259869e114c226874d14f9095602980c084a700041c242458702000429f8006846f15bc30341e58b56170209bc137046d0016002852083830fb40e040058cb200120abc68f02ad06ae09884e90a75038e2cf8307050a353443a89d70e761cd401f872b0f5a1d241578c0b0c4618946e780e30356121c17084b703ca1b62120c6f11ea908fe5c58eaf071908f65de844f176d08de61e8c39088a2afa010c02105b5079e348873281d7079c075842711e508c655d816f82de2a52039c31300e508b62608354831b00044bc40938b8210340c680928457113453e40e9825604a44bb405983aa03a407c8058837306e40ac41d183a22402113c4d9180d088e018801f048908861258bff117d016624e80591c9d086e2a6847e842f0ecc45040df81be1b720aecf4b1ac20572109c0010289044608881c68237046c41542118a9a34ea107c6911bc61af2104c68304a107fe34e835a83ef394c7518d4c83e7102412041e98d261a7c2a341e7871624244a6812912f9078e3f7899e83b7174420a41d186e623e20e3c51918210706287841a8337066c0e0844b088e2af20e0cc3b08a62aea0dcc3711dd1018e4f880630371023e4598dd30499018e26a89df011e2694485812f13ce15044f084e700c5023e1cd808e837300044bf41a787821af20d0c57d0afe0cf406d419b85a22afa0c7c1d903aa044c788418b84b63cda09bc1370886114455d40139c8a19f400940a199aa2d5405084a082e3134c21b4161818a030c1e5415d895e120c3e3415182ba08820a6c5dd0c062c042268afa82872ae42298c36826f30d42258ab8820f3b446b1401b803618f2058cb6708f102b67688d90812b0b9c3cb403d97522af40b88bcc807722440c78449012900d60b9843a800f001c0778a3c800f068400380350a921a7409b80b71cbe3ba40818277011e098c26d814d028100d634e804f0381001e2a48ee904ee06842a481510a8a001c79b8573006a0f1c1e48ee91cbe023c09d803b1e3a059c0568a49007a06e42c180db0e0e062a01ec0b709b621b426f8573034a0ce40c582711e860af40588a6315ca00f456b40b189b621b44948171068a019a056c5731b320ecc0c5403b8ae605340c540078a923ba413b8006806b1a740424007834204ec10685491cbe054434185450d3a04dc04780b70076146c01a8585015a3c74167819b02ce05f44728007035902b60b080b100660fe40d3814306d500ee2b8851509b6098a01ac5490342054434185450d3a04dc09d851b020e00d46b280ac806b013434e8161093e00cc1ae803b034e0ed415f8034820f15140d0854902a2146c09d82f1041a397c04780b7035a041c26d8f1d13e6084c2b38961060616740e38d5502f9071e46e82d711b5041e09d869d02a21a0c09b816101620fe401982550076069c3208535076a041c15a82ff05fa00842628638838301bc0a283f90aed06862a482611dd1041e1df84a7020e06820d3c31719ed02de00080b68343131406d41878d0a061a0c7c1a7180a069c5a58b9682d31a8c0b4414d8d0603ca05bc14d0af602da0a6c14d0736151c05b8543029d05360a6818e833f) (q (ReplayFast.packedGroup 6 0x2dc0e840f78012082202cc6af00b103c634c818080bf1034322806304ea08ec02f40c592720634031840d081e01ec0bb40bd8d5230aa058c13700c502be0008a45147e20a4437809b108d029600082d30835027e3488001015e32d204dcd4d0e761cd43d68749060e08fa04bc307060a268a04ac1291271005e3478016812325646d68948810b192416e4077947a15e409584e90002267c0a781e312d6157c03b89d507822702011c02319ca28fa039c3c10e0a15fc2bc83130d3a3b5c1578073194e0b5c29c4071998a073a02fc58f00bd01b6279812a80cb062c154403f8afa0cf42bf85790ade06841bf843f007d017e25586c704c50176313870480a30ffc031404d84a61a7418983c10af6029201fc09b012207fa01dc64b05c500c62c0812a8023097c150400980c6163c2c8803b012e01440328051012e00ec2c8857d0afe163c03185410a8600442bc80011cc23d046e88dd90bae00c4015802f07ea2a040268ee9021e03bc02e85bd0562175425286b104ba1aec2d18661029a0b3406e829f033a069402f8009007e01b4228844d15de0f4c55e406d835205743df8c1d056e2b42004c06d035230e40048c4e80db050c0f082030e221e6c307405f82ea00f412c8453089a2ae202ec0110a823744000822280a3014404b803b0b1e018c2a08001016e06e40c1822a80a301441368ee880a3150401d80970b1e018c0c18130809b15040c1403b8076150c20a805100ba1a44026839b0452174c078405d80a200ec000814b0a8633842c8810d039d01462a1803b1ba6163c20a80510c3209cc774405180c6186411e403b8b1e0044348803b018a014402e80f700be333c32280c080bf0174028803b002215e4348800100e20ad423683b480bb014401d85430b1e15f42a080110af21a4400081c100ba01b4663405d818a018c34886b10c820a8c02e8cd508fe07c400f80b7199204c202ec0010d220212028c5430b1e16342c88541002215e4348800100a20174322805f010b128c036c1510dcd017e00086b1092a30ca02ec051007602542c8858f00c615043708cc719aa010403240518d22150401d80c50a86163c3d7858d0b2215f4000807905ba03c4028804d039a017420d82d30086087417983810109017601d80c50a86163c2c880cf1ba60ff40318579073604ac000815f0c3206e40b788f9120a353439e87830576245a028c5910002163403c80f1007603142a1858f0f5e15e43488ea508d60fac32e80d900a202c402e403b8a86163c3d7858d0b2215f42bf85790d22000406d803b0136017c03c80f11d4a11ac1f58051039e017454e83430b560aa2028c051038e16ac08a405f8136128c1fb822715021904669403b8a86163c2bf85910a8200442bc827d013e182c35481830c2e09dc000814900c604ac02f83fd003620ac0ce817d11f201b443680b7017a00ec074c04d0446106a02fc00102921a440988165016e057c074805f067d027e77480010a86163c139814900c6027c036810e813f05246e9809e84fb163c03185430382374c30c8ee904e608f60008149013f01b404f41c18c8a16342c780630022119c45986c70c321b42060c05303820302115c13103a306340e84171899605c20c1c6171cbd04362bc81f517fa18bc329819c8023004404bc27304ee3ba2008c58f0a82004472f857d012e1a44080867d0a86000421b8a810056386403186171dd2043c12e826d04fa0434164857f117a036a086c5430002230c0364097875603ba008c5910a86018c00882b3058615b411d841500cb04c403283d9012d00462bc85410d22150c0a880630476060c08686a90021060e20a8053003615b43248182821f08f4087822b150508f611e8a8481df1a440008e5f01de05c2157c3ab054502f646d84ed017901760e7805d0a86006a0b0c2af184902f646988db11c2238c182868f1e9d02c62be879703f615e4348863f0e263b241f48161072602f452580b085df15e409541b3836612120f8c1b303e1017e0d9805e845306cc11442ed83662182057c1b3015d09560d98254816306cc05842178366085a0a8c1b302a105c60d9817082c706cc0b1406183660182174c1b30e410b9e0d98670817706cc05d42e583663682171c1b30f4903060d980c085c306cc23042dd836632b216dc1b30739087e0d9821e849f06cc127410183660402068c1b301a10b660d984cc85af06cc53842d58366130a169c1b31e3507260d981c885a306cc6eb42cf83662faa165c1b31bed04560d98114858f06cc74842bf83662b6a15cc1b305f50ad60d98490856706cc6b242af836635b2154c1b30d010a860d986b484a306cc128429b836638e214bc1b31c7208d214ac1b318420302079c1b301e5072e36d81ca825704ac51a429385da15ec01b429194221fac4c9428f8892018a126c44b00c5091e228806284731114031420b8806018a0d9c1b31ea5072e240870e836715ec105409f8bc217ec0d9402186320a6a009c3ad013e072c17f82390042004c04382948043027c11c81cb05fe020c010409f875a020404c809f052a00860c98191004109062b7853683bb0e4c19840b38afa0cf4324857f0af2068421f809d1c2a02ca02fc05f03b904c6098810c8453000420b41ff83aa3b040ec41f1800202bc23f41b3977229fc2298bba83630934687415d98b6) (ReplayFast.packedGroup 6 0x1a642a5827b04a60c4c12b83c11e92038c0fc870509de0b8201dc54b04f6024c0628548803b002c15082e50c8a0072011c02301c1009619d8a26803b036c51f400b80760004501899f147a0bbc005827b1436053c04c80508017015c513804b12ea28f41778001133e280c01d8025024a053c49c8127025a002c522801d009a2704034c24b0e861cdc5b6404d8076012c4ba8283050228f417784ed140600044cf88cb11a2036406e804d0e6a33fc3a480691a9e062422d855080d30eec1c4817e803b012c4ba8a3d0002267c01d88d1003a270406c8207009a1cec39a872b0e9238ac6e7818507aa01c2026c001029e267c6a6803a803b1d2c125400b825e286c0928a2709da0c1c465845d050a00741108089147e2704521800b033d00965138a3d05de00ec000899f1406053c6a8873519fe00944188a44804b0134513804b147a00ec1c3802500d2290c000899f0076053c6a88735147a0bbc276868b1c5e060403b405180a2157a03bc03b0002267c0a78d510e6a1e1c33240698c7e17ac078404d944e012c4ba8a3d05de13b401d8001133e0c1c5018a3f04860c9c39d873f0f5a054c03b8a42809728f4177803b0002267c501814f00ae0bb4522804b1aa21cd467f8830809728f402b82ed148a08dc51f859f0ea20bbc276803b0002267c1838a0311a204940268939002e27040d08a4301721a2c02540578002053c51e82ef0076267c4b58069035d01361038706809702d468c40258c7e16ac17782b1004a15f4108403b8286012c4ea808d012a25ac01d83ad009a2754046896b0076012c05589c1012a280c522845d01c2015c19d8a270002053c49c816b02aa05f45ef409582c22592046c16f016e0254025897514060234000899f07be04640da888f0e15046600081a500d102564ea816f078228f42bf83130d3a069404a8c131e520464701409582de012c000899f140625d405b827f011a0ab43948739012a0c9a0b7c001133e05bc4e0417f88b6155a0b7c33b127201ce1ba8735144e1e1c2768ce88097012c03989d4813304bc49c4073813229140b7817f00e609ec000899f075628f451382ef086213b43238a3f0b3e063e4e0868f178905fe000809900d101ce0398a3c82df050c51e8099148a280c22e8a1b02fe05bc3c9877f041105fe00081e282df15ec655855080970a9c000864313aa267c1d5816f00960a820b7c643075610c451e41618076026411a415b9ae609e20a3c1470115055e0ab824d033a2bda0abc1c115f1051e0a38af3051e31c20a3c06303322bd20a2c1f1175904c633e86790c02132c2754105996a04aa06dc09b148902a65418bbd049a2ee2027c04f0425022e63a8af7047231e2044c68b107d01de1c382ef05263a74522403b807618fc070404b8002012c51f875112d6286c51e814f12ea022c09881ab13aa01dc124404b947a08ec04380010b561d442b581e70112012c501896b0fde0fcc4ba40878002267a01dc03b14790176043812a80af030c10281911d7500ee00082cf0046041451f8099075a0bbc01d805d1382280c4cf814f11a22dec182873b0e6a1cfc19d872b19fe1d04513815709da1a3c3c581530b42290c34c83310afa07ec23683b701b615441a680dd08b2051402b82aa80bb02a41e0805c804702643208022820b02644ba4021875a0534036815b0ae60eb40a681050042162c07a4133875a0a641124105828e05bc09540e1875a06ca066c3ad058a15cc0a6806d025600840ad816f097902660668099075a32040a681850d3a0f0410e8a3f044e167c11840cd875a089c30e86490aea021414b409981e6026451e4081810213d204cc1330d720f141e1821d044e187400083ad0ade0bbc2bd857d02fa0384066824101b6026438381d51bba0e64173858f1272094c0c78105140503862be88d106fd0336099821d07860f14129857b16ea24e4000899f048615f42b786b9075a038406d80990e0e05fc0ea813f073205840df822f019906fe51f80b90c362f8c63b80b5135205544fb4133849e08ac000899f043a04cc19d8e6b0486290c65086bd1982397c129822c82870bbc51e4133845609fc10e8a3f044e167c000899f0c9a188c3d58133030a053419d8143037e13b4513414393523a644fb4133843a28fc113859f045609fc32686230f561ce4000899f075a0e84181813302860a8416081d702b2294a099c59f0676280c0998a268457087451f82270b3e0eb41d1839f030a053433c822b1d7208c635e864d0aaa280a115c3ad073e19e41d18191109235cc17e42278026291210ec3ad0c8e06ca0f4c2ef09da0c1474f868f0e6a1d047a686c31a0a290c2cf81e88413014428541ff8b5218542ea41ad92720634041808110420a340d641f194f208e45d741e9850e29120bec4c502f907860f08c3b187e093455e41e183c20a3c0ce8abe83c32aec0cb8c3c83a3065c0ce823081ab3a3429c80d504f107061478c828373151c0f486aa835307bc13c41a3897e09e2031c44100c5067622380628333113c031419788a6018a0c5c44d00c5060e22180628303109c031417d8a9a11f20bbc54d034504ae2b0812a82df11dc09541658b0a04aa0aec583025505460cc812a829b065c095414789fa04aa0a1c569025504de2b2812a8263158c0954073828e01ca02cc6b100b1043e004884c821b))) (q (q (ReplayFast.packedGroup 6 0x1c01c80230051001e01d80510032001c015801b1aa9006603d8007007e018c04286bb00ba006402183c100560a2c20a803b00023bcc1388bef008a192404e821904d5021601580090a8901ee01f803b04c20d9202ec02b0012161c2a2405783ea05dc0468f288057006401f800104f6024a00cc007003200ac02e80830835001e02b827b000e020c02b4007801200fc0008087000d015e02b82610075015e0048545007e05a402b8d5506c9015e0048545007e05a409d8085014201ec25f84e101f202dc02b81fd013e0494000826f039e0a42050c0090a5a151204fc0850012151401f80b7013e14b40a2409f8012151401d852d00a2000474481490012027c0798140813f105426d807b800204340a3403f82be00fa02bc147015a01ea01fc05d001200fc02b827b1445015e00480270002264c4dc8a37060a015c494403f801224a401f851d1cbe027c0c08009031a2f740aa89b8813f00fc0048a388083048408f82a8806b012c0208ee28053027c01a8028813f2c2464c824d1925026e264867f0a52040204cc415011a0292001c09f0005025e06a8002812b03bc00140938336000a048c1b10005023e2118002811b03dc001408b811e000a044c20f0005021e1cd800281070394001406b894a000a033c3810005018e34b800280971a4c00140498d22000a020c613000500e63548002802f000c00b80390d522ef201cc041009200e45dc40498c161084054804184e6005a004c009000500e654182471ba62ed200bc017004f000408640178006005c0008027176201240208039041a12242a0804b087a03ac63c4039800600e403186171cc2051c001810f0081018e63a80411906091c03a8af68073010402480271762332c57b80390006332c57b81a5002e00ec30c84150902018c06f8b6a80c7127c0e4404180060024020404b8006150403140418082009c5d8800100920a42020c0030092020c0018041185a01240138bb1002e2bdc0258b6b1c4e000c07380390c3201ac20a81cb0d9d012e00180410092389c02480270002076c2e8883901d101060d280490a8a147461680271762005c63a804115ee022c073853317c2077c0858d330e22080a020c003002e01041fb8e270c320e52024c003007e012c63c8543002e01240c08926809309ec00b8918804f000c013804900ce3ab40254067800601240008a811d5a000c02480270dd610ea025c27b1cbd012600180270c2e3982013c0010076009c13b8146804f071c0438102802f00040c6808515ee009c03380490096335404581c70206005c043c0030d4a172408a404b831a02246168591009200040c68089185a009c04280670d4e15141068ed10a2206dc0d4812a8093000c2a0827b1c4e000c000818d011230b4042802700ce150413d8087038a3b4454086a70542012468785cf00950126001827b0a8200040c68089185a3b44042802700ce2a040818667028d009e0018001031a009c2a0827b010a14cc045811100922ec2013c003031a022461681eb010a2bdc0b3851f004e00bc08e83170d2e0aa40468543041a3b4421b8017032a0912046c18d011230b42c88544811306340428af702f60e9c6ac8bb0810f00040c6808515ee08340a48c2d02f62ec2042c2770075020e13b8e2680f7000c058860b0d5202f43628239185101de066823480af28441058a1100ae264a039c0030012264a038c5430005018e30b81b880bf000c0048a1080bb318c001405780922d82028c619000501362648278809710e40a34049854a264a01fc595000500ee7748002806f33ac26d4035848e060c58740238046065c0c5819d1609008e0118b0b00c62c42014cc9d04722c5a012c25109b5008e0cc828f192900760a6812a802f055c63d819718f1003e0ad8da904f1001630b8003800608ec002400b81060172002ca3d05de002c00280230006152c20686450ae209ec0ac8a2712d6007452180a1002e0604305840b03ca102420789390a92003c10d807b04021224615401d8a961a340014017800a152c13d802302b2000c3228571014200ec02f8a3c800b000c2a5800b000a115c271858f147900162a5808713aa09ec0ac8a271a9a1cd467f8c9e800700d44ea8087000602e45218001147e053c0fb4003804a001400180f30015000e51e8a3f006a152c13d800b000629142cf8087000a1a64177824309da24e4057803f012e005c04d89d4802f25c400b896e800b1a6400080350a96002c51f827b127205640148005003a267c51e800b05de02141a08129035e07a443780b31345007651e808700020ed40ac82ef006e152c0058571003a275201bc15912da25c449d816d035d00a60008035147e00a401b8a4502b21a644ea899f013625d201bc001133e09d40148159127200042a5800b04f628f417780850682096c0948073035a02cc0d789a28053152c005827b006e000c0148a3c806b002c0248641006a3d1451e81dd05d100d6000800b0046152c2b88a3f04f6290c30d80b9006a167451381590a9609ec0c0868b18f6152412982ef07821c14276864d0bc61414291404982b2002c011854b0ae2000413d804b1486186c05c8035004a060463d82530d3a012418983c102c617f2025c54b04f6289c2a5827b009604f451f8a450b3e24e4000800b004628f417784ed133e0244094818e8097) (ReplayFast.packedGroup 6 0x1e40c38eab081200e400f81f3057e048c2d581cd0eaa086c1338ea4803f001400380090a8a00c41fe83030016284200dc0050046012404c86070002052c11483ad01e9003e00280090a8a14bc2968049000e000c01880131cf20ff4000857506c2052c16583030056003c00589168033002400084f909f6045c6e180328027001400481ef10f63b441c780ad000e0ff401180010092004c1698bef1bb6174c2ba84a708ae08545084013800a37f405f800707fa01240468ce10cd20b64181801900170aec3c2873f000200840394003800a001c00485450062002c001887b037606f41508013011a105431f8024802707d4011804902ee3c7c3aa400b800a07d400380090a8a012400585870036015c0bb8415042211b4009863f16b216ac72482da80370014024801b0b560102005c00500121514003800b00460004024802504a2007c1698264804b00140fa8007001210546708177047608d200fc57500f2129c0e182a0801700140fa80230012000402484db04ce1234051803104a2015c016801b00820a742d48b590ea9001e00280090a8a008c024800b0b26136c13384bf09c203e4018801f0aea0944044800700ae00bc089804100aa1ac401b862d04c9001e00280090a8a002c26d801f01e615d401884bf09c203e42c9800100b2073c01b8a8104360ac4003401f800a00242a2800b097e138407f85930a5a018a00ec00514210066002805e8017001400485450056002a006c0050141002e2968018800b09ec00e80050016012c038800d004a00a406180d70056009c70c84370202034c00f811b09ba029c0fa8035007a24a2013c02900e203b401d803f002e002c014804500760db401384ea807f00ac00c8515008a0af414d403b805601c401480ed0032145401f4029803a009401480d30016012c00b8631008a15c410f80c080530074012803b0a3609ec2898028806b0094006801700e20014494896302ea065c4484029803a009401d851b0052003400b8071000a011402383ab00b63c7417580350085011e01d803f803a002c0258091052900d6005804b003a011c01a82b8807700a428a803b007d00d600b800b006a13aa01dc13700e209ec0264029802e0094005804b00e200ec00e804509b615c410f825501a500960068001004a2a3c00e851718410096005804b0a2e146401286b103fe011400e83ab05290096005804b00e200740228029063604542d882c70c66136c02780c70f960092027c045003a002c0258029063604542d882c70c6609ec000800d00de145c082807109b614640b9801900a61f2a014c00d009d009628c84c90031003600280450ae60eb400681d302720092006c00b009601c413d8045001a035c02881930051009600b800b0002011402e800d026200d418c8071004a0eb409f8519051210cc00c400d8016012c0388051008a09ec0068193032200a602e839900510036022807100a209441d6800d0ae6001413d81d504f2030c1e281a71d7501760058001009601141d680711c3e15cc002801d00ca14642f382b8801701c4015800a80a7030c13c400b84f6397c02e8019009209ec005804500a6019c06183c500c2025c12480c080a7005c02e80190a321454024801d008a103c2098bdb0b5e011404184bd00a5019e13d8017000a01740f08019001609e4063817900c3146428a8005008a00341d68d6b03b10176005827b01da068a005c27b026e0074005812b1e1a011402e83ab00a2001400b805300c21034031c1790161018600e8049026e0a52005c04500ba0eac028801d026e002c00b81510092014c0f9829480bb014402e80539cc2001400b805280bb00740248045026e087c36a829480a70d840214051826e001402283ad00ee05340ea813302ca05740404005808a09ec0018051000a15cc1d680711da2009421e80190a32014c0a6888c80a701c4768827b0351014602885730009014607d801d1a86033c28d401d808a09ec33b867f0a1e01c4288850d00a2000c10680bb03da00940c8801c80a3014c015805080a719dc33f827b09920402028c01700e2143c0228019016200940bc4045808a008c004827b125227344dc8069144501160008072808705e40f0403f8056006201dc40f09b5003e01d800f007900ee0f0834f03a205d2003c07f000d00e60458006806b09a4003402b84e6001a013c25d000d00860138320802f00e4003400580e20832001c0050006364a00ac017001f003c0ce819714fd003e542828f1775000e0048007002a09ec00180210036000420a825100ce0a2c18e8ccb00960b440258529001e0aa2010c0150b2607bc296801d9e1e006200ac0030096008408380150a8a15cc76881ef00ea1b8c13c809519aa026c00e4015800e00842a28573002a3b4403380010006012c1758d131e3a143c0f78279025606ec0a682a105a60b7c325402184a23b44001804b0b2601d4079809501821b8a00ac01501e609440844015802a14b445a4015800e3b4403385450ae6085c6fe8015035202fc010400f800e19f433d887b00ce000c2c9808900a60182001c0070476019c2c9800900ea07bc047806b041a08d404586af0c8a000c007827b0a5a14a403e801919c20342007c00700d6002403380010b52012c2a2800f02e201b4095803500820342014c00902b5008e03380068033)) (q (ReplayFast.packedGroup 3 0x15140c2803114f60072000c00500121514296802b002600240038011001e002c000849704be0a6c1114011800a003c5f78006801f001400580090a8a001c02482330822102400784971d56173416a400f801a0024001820d0056010a005c0050012151401880010006052400383fd0046057c07e8011002a003c4df83030016007200ac0050002008c024800705a600242a281350a5a004a008c009092e0042009c0050012000c000814905220052007c0010046012416982330822191401980c901963d5c01c87548007001400380090a8a008c0008049000600c40098e79013208cc00c85870b1214bc007801b04a2) (ReplayFast.packedGroup 0 0xb800300120014000802b09b608340068042800b001400383fd0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24335 : (runProg 6 (evenMask 217) (s24335,get4 s24335 0) p24335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h32 h64 h76 h82 h84 h96 h100 h108 h111 h120 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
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
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24335 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4030 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z770 32),(R Z5748 u60 60),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1724,Z7299,Z1724,Z1724⟩,Z2661⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4508 u60 60) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,Z6742,Z1025,Z1025⟩,⟨Z1924,Z7757,Z1924,Z1924⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6851,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2131,Z3445⟩,⟨⟨Z563,(R Z5366 u48 48),Z563,Z563⟩,⟨(R u84 Z1429 84),Z7047,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u127 (R u111 Z2439 111) 127),Z3712⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4116 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z5798 u48 48),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1765,Z7427,Z1765,Z1765⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z291,(R (R Z4638 u56 56) u120 120),Z291,Z291⟩,⟨Z1073,Z6766,Z1073,Z1073⟩,Z1971,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),Z6889,(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,Z2209,Z3517⟩,⟨⟨Z650,(R Z5424 u48 48),Z650,Z650⟩,⟨(R Z1496 u125 125),Z7073,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u57 Z2516 57),Z3782⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4303 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R Z5863 u56 56) u120 120),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1819,Z7488,Z1819,Z1819⟩,(R u126 Z2806 126)⟩,⟨⟨(R u71 Z319 71),(R Z4704 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,Z6806,Z1112,Z1112⟩,(R u71 Z2013 71),Z3318⟩,⟨⟨Z485,(R Z4945 u48 48),Z485,Z485⟩,⟨Z1352,Z6920,Z1352,Z1352⟩,(R u108 Z2274 108),Z3572⟩,⟨⟨Z684,(R (R (R Z5506 u56 56) u60 60) u120 120),Z684,Z684⟩,⟨(R u127 Z1592 127),Z7181,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R (R Z2582 u18 18) u54 54) u58 58),Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4362 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z6720,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1885,Z7680,Z1885,Z1885⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z336 7),(R Z4745 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z6824,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2081 u100 100) u120 120),Z3378⟩,⟨⟨Z531,(R Z5037 u48 48),Z531,Z531⟩,⟨Z1385,Z6982,Z1385,Z1385⟩,(R Z2346 u125 125),Z3647⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5677 u56 56) u100 100) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z7252,Z1659,Z1659⟩,Z2632,(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4042 u60 60) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z5761 u48 48),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1744,Z7346,Z1744,Z1744⟩,Z2665⟩,⟨⟨Z247,(R Z4562 u48 48),Z247,Z247⟩,⟨Z1041,Z6751,Z1041,Z1041⟩,⟨Z1937,Z7771,Z1937,Z1937⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z387,(R (R Z4839 u76 76) u100 100),Z387,Z387⟩,⟨(R u57 Z1248 57),Z6858,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2161 u46 46) u58 58),Z3451⟩,⟨⟨Z615,(R (R Z5379 u56 56) u120 120),Z615,Z615⟩,⟨Z1461,Z7055,Z1461,Z1461⟩,(R u127 (R u111 Z2446 111) 127),Z3718⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4248 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z5817 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z7445,Z1779,Z1779⟩,Z2752⟩,⟨⟨Z296,(R (R (R Z4662 u48 48) u56 56) u120 120),Z296,Z296⟩,⟨Z1079,Z6770,Z1079,Z1079⟩,Z1975,(R u108 Z3117 108)⟩,⟨⟨Z452,(R (R (R (R Z4886 u48 48) u56 56) u76 76) u120 120),Z452,Z452⟩,⟨(R u82 Z1316 82),Z6893,(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u111 (R u108 Z2216 108) 111),Z3530⟩,⟨⟨Z654,(R Z5462 u60 60),Z654,Z654⟩,⟨(R u126 Z1533 126),Z7077,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u121 Z2535 121),Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4316,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,Z6002,Z928,Z928⟩,⟨Z1825,Z7596,Z1825,Z1825⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z324 71),(R Z4716 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u82 Z1121 82),Z6810,(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u111 (R u71 Z2021 71) 111),Z3337⟩,⟨⟨(R Z489 u76 76),(R (R Z4963 u56 56) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1361,Z6925,Z1361,Z1361⟩,(R u108 (R (R Z2293 u76 76) u100 100) 108),Z3589⟩,⟨⟨Z692,(R (R Z5548 u56 56) u120 120),Z692,Z692⟩,⟨(R u127 Z1598 127),Z7195,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2589,Z3861⟩⟩,⟨⟨⟨Z156,Z4386,Z156,Z156⟩,⟨(R u84 Z1004 84),Z6724,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,Z7705,Z1897,Z1897⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z340 7),(R Z4769 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z6831,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2089 57),Z3386⟩,⟨⟨(R Z543 u76 76),(R (R Z5051 u56 56) u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1390,Z6995,Z1390,Z1390⟩,(R u126 Z2384 126),Z3661⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z7266,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2644,(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4068,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R (R Z5771 u48 48) u56 56) u120 120),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1757,Z7377,Z1757,Z1757⟩,(R (R (R Z2691 u20 20) u56 56) u60 60)⟩,⟨⟨Z269,(R Z4594 u48 48),Z269,Z269⟩,⟨Z1053,Z6755,Z1053,Z1053⟩,⟨Z1956,Z7789,Z1956,Z1956⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u65 Z415 65),(R Z4859 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z6867,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u108 Z2166 108),Z3471⟩,⟨⟨Z628,(R Z5399 u48 48),Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),Z7060,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u111 (R u108 Z2487 108) 111),Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4276,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 (R u82 Z892 82) 84),(R (R Z5825 u56 56) u120 120),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1791,Z7454,Z1791,Z1791⟩,Z2761⟩,⟨⟨(R u7 Z305 7),(R (R Z4668 u48 48) u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z6780,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,(R u7 Z1984 7),(R u126 Z3208 126)⟩,⟨⟨Z459,(R Z4894 u76 76),Z459,Z459⟩,⟨Z1326,Z6899,Z1326,Z1326⟩,(R u108 Z2223 108),Z3545⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5481 u48 48),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z7132,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2544 121),Z3809⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4334,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z6602,Z943,Z943⟩,⟨Z1834,Z7613,Z1834,Z1834⟩,(R Z2848 u56 56)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4724 u56 56) u60 60) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z6816,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2052 u48 48),Z3353⟩,⟨⟨Z499,(R (R Z5009 u56 56) u120 120),Z499,Z499⟩,⟨Z1366,Z6936,Z1366,Z1366⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3610⟩,⟨⟨Z700,(R (R Z5574 u56 56) u120 120),Z700,Z700⟩,⟨(R u64 (R u32 Z1613 32) 64),Z7201,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,(R u82 Z2602 82),Z3881⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4476 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z6732,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1903,Z7741,Z1903,Z1903⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4787 u76 76) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z6839,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2112 121),Z3413⟩,⟨⟨Z548,(R Z5233 u60 60),Z548,Z548⟩,⟨Z1394,Z7017,Z1394,Z1394⟩,(R u126 Z2391 126),Z3677⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5705 u56 56) u60 60) u100 100) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z7273,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2651,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4092,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R Z5784 u60 60),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1761 u100 100),Z7416,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u84 Z2707 84)⟩,⟨⟨Z287,(R (R Z4610 u56 56) u120 120),Z287,Z287⟩,⟨Z1064,Z6759,Z1064,Z1064⟩,⟨Z1962,Z7810,Z1962,Z1962⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u65 Z424 65),(R (R Z4869 u48 48) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z6884,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 Z2177 108),Z3501⟩,⟨⟨Z644,(R (R Z5409 u56 56) u120 120),Z644,Z644⟩,⟨Z1485,Z7069,Z1485,Z1485⟩,(R u108 Z2498 108),Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4286 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R u82 Z902 82) 84),(R (R (R Z5844 u48 48) u56 56) u120 120),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R Z1814 u100 100),Z7466,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z4688 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u82 Z1107 82),Z6785,(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R u7 Z1996 7),(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨Z473,(R (R (R (R Z4901 u56 56) u60 60) u76 76) u120 120),Z473,Z473⟩,⟨Z1341,Z6910,Z1341,Z1341⟩,(R u111 Z2232 111),Z3566⟩,⟨⟨Z680,(R (R (R Z5491 u48 48) u56 56) u120 120),Z680,Z680⟩,⟨(R u32 Z1554 32),Z7153,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u121 Z2551 121),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4346,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z6715,Z969,Z969⟩,⟨Z1873,Z7650,Z1873,Z1873⟩,Z2863⟩,⟨⟨(R u71 Z332 71),(R Z4741 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z6820,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2071,Z3372⟩,⟨⟨Z514,(R Z5027 u60 60),Z514,Z514⟩,⟨Z1375,Z6940,Z1375,Z1375⟩,(R u111 Z2323 111),Z3627⟩,⟨⟨Z704,(R (R (R Z5660 u56 56) u100 100) u120 120),Z704,Z704⟩,⟨(R u32 Z1623 32),Z7248,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2619,(R Z3967 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1014 84),Z6738,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1919,Z7749,Z1919,Z1919⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1184 32),Z6846,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u121 Z2123 121),Z3427⟩,⟨⟨Z554,(R (R Z5324 u56 56) u120 120),Z554,Z554⟩,⟨(R u32 Z1406 32),Z7041,(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u127 (R u111 Z2430 111) 127),Z3694⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5725 u48 48),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1704 65),Z7294,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2657,(R Z4015 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4032 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u48 48),(R (R (R Z5750 u56 56) u60 60) u120 120),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1726,Z7300,Z1726,Z1726⟩,Z2662⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4543 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1028,Z6743,Z1028,Z1028⟩,⟨Z1925,Z7761,Z1925,Z1925⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z4819 u48 48) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z6854,Z1235,Z1235⟩,Z2136,Z3446⟩,⟨⟨(R Z569 u44 44),(R Z5371 u60 60),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R u84 Z1435 84),Z7048,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u127 (R u111 Z2441 111) 127),Z3713⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4236,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5799 u48 48) u56 56) u120 120),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1767,Z7434,Z1767,Z1767⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z293,(R Z4642 u60 60),Z293,Z293⟩,⟨Z1074,Z6767,Z1074,Z1074⟩,Z1972,(R u121 Z3060 121)⟩,⟨⟨Z436,(R (R Z4881 u60 60) u76 76),Z436,Z436⟩,⟨(R (R Z1311 u30 30) u58 58),Z6890,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R Z2210 u44 44) u47 47),Z3519⟩,⟨⟨Z651,(R Z5429 u60 60),Z651,Z651⟩,⟨(R Z1497 u125 125),Z7074,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u57 Z2518 57),Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4304 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z910 82),(R (R (R Z5866 u56 56) u60 60) u120 120),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1821,Z7590,Z1821,Z1821⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4710 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u82 Z1114 82),Z6807,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R u71 Z2016 71),Z3319⟩,⟨⟨Z486,Z4947,Z486,Z486⟩,⟨Z1355,Z6922,Z1355,Z1355⟩,(R u108 Z2280 108),Z3574⟩,⟨⟨Z686,(R (R (R Z5529 u56 56) u100 100) u120 120),Z686,Z686⟩,⟨(R u127 Z1594 127),Z7190,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R Z2584 u18 18) u58 58),Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4364 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),Z6721,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,Z7689,Z1893,Z1893⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z337 7),(R Z4746 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z6827,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2082 u100 100) u120 120),Z3382⟩,⟨⟨Z535,(R (R (R Z5039 u48 48) u56 56) u120 120),Z535,Z535⟩,⟨Z1387,Z6985,Z1387,Z1387⟩,(R u126 Z2377 126),Z3649⟩,⟨⟨(R u7 Z716 7),(R (R Z5680 u48 48) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z7255,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2634,(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4059,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u76 76),(R (R Z5765 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1746,Z7355,Z1746,Z1746⟩,Z2666⟩,⟨⟨Z265,Z4570,Z265,Z265⟩,⟨Z1044,Z6752,Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),Z7774,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z6861,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3454⟩,⟨⟨Z620,(R (R Z5387 u56 56) u120 120),Z620,Z620⟩,⟨Z1464,Z7056,Z1464,Z1464⟩,(R u111 Z2449 111),Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4268 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z5819 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z7446,Z1787,Z1787⟩,Z2755⟩,⟨⟨Z297,(R (R (R Z4663 u48 48) u56 56) u120 120),Z297,Z297⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z6771,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,Z1976,(R Z3119 u128 128)⟩,⟨⟨Z453,(R (R (R Z4887 u48 48) u60 60) u76 76),Z453,Z453⟩,⟨(R u82 Z1319 82),Z6894,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u108 Z2217 108),Z3531⟩,⟨⟨Z657,(R Z5466 u48 48),Z657,Z657⟩,⟨(R u126 Z1535 126),Z7080,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2538 121),Z3805⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4322 u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z938 u20 20),Z6022,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1828,Z7605,Z1828,Z1828⟩,(R Z2821 u120 120)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4721 u56 56) u60 60) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,Z6811,Z1126,Z1126⟩,(R u71 Z2022 71),Z3339⟩,⟨⟨(R Z490 u76 76),(R Z4972 u48 48),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1362,Z6927,Z1362,Z1362⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z3591⟩,⟨⟨Z693,(R Z5559 u48 48),Z693,Z693⟩,⟨(R Z1600 u96 96),Z7196,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2592,Z3866⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4391,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1006 84),Z6725,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1898,Z7707,Z1898,Z1898⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z6832,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2091 57),Z3388⟩,⟨⟨(R Z544 u76 76),(R (R (R Z5054 u56 56) u60 60) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1391,Z6996,Z1391,Z1391⟩,(R u126 Z2386 126),Z3663⟩,⟨⟨(R u71 Z736 71),(R (R Z5696 u60 60) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z7267,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2645,(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4083,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5776 u56 56) u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1758,Z7378,Z1758,Z1758⟩,Z2694⟩,⟨⟨Z270,(R Z4595 u48 48),Z270,Z270⟩,⟨Z1056,Z6756,Z1056,Z1056⟩,⟨Z1957,Z7798,Z1957,Z1957⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4861 u48 48) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z6868,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2171,Z3472⟩,⟨⟨Z631,(R (R (R Z5400 u48 48) u56 56) u120 120),Z631,Z631⟩,⟨Z1475,Z7061,Z1475,Z1475⟩,(R u111 Z2489 111),Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4278,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 (R u82 Z894 82) 84),(R (R Z5832 u56 56) u120 120),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1803,Z7459,Z1803,Z1803⟩,Z2764⟩,⟨⟨(R u7 Z306 7),(R (R Z4683 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u82 Z1103 82),Z6782,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u7 Z1987 7),(R u126 Z3209 126)⟩,⟨⟨Z462,(R (R (R Z4895 u56 56) u76 76) u120 120),Z462,Z462⟩,⟨(R u82 Z1328 82),Z6900,(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R u108 Z2224 108),Z3550⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5485 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z7145,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2547 121),Z3821⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4339,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 Z945 84),Z6634,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1837,Z7625,Z1837,Z1837⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨(R u71 Z329 71),(R Z4736 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z6817,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2053 u56 56),Z3355⟩,⟨⟨Z500,(R Z5014 u48 48),Z500,Z500⟩,⟨Z1369,Z6937,Z1369,Z1369⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3611⟩,⟨⟨Z701,(R (R Z5581 u56 56) u120 120),Z701,Z701⟩,⟨(R u32 Z1614 32),Z7220,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u82 Z2605 82),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4480 u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z6733,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1905,Z7742,Z1905,Z1905⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z361 71),(R Z4790 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z6840,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2115 121),Z3422⟩,⟨⟨Z549,(R (R (R Z5255 u56 56) u100 100) u120 120),Z549,Z549⟩,⟨(R u32 Z1395 32),Z7020,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u126 Z2393 126),Z3679⟩,⟨⟨(R u71 Z745 71),(R Z5710 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z7276,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2652,(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4095 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5786 u56 56) u60 60) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1762 u100 100),Z7418,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2713 u100 100) u120 120)⟩,⟨⟨Z288,(R Z4614 u60 60),Z288,Z288⟩,⟨Z1067,Z6762,Z1067,Z1067⟩,⟨Z1963,Z7817,Z1963,Z1963⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4873 u56 56) u76 76) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z6885,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2187,Z3503⟩,⟨⟨Z646,(R (R Z5412 u56 56) u120 120),Z646,Z646⟩,⟨Z1487,Z7070,Z1487,Z1487⟩,Z2507,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4290,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R u82 Z903 82) 84),(R (R (R Z5847 u48 48) u56 56) u120 120),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R Z1815 u100 100),Z7469,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R Z4699 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u82 Z1108 82),Z6786,(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u71 Z2007 71),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z476,(R Z4935 u60 60),Z476,Z476⟩,⟨Z1346,Z6911,Z1346,Z1346⟩,(R u111 Z2233 111),Z3568⟩,⟨⟨Z681,(R (R Z5496 u56 56) u120 120),Z681,Z681⟩,⟨(R u32 Z1556 32),Z7156,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2556,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4350,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 (R u82 Z997 82) 84),Z6716,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1876,Z7665,Z1876,Z1876⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z333 71),(R Z4742 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z6821,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2077 u100 100) u120 120),Z3373⟩,⟨⟨Z515,(R Z5029 u48 48),Z515,Z515⟩,⟨Z1376,Z6941,Z1376,Z1376⟩,(R u111 Z2332 111),Z3642⟩,⟨⟨Z705,(R (R Z5661 u60 60) u100 100),Z705,Z705⟩,⟨(R u64 (R u32 Z1624 32) 64),Z7249,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,Z2620,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1016 84),Z6739,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1920,Z7752,Z1920,Z1920⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z365 71),(R Z4803 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6848,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u121 Z2125 121),Z3428⟩,⟨⟨Z557,(R Z5333 u48 48),Z557,Z557⟩,⟨(R (R Z1418 u20 20) u60 60),Z7043,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,(R u127 (R u111 Z2433 111) 127),Z3696⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5734 u48 48),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1706,Z7295,Z1706,Z1706⟩,Z2658,(R (R Z4022 u48 48) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,(R (R Z5758 u56 56) u120 120),Z788,Z788⟩,⟨Z1729,Z7302,Z1729,Z1729⟩,Z2663⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4555,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z6746,Z1032,Z1032⟩,⟨Z1928,Z7768,Z1928,Z1928⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z6856,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3447⟩,⟨⟨Z599,(R Z5375 u48 48),Z599,Z599⟩,⟨(R (R Z1443 u76 76) u96 96),Z7051,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u127 (R u111 Z2443 111) 127),Z3715⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4240,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R Z5804 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,Z7437,Z1770,Z1770⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z294,(R Z4644 u60 60),Z294,Z294⟩,⟨Z1075,Z6768,Z1075,Z1075⟩,Z1973,(R u108 Z3105 108)⟩,⟨⟨Z440,(R (R Z4883 u48 48) u76 76),Z440,Z440⟩,⟨(R (R Z1312 u18 18) u58 58),Z6891,(R (R Z1312 u18 18) u58 58),(R (R Z1312 u18 18) u58 58)⟩,(R (R Z2212 u44 44) u47 47),Z3522⟩,⟨⟨Z652,(R (R (R Z5451 u56 56) u100 100) u120 120),Z652,Z652⟩,⟨(R Z1498 u125 125),Z7075,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u57 Z2521 57),Z3789⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4306 u60 60),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z915 82),(R (R (R Z5869 u56 56) u60 60) u120 120),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1822,Z7592,Z1822,Z1822⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z4711 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1116,Z6808,Z1116,Z1116⟩,(R u111 (R u71 Z2018 71) 111),Z3322⟩,⟨⟨(R Z487 u76 76),(R (R Z4949 u56 56) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1358,Z6923,Z1358,Z1358⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3579⟩,⟨⟨Z690,(R (R Z5530 u60 60) u100 100),Z690,Z690⟩,⟨(R u127 Z1595 127),Z7192,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R (R Z2585 u18 18) u54 54) u58 58),Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4376 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),Z6722,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1894,Z7692,Z1894,Z1894⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z6829,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2083,Z3384⟩,⟨⟨(R Z540 u76 76),(R (R Z5040 u48 48) u60 60),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1388,Z6993,Z1388,Z1388⟩,(R u126 Z2380 126),Z3651⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z7263,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2640,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4060,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z5766 u60 60),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1755,Z7370,Z1755,Z1755⟩,Z2669⟩,⟨⟨Z267,(R (R Z4578 u56 56) u120 120),Z267,Z267⟩,⟨Z1049,Z6753,Z1049,Z1049⟩,⟨Z1951,Z7777,Z1951,Z1951⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z6863,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u108 Z2163 108),Z3456⟩,⟨⟨Z621,(R Z5390 u48 48),Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),Z7058,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u111 (R u108 Z2481 108) 111),Z3721⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4274,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5820 u48 48) u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z7448,Z1788,Z1788⟩,Z2757⟩,⟨⟨Z298,(R (R (R Z4664 u48 48) u56 56) u120 120),Z298,Z298⟩,⟨(R (R Z1100 u30 30) u54 54),Z6772,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z1977,(R u126 Z3204 126)⟩,⟨⟨Z454,(R (R (R Z4891 u56 56) u76 76) u120 120),Z454,Z454⟩,⟨Z1320,Z6895,Z1320,Z1320⟩,(R u111 (R u108 Z2220 108) 111),Z3533⟩,⟨⟨Z663,(R (R Z5470 u56 56) u120 120),Z663,Z663⟩,⟨(R u126 Z1536 126),Z7129,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2541 121),Z3806⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4324 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z6030,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1830,Z7607,Z1830,Z1830⟩,Z2825⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4722 u56 56) u60 60) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z6812,Z1129,Z1129⟩,(R u111 (R u71 Z2023 71) 111),Z3351⟩,⟨⟨Z491,(R Z4992 u100 100),Z491,Z491⟩,⟨Z1363,Z6933,Z1363,Z1363⟩,Z2295,Z3593⟩,⟨⟨Z695,(R (R (R Z5569 u48 48) u56 56) u120 120),Z695,Z695⟩,⟨(R u32 Z1611 32),Z7197,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u82 Z2596 82),Z3868⟩⟩,⟨⟨⟨Z163,(R Z4414 u60 60),Z163,Z163⟩,⟨(R u84 (R u82 Z1007 82) 84),Z6726,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1900,Z7713,Z1900,Z1900⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z4782 u60 60) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z6833,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2095 57),Z3390⟩,⟨⟨Z545,(R Z5206 u60 60),Z545,Z545⟩,⟨Z1392,Z6999,Z1392,Z1392⟩,(R u126 Z2388 126),Z3665⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z7270,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2646,(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5780 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1759 u100 100),Z7381,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u84 Z2696 84)⟩,⟨⟨Z271,Z4600,Z271,Z271⟩,⟨Z1058,Z6757,Z1058,Z1058⟩,⟨Z1960,Z7801,Z1960,Z1960⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z421 65),(R Z4863 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z6869,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2173 108),Z3498⟩,⟨⟨Z632,(R (R Z5401 u48 48) u60 60),Z632,Z632⟩,⟨Z1476,Z7062,Z1476,Z1476⟩,(R u108 Z2491 108),Z3738⟩⟩,⟨⟨⟨Z35,Z4279,Z35,Z35⟩,⟨(R u82 Z899 82),(R (R (R Z5835 u56 56) u60 60) u120 120),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1805,Z7461,Z1805,Z1805⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z308 7),(R (R Z4684 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1104,Z6783,Z1104,Z1104⟩,(R u7 Z1990 7),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z464,(R (R (R Z4898 u56 56) u76 76) u120 120),Z464,Z464⟩,⟨(R u82 Z1331 82),Z6901,(R u82 Z1331 82),(R u82 Z1331 82)⟩,(R u111 Z2226 111),Z3563⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5486 u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1547 u96 96),Z7147,(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u121 Z2548 121),Z3823⟩⟩,⟨⟨⟨Z88,(R Z4342 u48 48),Z88,Z88⟩,⟨(R u84 Z948 84),Z6713,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1839 u44 44),Z7636,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R u71 Z330 71),(R (R Z4739 u76 76) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z6818,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2055 u48 48) u56 56),Z3357⟩,⟨⟨Z503,Z5016,Z503,Z503⟩,⟨Z1372,Z6938,Z1372,Z1372⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3613⟩,⟨⟨Z702,(R (R (R Z5584 u56 56) u60 60) u120 120),Z702,Z702⟩,⟨(R u64 (R u32 Z1615 32) 64),Z7241,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,Z2607,Z3939⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4486 u48 48) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z6735,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1909,Z7743,Z1909,Z1909⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4792 u48 48) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z6841,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2117 121),Z3424⟩,⟨⟨Z551,(R (R (R Z5310 u56 56) u60 60) u120 120),Z551,Z551⟩,⟨Z1397,Z7037,Z1397,Z1397⟩,(R u126 Z2394 126),Z3689⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5714 u56 56) u120 120),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1701 65),Z7278,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2655,(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z5793 u56 56) u120 120),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1763,Z7421,Z1763,Z1763⟩,Z2719⟩,⟨⟨Z289,(R Z4616 u60 60),Z289,Z289⟩,⟨Z1070,Z6763,Z1070,Z1070⟩,⟨Z1966,Z7825,Z1966,Z1966⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u65 Z428 65),(R (R Z4874 u60 60) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,Z6886,Z1282,Z1282⟩,Z2189,Z3505⟩,⟨⟨Z647,(R Z5413 u60 60),Z647,Z647⟩,⟨Z1490,Z7071,Z1490,Z1490⟩,(R u57 Z2509 57),Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R (R (R Z5850 u48 48) u56 56) u60 60) u120 120),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R Z1816 u100 100),Z7472,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z317 7),(R (R Z4700 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u82 Z1109 82),Z6788,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u71 Z2010 71),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z483,Z4937,Z483,Z483⟩,⟨Z1347,Z6912,Z1347,Z1347⟩,(R u108 Z2269 108),Z3569⟩,⟨⟨Z682,(R (R Z5503 u56 56) u120 120),Z682,Z682⟩,⟨(R u32 Z1559 32),Z7165,(R u32 Z1559 32),(R u32 Z1559 32)⟩,Z2560,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4352,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 (R u82 Z998 82) 84),Z6718,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1879,Z7668,Z1879,Z1879⟩,(R u127 Z2866 127)⟩,⟨⟨Z334,(R Z4743 u76 76),Z334,Z334⟩,⟨(R u7 Z1146 7),Z6822,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2078 u100 100),Z3375⟩,⟨⟨Z518,(R (R Z5033 u56 56) u120 120),Z518,Z518⟩,⟨Z1378,Z6964,Z1378,Z1378⟩,(R u111 Z2334 111),Z3644⟩,⟨⟨(R u7 Z707 7),(R (R Z5665 u48 48) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z7250,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,Z2623,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1021 84),Z6740,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1921,Z7753,Z1921,Z1921⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z366 71),(R Z4807 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),Z6849,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 Z2126 121),Z3439⟩,⟨⟨Z558,(R Z5353 u100 100),Z558,Z558⟩,⟨(R u84 Z1422 84),Z7044,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u127 (R u111 Z2435 111) 127),Z3707⟩,⟨⟨Z758,(R (R (R Z5735 u48 48) u56 56) u120 120),Z758,Z758⟩,⟨Z1712,Z7297,Z1712,Z1712⟩,Z2659,(R (R Z4023 u48 48) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,(R Z5759 u60 60),Z799,Z799⟩,⟨Z1743,Z7325,Z1743,Z1743⟩,Z2664⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4559,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,Z6749,Z1038,Z1038⟩,⟨Z1931,Z7769,Z1931,Z1931⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z386,(R (R Z4824 u60 60) u76 76),Z386,Z386⟩,⟨(R u57 Z1242 57),Z6857,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3449⟩,⟨⟨Z609,Z5377,Z609,Z609⟩,⟨Z1447,Z7053,Z1447,Z1447⟩,(R u127 (R u111 Z2444 111) 127),Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4243 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5814 u56 56) u60 60) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,Z7444,Z1773,Z1773⟩,Z2749⟩,⟨⟨Z295,(R Z4654 u48 48),Z295,Z295⟩,⟨Z1076,Z6769,Z1076,Z1076⟩,Z1974,(R u108 Z3107 108)⟩,⟨⟨Z443,(R (R Z4884 u48 48) u76 76),Z443,Z443⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),Z6892,(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,(R Z2213 u44 44),Z3524⟩,⟨⟨Z653,(R Z5457 u48 48),Z653,Z653⟩,⟨(R Z1499 u125 125),Z7076,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2524 57),Z3795⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4308 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,Z5986,Z917,Z917⟩,⟨Z1824,Z7595,Z1824,Z1824⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z322 71),(R Z4714 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u82 Z1119 82),Z6809,(R u82 Z1119 82),(R u82 Z1119 82)⟩,(R u71 Z2019 71),Z3326⟩,⟨⟨(R Z488 u76 76),Z4956,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1359,Z6924,Z1359,Z1359⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),Z3581⟩,⟨⟨Z691,(R Z5544 u48 48),Z691,Z691⟩,⟨(R u127 Z1597 127),Z7193,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R (R Z2586 u18 18) u54 54) u58 58),Z3854⟩⟩,⟨⟨⟨Z141,Z4383,Z141,Z141⟩,⟨(R u84 Z1003 84),Z6723,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1895,Z7698,Z1895,Z1895⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4749 u60 60) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z6830,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2086 57),Z3385⟩,⟨⟨(R Z541 u76 76),(R (R Z5044 u56 56) u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1389,Z6994,Z1389,Z1389⟩,(R u126 Z2382 126),Z3658⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5690 u48 48) u56 56) u100 100) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1680,Z7265,Z1680,Z1680⟩,Z2642,(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4064,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z808 u96 96),(R Z5770 u48 48),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1756,Z7375,Z1756,Z1756⟩,(R (R (R Z2688 u20 20) u56 56) u60 60)⟩,⟨⟨Z268,(R (R Z4579 u56 56) u120 120),Z268,Z268⟩,⟨Z1051,Z6754,Z1051,Z1051⟩,⟨Z1952,Z7780,Z1952,Z1952⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4857 u60 60) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z6864,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u108 Z2164 108),Z3470⟩,⟨⟨Z625,(R (R Z5394 u56 56) u120 120),Z625,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),Z7059,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u111 (R u108 Z2485 108) 111),Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4275,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u82 Z891 82) 84),(R (R Z5821 u48 48) u60 60),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1790,Z7451,Z1790,Z1790⟩,Z2758⟩,⟨⟨(R u7 Z304 7),(R (R Z4666 u48 48) u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z6774,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,(R u7 Z1981 7),(R u126 Z3207 126)⟩,⟨⟨Z456,(R (R Z4892 u60 60) u76 76),Z456,Z456⟩,⟨(R u82 Z1322 82),Z6896,(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R u111 (R u108 Z2222 108) 111),Z3534⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5471 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z7130,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2542 121),Z3808⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4330,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z942 u20 20),Z6422,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,Z7610,Z1831,Z1831⟩,(R (R Z2847 u56 56) u63 63)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4723 u56 56) u60 60) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z6813,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2030,Z3352⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4999 u56 56) u100 100) u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1364,Z6934,Z1364,Z1364⟩,Z2313,Z3595⟩,⟨⟨Z699,(R (R Z5570 u48 48) u60 60),Z699,Z699⟩,⟨(R u32 Z1612 32),Z7200,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2598,Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4416 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z6731,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1902,Z7734,Z1902,Z1902⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z343 7),(R Z4784 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z6834,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2097 57),Z3412⟩,⟨⟨Z547,(R Z5220 u60 60),Z547,Z547⟩,⟨Z1393,Z7002,Z1393,Z1393⟩,(R u126 Z2390 126),Z3670⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u65 Z1695 65),Z7272,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2647,(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4091,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R Z5783 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u100 100),Z7412,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u84 Z2701 84)⟩,⟨⟨Z286,Z4604,Z286,Z286⟩,⟨Z1060,Z6758,Z1060,Z1060⟩,⟨Z1961,Z7806,Z1961,Z1961⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z6876,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 Z2175 108),Z3500⟩,⟨⟨Z635,(R (R Z5405 u56 56) u120 120),Z635,Z635⟩,⟨Z1484,Z7063,Z1484,Z1484⟩,Z2495,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4283,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 (R u82 Z901 82) 84),(R (R (R Z5840 u48 48) u56 56) u120 120),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨(R Z1813 u100 100),Z7463,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z314 7),(R Z4686 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,Z6784,Z1105,Z1105⟩,(R u7 Z1993 7),(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨Z472,(R (R Z4899 u60 60) u76 76),Z472,Z472⟩,⟨Z1337,Z6909,Z1337,Z1337⟩,(R u111 Z2228 111),Z3564⟩,⟨⟨Z679,(R Z5490 u48 48),Z679,Z679⟩,⟨Z1553,Z7150,Z1553,Z1553⟩,(R u121 Z2550 121),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4343 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),Z6714,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,Z7647,Z1871,Z1871⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z331 71),(R Z4740 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z6819,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2058,Z3359⟩,⟨⟨Z512,(R (R Z5018 u56 56) u120 120),Z512,Z512⟩,⟨Z1373,Z6939,Z1373,Z1373⟩,(R (R Z2320 u46 46) u61 61),Z3620⟩,⟨⟨Z703,(R (R Z5656 u48 48) u100 100),Z703,Z703⟩,⟨(R u64 (R u32 Z1616 32) 64),Z7246,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,Z2613,(R Z3966 u60 60)⟩⟩,⟨⟨⟨Z194,(R Z4496 u100 100),Z194,Z194⟩,⟨(R u84 (R u82 Z1012 82) 84),Z6737,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1914,Z7746,Z1914,Z1914⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z363 71),(R Z4794 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z6843,Z1182,Z1182⟩,(R u121 Z2119 121),Z3425⟩,⟨⟨Z552,Z5317,Z552,Z552⟩,⟨(R u32 Z1400 32),Z7038,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2396,Z3691⟩,⟨⟨(R u71 Z748 71),(R Z5723 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z7285,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2656,(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4111 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5794 u60 60),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1764 u100 100),Z7423,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2735⟩,⟨⟨Z290,(R Z4623 u48 48),Z290,Z290⟩,⟨Z1072,Z6764,Z1072,Z1072⟩,Z1969,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4876 u48 48) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z6888,Z1288,Z1288⟩,Z2204,Z3506⟩,⟨⟨Z649,(R (R (R Z5415 u56 56) u60 60) u120 120),Z649,Z649⟩,⟨(R Z1495 u125 125),Z7072,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u57 Z2512 57),Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4302 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R (R Z5860 u56 56) u60 60) u120 120),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1817,Z7481,Z1817,Z1817⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z318 71),(R Z4702 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1110,Z6791,Z1110,Z1110⟩,(R u111 (R u71 Z2012 71) 111),Z3317⟩,⟨⟨Z484,(R Z4940 u100 100),Z484,Z484⟩,⟨Z1349,Z6919,Z1349,Z1349⟩,(R u108 Z2271 108),Z3570⟩,⟨⟨Z683,(R Z5504 u60 60),Z683,Z683⟩,⟨(R Z1579 u63 63),Z7173,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2581 u54 54) u58 58),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4358 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 (R u82 Z999 82) 84),Z6719,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1883,Z7676,Z1883,Z1883⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z335 7),(R (R Z4744 u48 48) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z6823,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2079 u100 100) u120 120),Z3376⟩,⟨⟨Z519,(R Z5036 u48 48),Z519,Z519⟩,⟨Z1384,Z6975,Z1384,Z1384⟩,(R u111 Z2336 111),Z3645⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z7251,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,Z2630,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4506 u60 60) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z6741,Z1023,Z1023⟩,⟨Z1923,Z7754,Z1923,Z1923⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z367 71),(R Z4808 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1220 84),Z6850,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 Z2128 121),Z3443⟩,⟨⟨Z560,(R (R (R Z5360 u56 56) u100 100) u120 120),Z560,Z560⟩,⟨Z1424,Z7046,Z1424,Z1424⟩,(R u127 (R u111 Z2437 111) 127),Z3710⟩,⟨⟨(R u32 Z761 32),(R (R Z5740 u56 56) u120 120),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1723,Z7298,Z1723,Z1723⟩,Z2660,(R Z4026 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24335 ok24335)
