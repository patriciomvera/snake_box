import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s30546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774704900767711239) (lf 57349) (lf 57349)) (node (lf 10625756950164884619280) (lf 7822230229749414133804) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033746499) (lf 1032304) (lf 5033746499) (lf 5033746499)) (lf 8781695141208057757862)) (node (node (lf 352267) (lf 918836583665713163) (lf 352267) (lf 352267)) (node (lf 15637815463) (lf 94566456688684) (lf 15637815463) (lf 15637815463)) (node (lf 42336231399437) (lf 630578715964833800) (lf 42336231399437) (lf 42336231399437)) (lf 811091)) (node (node (lf 11879456905) (lf 702645112806801432) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 1026919679543509044) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708356) (lf 127555697704980) (lf 118761551708356) (lf 118761551708356)) (lf 3211543)) (node (node (lf 119309428007049) (lf 6862999529118679597084) (lf 119309428007049) (lf 119309428007049)) (node (lf 7010591510958326464662) (lf 954865382027067450) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523571287) (lf 891817192172601406) (lf 8523571287) (lf 8523571287)) (lf 3211601))) (node (node (node (lf 1335429) (lf 810742494416699403) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 8486340038001930223660) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565911115702276) (lf 981901275053113428) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 61030076604459)) (node (node (lf 112711552835717) (lf 14362402902) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044931881714614408) (lf 837768494254080052) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465227) (lf 1071957875511640072) (lf 5436465227) (lf 5436465227)) (lf 8523800663)) (node (node (lf 46732801122323) (lf 810731503863889944) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369155862660497424) (lf 112162400469046) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 135804250415303) (lf 1071957876451164182) (lf 135804250415303) (lf 135804250415303)) (lf 3326241)) (node (node (lf 120409073885339) (lf 8412553052910864777244) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341803) (lf 126457528238156) (lf 4228341803) (lf 4228341803)) (node (lf 15504023779) (lf 1044949475108126800) (lf 15504023779) (lf 15504023779)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 837768490630152203) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 7822338316140471222316) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736546106338197510) (lf 117655798022230) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1957999)) (node (node (lf 647215) (lf 1035940071326973959) (lf 647215) (lf 647215)) (node (lf 6862972516324592599178) (lf 918833286473154612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071971074416656582) (lf 972854491231715340) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3227907)) (node (node (lf 100615985504407) (lf 10201530392) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 8634031089679745056822) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348761) (lf 828755800930730020) (lf 53332287348761) (lf 53332287348761)) (lf 3244337)) (node (node (lf 1946329101) (lf 7896125283639350624284) (lf 1946329101) (lf 1946329101)) (node (lf 483357) (lf 125358687682646) (lf 483357) (lf 483357)) (lf 125909316706469) (lf 3359083))) (node (node (node (lf 1122439) (lf 12214255623) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 981879284283686956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385855918090) (lf 125352782102624) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131407411994799)) (node (node (lf 1187857) (lf 125352379449355) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 963869283820683316) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 936849886958714892) (lf 14430150867) (lf 14430150867)) (lf 3195149)) (node (node (lf 18143619768329) (lf 8486484142194890063896) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 117660227125306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1071957877524906022) (lf 1794139) (lf 1794139)) (lf 3260741)) (node (node (lf 253975) (lf 963856090218020892) (lf 253975) (lf 253975)) (node (lf 105015911309471) (lf 917600) (lf 105015911309471) (lf 105015911309471)) (lf 128108608643271) (lf 3252619)))) (node (node (node (node (lf 548869) (lf 837755296490422279) (lf 548869) (lf 548869)) (node (lf 88521223381137) (lf 8486313016404165951532) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161584323) (lf 8634031101774372962380) (lf 14161584323) (lf 14161584323)) (lf 1908841)) (node (node (lf 1400971) (lf 981886982677020730) (lf 1400971) (lf 1400971)) (node (lf 12416589989) (lf 819754094670823476) (lf 12416589989) (lf 12416589989)) (node (lf 1495237412451287052) (lf 828744803935240200) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023635)) (node (node (lf 14027202705) (lf 7822194189957278826520) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 1053941277307781172) (lf 16040468655) (lf 16040468655)) (node (lf 14497259716) (lf 1071975465952673812) (lf 14497259716) (lf 14497259716)) (lf 3326231)) (node (node (lf 972878684850667656) (lf 7896017197248293535772) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651826838) (lf 8634058113476532584506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357932064948254) (lf 1071961177267748926) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3342673))) (node (node (node (lf 1597575) (lf 11543863340) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 837764097147093036) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 116556689047636) (lf 125908377247941) (lf 125908377247941)) (lf 1630363545428901930)) (node (node (lf 7527046280383705464964) (lf 15301927012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 693631310173995020) (lf 5302214727) (lf 5302214727)) (lf 16577781943)) (node (node (lf 46732801187861) (lf 7822257240352062128152) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450157) (lf 12214599734) (lf 1450157) (lf 1450157)) (node (lf 135804116066455) (lf 891813891624452122) (lf 135804116066455) (lf 135804116066455)) (lf 3211559)) (node (node (lf 8043492070650799079562) (lf 837755301054070812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 13691240524) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 1071984267011932264) (lf 15772475619) (lf 15772475619)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 918833285130780679) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 954857685445673004) (lf 15369347237) (lf 15369347237)) (node (lf 127007486173379) (lf 117656200872022) (lf 127007486173379) (lf 127007486173379)) (lf 62129856929839)) (node (node (lf 1302673) (lf 1053958868151468043) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 918833288486420532) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540220432) (lf 6493929530858903093260) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3318163)) (node (node (lf 118208171532435) (lf 918817894920978456) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 963870383332311094) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 1044936279626416164) (lf 66526426865689) (lf 66526426865689)) (lf 3359031)) (node (node (lf 87971467575436) (lf 8633995046589074866204) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564735) (lf 14362280022) (lf 1564735) (lf 1564735)) (lf 1044961022799544484) (lf 3162479))) (node (node (node (lf 1122313) (lf 918834384642424839) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 1053936877919010860) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 8456700000) (lf 120410282221763) (lf 120410282221763)) (lf 131407344681134)) (node (node (lf 5435957261) (lf 8053981195) (lf 5435957261) (lf 5435957261)) (node (lf 95119165653132) (lf 8412697181293080428596) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698602707) (lf 8781695091172493295628) (lf 14698602707) (lf 14698602707)) (lf 3162383)) (node (node (lf 48930482233365) (lf 1026904285978066968) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091751) (lf 126456320278586) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 936849888971980842) (lf 120410684874907) (lf 120410684874907)) (lf 3227975)) (node (node (lf 12819112095) (lf 8634103132980131954716) (lf 12819112095) (lf 12819112095)) (node (lf 1564857) (lf 128658162139236) (lf 1564857) (lf 1564857)) (lf 131407277777063) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 918820090991050763) (lf 286731) (lf 286731)) (node (lf 725166411895472272) (lf 6863008545114027376684) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15235342531) (lf 1035940071327137868) (lf 15235342531) (lf 15235342531)) (lf 66528037642341)) (node (node (lf 81000833945388945089052676) (lf 102262634921995) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637880997) (lf 102266661453876) (lf 15637880997) (lf 15637880997)) (node (lf 112713566560397) (lf 7674566185375712411656) (lf 112713566560397) (lf 112713566560397)) (lf 1728691)) (node (node (lf 1812111379) (lf 7527082313574408159256) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 102266795671606) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 6493992586751244533782) (lf 48934106488855) (lf 48934106488855)) (lf 3244315)) (node (node (lf 85231410240267290920763402) (lf 8633886960198017777692) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515703) (lf 1026922977138868282) (lf 1515703) (lf 1515703)) (node (lf 6510223393) (lf 972886383511928902) (lf 6510223393) (lf 6510223393)) (lf 3227993))) (node (node (node (lf 1335443) (lf 981879282806915083) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 119858310889516) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276964839618) (lf 116556689178708) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 131407411962027)) (node (node (lf 385041) (lf 15704342535) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 125356405981236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 765688905285664780) (lf 7449731143) (lf 7449731143)) (lf 206716307161192)) (node (node (lf 30238650343447) (lf 116558433779736) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 12214730806) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1044936278955327514) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326247)) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 125358553464916) (lf 105015911211163) (lf 105015911211163)) (lf 15772442787) (lf 3424613))) (node (node (node (lf 13221568645) (lf 981883680853491723) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 954857687458938924) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177349128326) (lf 8486529214475047567450) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826438324327)) (node (node (lf 1695883) (lf 1053962166686400523) (lf 1695883) (lf 1695883)) (node (lf 3020251173) (lf 8486457135990288580660) (lf 3020251173) (lf 3020251173)) (node (lf 114912791199888) (lf 8781343810401557757964) (lf 114912791199888) (lf 114912791199888)) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 954846691403137048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557072917) (lf 1053942375477149750) (lf 3557072917) (lf 3557072917)) (node (lf 12691900407449987498008) (lf 828759099599880230) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3244351)) (node (node (lf 2214846491) (lf 954848889352650780) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719070832476190) (lf 126458467762266) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 61029942616135) (lf 3342703))) (node (node (node (lf 1188963496369373188) (lf 1035927978913873974) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127005875298467) (lf 8486529189186280128556) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 125352782266468) (lf 129207314768067) (lf 129207314768067)) (lf 62129856913457)) (node (node (lf 3288604689) (lf 6641530511643681980440) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 1026919677798645812) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 936836688792256532) (lf 14698569875) (lf 14698569875)) (lf 3293455)) (node (node (lf 88520954929289) (lf 94568469331996) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802102669463) (lf 12483280954) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410617757850) (lf 855785096081817648) (lf 120410617757850) (lf 120410617757850)) (lf 3162443)) (node (node (lf 1318945) (lf 1035913683719208988) (lf 1318945) (lf 1318945)) (node (lf 12416589985) (lf 128658296356966) (lf 12416589985) (lf 12416589985)) (lf 131407143526567) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 1053928081825431563) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 819749698637578284) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 8486466160781729382484) (lf 55531042086981) (lf 55531042086981)) (lf 1621361844068098148)) (node (node (lf 112710479126669) (lf 13690830859) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637815433) (lf 837768493180338228) (lf 15637815433) (lf 15637815433)) (node (lf 114362968260748) (lf 891813890416492552) (lf 114362968260748) (lf 114362968260748)) (lf 8121147495)) (node (node (lf 14161207443) (lf 8412526029114077249560) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 8486340043499488362550) (lf 1450033) (lf 1450033)) (node (lf 5839052823) (lf 909828289865531414) (lf 5839052823) (lf 5839052823)) (lf 3178785)) (node (node (lf 102815008792731) (lf 100066027552796) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 116561923440716) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 972888582535184458) (lf 6913040483) (lf 6913040483)) (lf 3391835))) (node (node (node (lf 1089541) (lf 1053936877918584843) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 128654404042796) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 981902374027870294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130857656139946)) (node (node (lf 647179) (lf 1106040) (lf 647179) (lf 647179)) (node (lf 129204227498147) (lf 12080578612) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 882782497342128140) (lf 16040730831) (lf 16040730831)) (lf 1720444884563640382)) (node (node (lf 84023517546408279848181766) (lf 125354526933016) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 7896125297933001785398) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 972878685319921696) (lf 53332287348821) (lf 53332287348821)) (lf 3260715)) (node (node (lf 15944730714125) (lf 128653330300956) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 14228062292) (lf 104466155389082) (lf 104466155389082)) (lf 1603338648727339076) (lf 3408231))) (node (node (node (lf 73735) (lf 98964099989515) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 963864886311043116) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 119855224062042) (lf 1663051) (lf 1663051)) (lf 110621361578709332567638062)) (node (node (lf 1433759) (lf 8053850123) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 954862085505450036) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 828759097855049740) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 1253401) (lf 963853889584152600) (lf 1253401) (lf 1253401)) (node (lf 12148162724) (lf 1053942376819408950) (lf 12148162724) (lf 12148162724)) (node (lf 119311374647448) (lf 909828290939273254) (lf 119311374647448) (lf 119311374647448)) (lf 3350935)) (node (node (lf 2080595991) (lf 954848890426392604) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 14630764634) (lf 12819325087) (lf 12819325087)) (lf 61029808136231) (lf 3482023))) (node (node (node (lf 684626317392527492) (lf 100064014286855) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11208532105) (lf 1035922480349102124) (lf 11208532105) (lf 11208532105)) (node (lf 8634058124478159274122) (lf 126452293894246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1657386792662138928)) (node (node (lf 10805715085) (lf 8412417942723020161048) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 98964100350004) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 101166881308692) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227925)) (node (node (lf 119307280507017) (lf 8486276978811053899804) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642742935) (lf 8633995063081749282874) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523620439) (lf 972878686393663536) (lf 8523620439) (lf 8523620439)) (lf 3342667)) (node (node (lf 53328528744465) (lf 6715425585324827770924) (lf 53328528744465) (lf 53328528744465)) (node (lf 104465954111648) (lf 15704391786) (lf 104465954111648) (lf 104465954111648)) (lf 131407143297191) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 774704900767711243) (lf 90117) (lf 90117)) (node (lf 10625756950164750401552) (lf 8043591158634331406380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5570617411) (lf 1032312) (lf 5570617411) (lf 5570617411)) (lf 9076843046387410583718)) (node (node (lf 614411) (lf 954865381221548043) (lf 614411) (lf 614411)) (node (lf 12416508041) (lf 6863008549512073887796) (lf 12416508041) (lf 12416508041)) (node (lf 44535388872717) (lf 828739306377019400) (lf 44535388872717) (lf 44535388872717)) (lf 679987)) (node (node (lf 14026940553) (lf 702645113209454616) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 1035926877858742324) (lf 11879702699) (lf 11879702699)) (node (lf 14497259730) (lf 130854232637460) (lf 14497259730) (lf 14497259730)) (lf 3227927)) (node (node (lf 828750302635278472) (lf 98966515908636) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361651925158) (lf 8634031091878768312378) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357932333449294) (lf 936853188446388286) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3244369))) (node (node (node (lf 1597573) (lf 837764092583575563) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 8633913990591875072044) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 981901275455766612) (lf 117111747289283) (lf 117111747289283)) (lf 58830516477995)) (node (node (lf 112711552966797) (lf 14362001419) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044936279761125512) (lf 837768494790950964) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436465223) (lf 8781623031379431981064) (lf 5436465223) (lf 5436465223)) (lf 8523800631)) (node (node (lf 29139004497941) (lf 810731504266543128) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369155862660481040) (lf 116560447045686) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 119311441649815) (lf 828753601236353050) (lf 119311441649815) (lf 119311441649815)) (lf 3195173)) (node (node (lf 120407194820755) (lf 8633913981795782049820) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341787) (lf 128656551526476) (lf 4228341787) (lf 4228341787)) (node (lf 15772459235) (lf 1071971072872398928) (lf 15772459235) (lf 15772459235)) (lf 3342687))) (node (node (node (lf 1409392645) (lf 12080701492) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 8043699245025388494892) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504384708614) (lf 1026938371241181270) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 62129856929895)) (node (node (lf 81605370723245044590002182) (lf 1053954470104891403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 8412634130898297126964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 1044912086343385100) (lf 1712209) (lf 1712209)) (lf 3252619)) (node (node (lf 118208171548823) (lf 10201579544) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 954863184077553718) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882073) (lf 855785095276511268) (lf 66526426882073) (lf 66526426882073)) (lf 3309873)) (node (node (lf 88521223397517) (lf 918820092333621276) (lf 88521223397517) (lf 88521223397517)) (node (lf 434221) (lf 126458199326806) (lf 434221) (lf 434221)) (lf 128108474179749) (lf 3391851))) (node (node (node (lf 1237127) (lf 12214919222) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 981879284820557868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 126452293746784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407344877774)) (node (node (lf 1140957193) (lf 125352782102539) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 963869284357554228) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 972878683977744396) (lf 14698586323) (lf 14698586323)) (lf 3244301)) (node (node (lf 48930482233367) (lf 981868290106933272) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512784544503578646) (lf 119859250413626) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586635) (lf 828759099868315690) (lf 6107586635) (lf 6107586635)) (lf 3342661)) (node (node (lf 516127) (lf 8486484144393913319452) (lf 516127) (lf 516127)) (node (lf 860289795624386718) (lf 983136) (lf 860289795624386718) (lf 860289795624386718)) (lf 128108608643239) (lf 3375481)))) (node (node (node (node (lf 155655) (lf 10470088732) (lf 155655) (lf 155655)) (node (lf 10805813401) (lf 810742498443296812) (lf 10805813401) (lf 10805813401)) (node (lf 15235326147) (lf 954875278705459276) (lf 15235326147) (lf 15235326147)) (lf 62129454243941)) (node (node (lf 1663115) (lf 102263910301754) (lf 1663115) (lf 1663115)) (node (lf 11879620745) (lf 8633895980591412068404) (lf 11879620745) (lf 11879620745)) (node (lf 1495239061920055308) (lf 7674521149379438624776) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2023603)) (node (node (lf 7674638256168252833928) (lf 774702706844860440) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 98964100481076) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 828747003898052630) (lf 1761367) (lf 1761367)) (lf 3490073)) (node (node (lf 7969822190145161576584) (lf 810733701276532764) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653868811560468630) (lf 981886980865081402) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288354633530064926) (lf 909834889216999492) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3391829))) (node (node (node (lf 1204363) (lf 918828887084204043) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 112161729380396) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 1026937271729553492) (lf 117111747289221) (lf 117111747289221)) (lf 1630361895557480490)) (node (node (lf 7527046286980976582794) (lf 15301959780) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827831877675) (lf 117659824472116) (lf 58827831877675) (lf 58827831877675)) (node (lf 647243) (lf 720652908340871180) (lf 647243) (lf 647243)) (lf 16577650871)) (node (node (lf 83417800140907063963435012) (lf 7896044216647034552344) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 125356540198966) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270019068102) (lf 909828290133966874) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227943)) (node (node (lf 8043618172539944263818) (lf 112160655638556) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11584834533905444192282) (lf 117661971955796) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15504007363) (lf 8781623061066245931070) (lf 15504007363) (lf 15504007363)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 918833285130780683) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 8486457131592242069548) (lf 12148056197) (lf 12148056197)) (node (lf 127008023044291) (lf 1035947767908532314) (lf 127008023044291) (lf 127008023044291)) (lf 69826572574823)) (node (node (lf 1433745) (lf 1053959967663112203) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 7896161325630509187124) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 828744804203675660) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3350935)) (node (node (lf 118209782145171) (lf 8412670144302153367576) (lf 118209782145171) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 8634058111277509328950) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769369) (lf 1071957877390688292) (lf 66526963769369) (lf 66526963769369)) (lf 3522871)) (node (node (lf 10537353356) (lf 918820093407363100) (lf 10537353356) (lf 10537353356)) (node (lf 69823216705591) (lf 14362329174) (lf 69823216705591) (lf 69823216705591)) (lf 125909249589412) (lf 3260783))) (node (node (node (lf 9739988966106397196292) (lf 963870384875814966) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 94565516967980) (lf 12282355879) (lf 12282355879)) (node (lf 129206375243971) (lf 1035953267077333092) (lf 129206375243971) (lf 129206375243971)) (lf 131407076245678)) (node (node (lf 2214731785) (lf 8456634379) (lf 2214731785) (lf 2214731785)) (node (lf 96768634421388) (lf 8634058110177997701172) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430134467) (lf 101165136265236) (lf 14430134467) (lf 14430134467)) (lf 3211535)) (node (node (lf 48929945329673) (lf 83571340410904) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091735) (lf 128655343566906) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698561738) (lf 972878685991010346) (lf 14698561738) (lf 14698561738)) (lf 3260743)) (node (node (lf 10671579287) (lf 1026906484464451612) (lf 10671579287) (lf 10671579287)) (node (lf 12819243169) (lf 15301738596) (lf 12819243169) (lf 12819243169)) (lf 135805324288199) (lf 3473785)))) (node (node (node (node (lf 548875) (lf 1026906483658555399) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 100067101294636) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 1035940072937799756) (lf 14161633475) (lf 14161633475)) (lf 1621357445551800420)) (node (node (lf 81000834017446539126980612) (lf 102263037575179) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637717129) (lf 7527109350565335220276) (lf 15637717129) (lf 15637717129)) (node (lf 114912724033677) (lf 828753600028393480) (lf 114912724033677) (lf 114912724033677)) (lf 135255098540210)) (node (node (lf 1812127763) (lf 7822230218754297856024) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 7527109351664846848054) (lf 16040452263) (lf 16040452263)) (node (lf 5839151175) (lf 828753600967917590) (lf 5839151175) (lf 5839151175)) (lf 3277083)) (node (node (lf 85232590831888008332066826) (lf 810733702350274588) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639129) (lf 1035930176393625658) (lf 12416639129) (lf 12416639129)) (node (lf 53332287299617) (lf 1044943977549987910) (lf 53332287299617) (lf 53332287299617)) (lf 3277145))) (node (node (node (lf 1597587) (lf 94564442800139) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 11543511084) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 116556689244244) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407411765419)) (node (node (lf 647185) (lf 15704342539) (lf 647185) (lf 647185)) (node (lf 90068884532267569981440010) (lf 126455917625396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 909391) (lf 792710503452540940) (lf 909391) (lf 909391)) (lf 206716307161176)) (node (node (lf 47832447000599) (lf 117657945423896) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 12214796342) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270018969750) (lf 1071957876719599642) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3162411)) (node (node (lf 18143888236565) (lf 10469769244) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 126458065109076) (lf 102816351084699) (lf 102816351084699)) (lf 8634112179769926238370) (lf 3457381))) (node (node (node (lf 11074117765) (lf 1026919677798285323) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 8043744281021662281772) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 1026940570264436826) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 61030076833839)) (node (node (lf 1302663) (lf 119854821228555) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 8634031088580233429044) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912791199888) (lf 828750301761896460) (lf 114912791199888) (lf 114912791199888)) (lf 3178761)) (node (node (lf 7896026202252887867526) (lf 954846691940007960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1387137825643986964) (lf 100063075106870) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691900407449987481624) (lf 855785095410728998) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3277119)) (node (node (lf 2214846487) (lf 8412670146501176623132) (lf 2214846487) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 128657491050586) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 61029942616103) (lf 3408241))) (node (node (node (lf 1188963496839159814) (lf 1053942375476805639) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 8486322024707295297670) (lf 1026915280557473836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1053968764695822438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856716849)) (node (node (lf 5436088337) (lf 6862891440528599253016) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 1035926877187604532) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 792723697592205332) (lf 1744981) (lf 1744981)) (lf 3326223)) (node (node (lf 101715631349911) (lf 7527046286976412385308) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642841255) (lf 7822338323837052616762) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 891813893100847152) (lf 120410617757850) (lf 120410617757850)) (lf 3195211)) (node (node (lf 18143888220177) (lf 1035913684658733084) (lf 18143888220177) (lf 18143888220177)) (node (lf 1515697) (lf 15435956326) (lf 1515697) (lf 1515697)) (lf 127008828350631) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769960259595) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 102266124582956) (lf 11208532131) (lf 11208532131)) (node (lf 11953868503918561476612) (lf 963886876006727764) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15638257893)) (node (node (lf 112711552868493) (lf 14228185172) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637880969) (lf 8412553066105004310580) (lf 15637880969) (lf 15637880969)) (node (lf 112713499443340) (lf 936849886690279432) (lf 112713499443340) (lf 112713499443340)) (lf 8121147479)) (node (node (lf 12013756563) (lf 8486313005409049673752) (lf 12013756563) (lf 12013756563)) (node (lf 1369121227842879504) (lf 8633913996089433210934) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 65426780905495) (lf 936849887629803542) (lf 65426780905495) (lf 65426780905495)) (lf 3211553)) (node (node (lf 120407194837147) (lf 102265050841116) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622745) (lf 117661435084876) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 1044946176573243466) (lf 7181475939) (lf 7181475939)) (lf 3162463))) (node (node (node (lf 872488965) (lf 94565516541963) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 11543642156) (lf 11611185315) (lf 11611185315)) (node (lf 1026937276964839556) (lf 981902374564741206) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 130857655943338)) (node (node (lf 385031) (lf 1138808) (lf 385031) (lf 385031)) (node (lf 129205167038635) (lf 12080627764) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 891789696731086860) (lf 13893198023) (lf 13893198023)) (lf 3162371)) (node (node (lf 84023517546408279781031942) (lf 126454038577176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 8633995060882726027318) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 1044936279357980704) (lf 66526426882133) (lf 66526426882133)) (lf 3309867)) (node (node (lf 18143888187405) (lf 10469900316) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816283967642) (lf 14228111444) (lf 102816283967642) (lf 102816283967642)) (lf 1603338648727339044) (lf 3457383))) (node (node (node (lf 188423) (lf 98964502642699) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 963864886713696300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979623499) (lf 119855224127578) (lf 58829979623499) (lf 58829979623499)) (lf 110621361578709332299202606)) (node (node (lf 1695903) (lf 8456503307) (lf 1695903) (lf 1695903)) (node (lf 3288702989) (lf 8043744285419708792884) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 855785093665898508) (lf 5839167571) (lf 5839167571)) (lf 3293449)) (node (node (lf 18143619768341) (lf 8486466127796380549144) (lf 18143619768341) (lf 18143619768341)) (node (lf 12349513892) (lf 100064014762038) (lf 12349513892) (lf 12349513892)) (node (lf 119311374647448) (lf 936849888703545382) (lf 119311374647448) (lf 119311374647448)) (lf 3178821)) (node (node (lf 4228112411) (lf 954848890963263516) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 15301640288) (lf 12819292335) (lf 12819292335)) (lf 108203214782563847118798918) (lf 3359091))) (node (node (node (lf 1138699) (lf 100064014286859) (lf 1138699) (lf 1138699)) (node (lf 15637733541) (lf 1053936879261270060) (lf 15637733541) (lf 15637733541)) (node (lf 1679437) (lf 128650914431082) (lf 1679437) (lf 1679437)) (lf 1657386792259289136)) (node (node (lf 11879456909) (lf 8486204919017992585240) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 98964503003188) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 111063023042580) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277077)) (node (node (lf 119309428007063) (lf 774704905331245084) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802505322663) (lf 918836586081779770) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510272543) (lf 1044936280431722544) (lf 6510272543) (lf 6510272543)) (lf 3375437)) (node (node (lf 10625473221738958618640) (lf 6862999537914772619308) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1597507) (lf 15704457322) (lf 1597507) (lf 1597507)) (lf 135805189808295) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 774704907143184412) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 810742497369554988) (lf 10805829789) (lf 10805829789)) (node (lf 13356277955) (lf 954875277631717452) (lf 13356277955) (lf 13356277955)) (lf 9076870068535266164902)) (node (node (lf 1155211) (lf 963872580610506763) (lf 1155211) (lf 1155211)) (node (lf 15637880999) (lf 100067638165556) (lf 15637880999) (lf 15637880999)) (node (lf 1495239061920104516) (lf 101164196724744) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1666396739890462770)) (node (node (lf 11879587985) (lf 6641602569237720039448) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 1035926878395613236) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708356) (lf 936859778536783892) (lf 118761551708356) (lf 118761551708356)) (lf 3277079)) (node (node (lf 972865490711134344) (lf 7527082315773431414812) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9076653869361651925142) (lf 954865383100809274) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153246644708950046) (lf 972881985465417790) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3260753))) (node (node (node (lf 1204359) (lf 11543830572) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 837764096207568940) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 1035944469373648980) (lf 125907840311491) (lf 125907840311491)) (lf 1630363545429098570)) (node (node (lf 6346382602072256233604) (lf 786439) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936280432230536) (lf 837768495193604148) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 663631) (lf 8781695088973470040072) (lf 663631) (lf 663631)) (lf 7986798679)) (node (node (lf 46731190542357) (lf 100065759117336) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 117659958689846) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415255) (lf 828755800259641370) (lf 135804250415255) (lf 135804250415255)) (lf 3227941)) (node (node (lf 120409073868947) (lf 837755300114546716) (lf 120409073868947) (lf 120409073868947)) (node (lf 3959775259) (lf 13691125836) (lf 3959775259) (lf 3959775259)) (node (lf 15369789635) (lf 1044953873154637912) (lf 15369789635) (lf 15369789635)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 12080021515) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 7896161321232462676012) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504854511622) (lf 1035945570495938646) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 69826572574827)) (node (node (lf 1187979) (lf 112158239719435) (lf 1187979) (lf 1187979)) (node (lf 8633913991695816810634) (lf 8486421107193269551156) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192781) (lf 1071933684510261260) (lf 62128917192781) (lf 62128917192781)) (lf 3260675)) (node (node (lf 118209782161559) (lf 7822338305145354944536) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 954863185017077814) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 936849888569327652) (lf 66526963769429) (lf 66526963769429)) (lf 3326257)) (node (node (lf 87971467575436) (lf 8412634117704157593628) (lf 87971467575436) (lf 87971467575436)) (node (lf 434205) (lf 128657222615126) (lf 434205) (lf 434205)) (lf 127558718603460) (lf 3441003))) (node (node (node (lf 1368199) (lf 12214255627) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 981879285223211052) (lf 11745419427) (lf 11745419427)) (node (lf 120410416455883) (lf 128650377511008) (lf 120410416455883) (lf 120410416455883)) (lf 131407344877742)) (node (node (lf 2214731789) (lf 128650914381835) (lf 2214731789) (lf 2214731789)) (node (lf 96768634470564) (lf 963869284760207412) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916739) (lf 1044936278015803404) (lf 14295916739) (lf 14295916739)) (lf 3260685)) (node (node (lf 48929945346057) (lf 83570400690200) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957927) (lf 12483035194) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107521051) (lf 891813892698193962) (lf 6107521051) (lf 6107521051)) (lf 3162439)) (node (node (lf 10805829787) (lf 1026906483659112476) (lf 10805829787) (lf 10805829787)) (node (lf 12819308721) (lf 1032288) (lf 12819308721) (lf 12819308721)) (lf 135805726957799) (lf 3408249)))) (node (node (node (node (lf 548871) (lf 10469212171) (lf 548871) (lf 548871)) (node (lf 10805813393) (lf 810742498980167724) (lf 10805813393) (lf 10805813393)) (node (lf 13624729795) (lf 8634058123372137234508) (lf 13624729795) (lf 13624729795)) (lf 66527500755045)) (node (node (lf 1155085) (lf 1026922976333217803) (lf 1155085) (lf 1155085)) (node (lf 15637815461) (lf 819754095744565300) (lf 15637815461) (lf 15637815461)) (node (lf 114912724082885) (lf 828747002958528520) (lf 114912724082885) (lf 114912724082885)) (lf 1859795)) (node (node (lf 1204243) (lf 6862999526919656341528) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 98964503134260) (lf 12819226795) (lf 12819226795)) (node (lf 5973401671) (lf 828750302432985110) (lf 5973401671) (lf 5973401671)) (lf 3162395)) (node (node (lf 972878685320454280) (lf 8412526031313100505116) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416639157) (lf 1026922976333529146) (lf 12416639157) (lf 12416639157)) (node (lf 6510288977) (lf 936856486981271620) (lf 6510288977) (lf 6510288977)) (lf 3490133))) (node (node (node (lf 1335435) (lf 954857684640038923) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 116559775957036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 1035944470984310868) (lf 125907840311429) (lf 125907840311429)) (lf 13355938164155175485482)) (node (node (lf 139275) (lf 15436144742) (lf 139275) (lf 139275)) (node (lf 58827831894059) (lf 119858847760436) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 738667307118788620) (lf 7449731147) (lf 7449731147)) (lf 135805122822326)) (node (node (lf 83418980732527781374738436) (lf 837753101091291160) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686289) (lf 126456051843126) (lf 11879686289) (lf 11879686289)) (node (lf 972895731106496662) (lf 936849887898239002) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260711)) (node (node (lf 8043618171440365453450) (lf 116558702215196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 119860995244116) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007331) (lf 8781623070961850581072) (lf 15504007331) (lf 15504007331)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 954862082686615563) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 954857686519414828) (lf 15369412773) (lf 15369412773)) (node (lf 127008023109831) (lf 119854284406874) (lf 127008023109831) (lf 127008023109831)) (lf 62129856897071)) (node (node (lf 1695889) (lf 117656200593419) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 954862083492184116) (lf 3288703019) (lf 3288703019)) (node (lf 12396716473473078771728) (lf 6272586616372495335436) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3482023)) (node (node (lf 118209782210711) (lf 8486457120597125791768) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 981884781841825846) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438565912) (lf 8781623046772594769956) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3391803)) (node (node (lf 10738704524) (lf 918820094346887196) (lf 10738704524) (lf 10738704524)) (node (lf 69823216672815) (lf 14630518874) (lf 69823216672815) (lf 69823216672815)) (lf 127558718357668) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 981884780365135879) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 94566053838892) (lf 15503581351) (lf 15503581351)) (node (lf 129207314784459) (lf 1053967665184194660) (lf 129207314784459) (lf 129207314784459)) (lf 1076488969238724782)) (node (node (lf 3288473609) (lf 8456699915) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 981883682330198068) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 936831191234035732) (lf 14430134419) (lf 14430134419)) (lf 3244303)) (node (node (lf 48930482233353) (lf 6641602571436743295004) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107859607) (lf 12483166266) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698561690) (lf 1044936280029069354) (lf 14698561690) (lf 14698561690)) (lf 3293511)) (node (node (lf 12819095707) (lf 1026906485001322524) (lf 12819095707) (lf 12819095707)) (node (lf 1564849) (lf 15301804132) (lf 1564849) (lf 1564849)) (lf 128108608413863) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 1026906483658555403) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 8043600165833586163756) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 8043744303011894837332) (lf 15235375299) (lf 15235375299)) (lf 1621361843598311524)) (node (node (lf 81000834017453136398098442) (lf 102263910547514) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416589961) (lf 7822257255745224917044) (lf 12416589961) (lf 12416589961)) (node (lf 114362968260804) (lf 828755799051681800) (lf 114362968260804) (lf 114362968260804)) (lf 2023543)) (node (node (lf 10403111059) (lf 7896017195049270280216) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 7822257256844736544822) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 828755799991205910) (lf 47834326425623) (lf 47834326425623)) (lf 3293467)) (node (node (lf 85232590957989897410068490) (lf 810733702887145500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639129) (lf 1053944574903140410) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401054597152) (lf 1071965575314260038) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342681))) (node (node (node (lf 1597603) (lf 1026915282100977708) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 125355869110316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026932878448541828) (lf 8412697199984778100822) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 129207851638955)) (node (node (lf 253963) (lf 1106032) (lf 253963) (lf 253963)) (node (lf 129204361732267) (lf 128654940913716) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 101164465160204) (lf 14027448523) (lf 14027448523)) (lf 206716307046488)) (node (node (lf 84022336846697872777953286) (lf 119856968712216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 12214845494) (lf 3557187619) (lf 3557187619)) (node (lf 1108003719927611542) (lf 828753601639006240) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195179)) (node (node (lf 18143888236557) (lf 125354795368476) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 128657088397396) (lf 104466155454634) (lf 104466155454634)) (lf 1876069) (lf 3506533))) (node (node (node (lf 13221601413) (lf 1053941275965161483) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 8412679162496524402732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575865442438) (lf 1035947768579670106) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 69826438291503)) (node (node (lf 1433735) (lf 125351037239307) (lf 1433735) (lf 1433735)) (node (lf 3020251149) (lf 954862084565925940) (lf 3020251149) (lf 3020251149)) (node (lf 14027440272) (lf 828753600296828940) (lf 14027440272) (lf 14027440272)) (lf 3211529)) (node (node (lf 7896026205551489900678) (lf 954846692342661144) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101167217918116) (lf 100064014630966) (lf 101167217918116) (lf 101167217918116)) (node (lf 119311441764505) (lf 882806693175001126) (lf 119311441764505) (lf 119311441764505)) (lf 3309887)) (node (node (lf 4228128799) (lf 8486457122796149047324) (lf 4228128799) (lf 4228128799)) (node (lf 12819325111) (lf 14630649946) (lf 12819325111) (lf 12819325111)) (lf 57731273252903) (lf 3441009))) (node (node (node (lf 10268778629) (lf 1053942375476805643) (lf 10268778629) (lf 10268778629)) (node (lf 11879637157) (lf 1026915281094344748) (lf 11879637157) (lf 11879637157)) (node (lf 8634004080183119200394) (lf 126451891175526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129454063665)) (node (node (lf 5436219409) (lf 85772107743256) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 1053941275965521972) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 101166210138132) (lf 46734814781461) (lf 46734814781461)) (lf 3178773)) (node (node (lf 119307817394327) (lf 7822194192156302082076) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642841239) (lf 8043699252721969889338) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510305367) (lf 909828291610361904) (lf 6510305367) (lf 6510305367)) (lf 3244363)) (node (node (lf 53328528777241) (lf 1053928083168247836) (lf 53328528777241) (lf 53328528777241)) (node (lf 1515681) (lf 15436021862) (lf 1515681) (lf 1515681)) (lf 135805726941383) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 85770362912775) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 7527109346167288709164) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512599404548) (lf 963886876946251860) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15638249700)) (node (node (lf 95118293049477) (lf 14228217940) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099600830600) (lf 8486340042399976734772) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362968211596) (lf 972878683709308936) (lf 114362968211596) (lf 114362968211596)) (lf 8121147447)) (node (node (lf 14161240211) (lf 8633886957998994522136) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 837769593765707830) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748167) (lf 972878684648833046) (lf 119311441748167) (lf 119311441748167)) (lf 3244321)) (node (node (lf 102814874558611) (lf 7527109337371195686940) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515673) (lf 119860458373196) (lf 1515673) (lf 1515673)) (node (lf 7181492323) (lf 1071967774337515594) (lf 7181492323) (lf 7181492323)) (lf 3244383))) (node (node (node (lf 1409359877) (lf 94566053412875) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 11543707692) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 1035945568885276758) (lf 1630279) (lf 1630279)) (lf 129207784521898)) (node (node (lf 385055) (lf 1106046) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 7822338320538517733428) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 909804095509004300) (lf 16040714443) (lf 16040714443)) (lf 3187075)) (node (node (lf 100615582834835) (lf 128653061865496) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 918834387998048310) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603545) (lf 1071957877122252832) (lf 48934106603545) (lf 48934106603545)) (lf 3178801)) (node (node (lf 2214830101) (lf 10469965852) (lf 2214830101) (lf 2214830101)) (node (lf 483381) (lf 119861129461846) (lf 483381) (lf 483381)) (lf 1603336999258325028) (lf 3309929))) (node (node (node (lf 319495) (lf 837769590141796359) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 981879283209945132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 1035953265466703968) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 110621361574202983892762670)) (node (node (lf 1695919) (lf 1053967664244621323) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 8412679166894570913844) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 882806691430170636) (lf 6107603027) (lf 6107603027)) (lf 3326217)) (node (node (lf 13745439023113) (lf 963853891597418520) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 112162668904506) (lf 1499191) (lf 1499191)) (node (lf 14564376728) (lf 972878685722574886) (lf 14564376728) (lf 14564376728)) (lf 3195205)) (node (node (lf 253979) (lf 954848891365916700) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 15435874400) (lf 12819292319) (lf 12819292319)) (lf 108203214782563847118798886) (lf 3391859))) (node (node (node (lf 106507) (lf 12483354682) (lf 106507) (lf 106507)) (node (lf 12416589991) (lf 94566053969964) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921925) (lf 128651317149802) (lf 44535388921925) (lf 44535388921925)) (lf 974947)) (node (node (lf 14026940557) (lf 8633778871607937433624) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 8486529193584326639668) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 114361557975060) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326229)) (node (node (lf 101715631349897) (lf 774704905868115996) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802505322647) (lf 918836587021303866) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523620431) (lf 1071957878195994672) (lf 8523620431) (lf 8523620431)) (lf 3391821)) (node (node (lf 87046200935750735069642768) (lf 98967589650476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 15704506474) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266394310) (lf 1105931))))) (node (node (node (node (node (lf 286725) (lf 810733698323546123) (lf 286725) (lf 286725)) (node (lf 10805829785) (lf 8412526040109193527340) (lf 10805829785) (lf 10805829785)) (node (lf 13624713411) (lf 8486457149184428113996) (lf 13624713411) (lf 13624713411)) (lf 9076870067985174806694)) (node (node (lf 1269899) (lf 981886979388424203) (lf 1269899) (lf 1269899)) (node (lf 15637733513) (lf 7527091336166825705524) (lf 15637733513) (lf 15637733513)) (node (lf 1495239061920104460) (lf 936823494652624904) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023651)) (node (node (lf 14027071633) (lf 94568200896536) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 1035926878798266420) (lf 12819243183) (lf 12819243183)) (node (lf 14295908548) (lf 972891874627551252) (lf 14295908548) (lf 14295908548)) (lf 3293463)) (node (node (lf 972878685320454294) (lf 7822230220953321111580) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9076626847213796245654) (lf 981886979791339578) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913288357932333383710) (lf 1044939579503476798) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3293521))) (node (node (node (lf 1335431) (lf 11543085067) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 837764096744439852) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 116555749523540) (lf 125908377182403) (lf 125908377182403)) (lf 1630363545429098538)) (node (node (lf 7526974222789667537028) (lf 1106016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044936280432214152) (lf 112162266251316) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7449747535) (lf 675616911396077580) (lf 7449747535) (lf 7449747535)) (lf 16577781975)) (node (node (lf 46732801155093) (lf 102264782405656) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450159) (lf 119858981978166) (lf 1450159) (lf 1450159)) (node (lf 118211661586583) (lf 828759098794573850) (lf 118211661586583) (lf 118211661586583)) (lf 3162407)) (node (node (lf 6862900449933387776138) (lf 837755300651417628) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576115755) (lf 13691191372) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 1071975470918910040) (lf 15369789603) (lf 15369789603)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 12080734260) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 8043735273822407524396) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 117656200806486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929871)) (node (node (lf 1187975) (lf 112158642372619) (lf 1187975) (lf 1187975)) (node (lf 8633913991695749628042) (lf 918833287546896436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396644407632502292496) (lf 6051207673089068548108) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3285391)) (node (node (lf 100615985488019) (lf 918817893310365720) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 963870382258569270) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 972878685588357156) (lf 53332287332377) (lf 53332287332377)) (lf 3391797)) (node (node (lf 10738704538) (lf 8486421093999130017820) (lf 10738704538) (lf 10738704538)) (node (lf 368669) (lf 14362214486) (lf 368669) (lf 368669)) (lf 127558718603428) (lf 3457387))) (node (node (node (lf 1630343) (lf 12214951990) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 1026915279752134700) (lf 12282290339) (lf 12282290339)) (node (lf 129206509478091) (lf 8456634464) (lf 129206509478091) (lf 129206509478091)) (lf 1076488969238724782)) (node (node (lf 3288473613) (lf 128651317035019) (lf 3288473613) (lf 3288473613)) (node (lf 96768634470540) (lf 981883681256456244) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 1071957875780075532) (lf 14295916691) (lf 14295916691)) (lf 3326221)) (node (node (lf 18143619751945) (lf 83571340214296) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957911) (lf 125356808634426) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558295504352788506) (lf 909828291207708714) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211591)) (node (node (lf 10805829783) (lf 85769960816668) (lf 10805829783) (lf 10805829783)) (node (lf 12819308705) (lf 126459138850916) (lf 12819308705) (lf 12819308705)) (lf 131407277777095) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 918820090991050759) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 810742499382820908) (lf 10805780625) (lf 10805780625)) (node (lf 14161600707) (lf 981896876469731404) (lf 14161600707) (lf 14161600707)) (lf 66528037642343)) (node (node (lf 80999653353768227677749252) (lf 1053944574500093963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 819754096684089396) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082829) (lf 828750301493461000) (lf 114912724082829) (lf 114912724082829)) (lf 1859763)) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 98964503199796) (lf 16040452267) (lf 16040452267)) (node (lf 5973401623) (lf 7674566193072293806102) (lf 5973401623) (lf 5973401623)) (lf 3195163)) (node (node (lf 1269787) (lf 8486313007608072929308) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 102262098362426) (lf 12416639157) (lf 12416639157)) (node (lf 6510288929) (lf 972885284000301124) (lf 6510288929) (lf 6510288929)) (lf 3178841))) (node (node (node (lf 1597579) (lf 981879282806915079) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 117659287601196) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1053958869493825620) (lf 125908377182341) (lf 125908377182341)) (lf 131407411962059)) (node (node (lf 253969) (lf 15435874315) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 12080382004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 647239) (lf 747674506507747340) (lf 647239) (lf 647239)) (lf 1693419988264484952)) (node (node (lf 1237015) (lf 112160387203096) (lf 1237015) (lf 1237015)) (node (lf 1450129) (lf 128655075131446) (lf 1450129) (lf 1450129)) (node (lf 1108004270019068054) (lf 972878684917268506) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3309863)) (node (node (lf 8043618172539877081226) (lf 117658213859356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 14227865684) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772442819) (lf 8781695132953935151192) (lf 15772442819) (lf 15772442819)) (lf 3391845))) (node (node (node (lf 11074084997) (lf 963869282075574283) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 954857687056285740) (lf 15369281669) (lf 15369281669)) (node (lf 963883583311200390) (lf 119854821277786) (lf 963883583311200390) (lf 963883583311200390)) (lf 69826572574767)) (node (node (lf 1433739) (lf 1053962168632688730) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 8412670159695316156468) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027440332) (lf 828747003226963980) (lf 14027440332) (lf 14027440332)) (lf 3514795)) (node (node (lf 6715326495144419672198) (lf 8634031073187070640152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187621) (lf 981884782781349942) (lf 3557187621) (lf 3557187621)) (node (lf 12691900403601495457816) (lf 828755801064947750) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3162431)) (node (node (lf 1302559) (lf 7896161312436369653788) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 125358956118106) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1892455) (lf 3309935))) (node (node (node (lf 1188959098322862084) (lf 1026920777309929483) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503646887) (lf 94566456492076) (lf 15503646887) (lf 15503646887)) (node (lf 129207314800843) (lf 125352782200932) (lf 129207314800843) (lf 129207314800843)) (lf 62129856913489)) (node (node (lf 5435957257) (lf 6346382606463792283672) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 981883683269722164) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 101165807435796) (lf 14698569923) (lf 14698569923)) (lf 3260687)) (node (node (lf 10330573015638421454868) (lf 6862963500321660567580) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 135802102669479) (lf 12483231802) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698496154) (lf 1071957877793341482) (lf 14698496154) (lf 14698496154)) (lf 3342663)) (node (node (lf 12819095703) (lf 1026906485403975708) (lf 12819095703) (lf 12819095703)) (node (lf 1564833) (lf 15301853284) (lf 1564833) (lf 1564833)) (lf 131407143526599) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 1053928081825431559) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 819749697698054188) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 963886874932985940) (lf 1613893) (lf 1613893)) (lf 1621361844068098150)) (node (node (lf 95118293082253) (lf 13690830855) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637881009) (lf 7896044232040197341236) (lf 15637881009) (lf 15637881009)) (node (lf 936861435992506508) (lf 855785093397463048) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523817079)) (node (node (lf 12013723795) (lf 8043591147639215128600) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 837769592691966006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7986667591) (lf 828759098526138390) (lf 7986667591) (lf 7986667591)) (lf 3326235)) (node (node (lf 87421711769747) (lf 810733703289798684) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515701) (lf 102263038017594) (lf 1515701) (lf 1515701)) (node (lf 1859683) (lf 936859785516154954) (lf 1859683) (lf 1859683)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 1026915279751708683) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 126455380754476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276495052932) (lf 8486484176279750525014) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 130857656139978)) (node (node (lf 385035) (lf 1138800) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 12080513076) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 855760899175251980) (lf 14027448519) (lf 14027448519)) (lf 8523735103)) (node (node (lf 84023517438318590189256710) (lf 10201333784) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 7822338321638029361206) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 855785095008075808) (lf 1777753) (lf 1777753)) (lf 3244331)) (node (node (lf 2214830107) (lf 126454307012636) (lf 2214830107) (lf 2214830107)) (node (lf 104466155454618) (lf 14227996756) (lf 104466155454618) (lf 104466155454618)) (lf 57731139018789) (lf 3359079))) (node (node (node (lf 13221798021) (lf 98963563118603) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 8634040091381441675308) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1035947769519194202) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 110620845065368920025317422)) (node (node (lf 1695879) (lf 128649974775819) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 954862085102796852) (lf 3288703013) (lf 3288703013)) (node (lf 14027423888) (lf 828755799320117260) (lf 14027423888) (lf 14027423888)) (lf 3227913)) (node (node (lf 7896026205551422750854) (lf 8043744270026546003992) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12349513906) (lf 1035927978309894198) (lf 12349513906) (lf 12349513906)) (node (lf 14564376788) (lf 891813892429758502) (lf 14564376788) (lf 14564376788)) (lf 3326271)) (node (node (lf 270367) (lf 8634031075386093895708) (lf 270367) (lf 270367)) (node (lf 12819325103) (lf 14630715482) (lf 12819325103) (lf 12819325103)) (lf 65428391780423) (lf 3457393))) (node (node (node (lf 10268844169) (lf 100063611633675) (lf 10268844169) (lf 10268844169)) (node (lf 12416508069) (lf 1026915281496997932) (lf 12416508069) (lf 12416508069)) (node (lf 8634058123378647646346) (lf 126452293828710) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1657386792662138960)) (node (node (lf 9731940489) (lf 7526974227183351070744) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 98963563479092) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 101166478606356) (lf 48933972254741) (lf 48933972254741)) (lf 3195157)) (node (node (lf 101715094462601) (lf 8412490002516081475612) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 8486421110491804434490) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523620443) (lf 936849889374634032) (lf 8523620443) (lf 8523620443)) (lf 3260747)) (node (node (lf 53328528777233) (lf 85770363600924) (lf 53328528777233) (lf 53328528777233)) (node (lf 1450145) (lf 15436071014) (lf 1450145) (lf 1450145)) (lf 135805726941351) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 85770362912779) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 837764095133827116) (lf 12013838499) (lf 12013838499)) (node (lf 11953940565910645915652) (lf 981901273442500692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1925227)) (node (node (lf 112710479093893) (lf 14362001415) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936280432230564) (lf 8633913994989921583156) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1695823) (lf 1044936277747367944) (lf 1695823) (lf 1695823)) (lf 8523800679)) (node (node (lf 945853788618670227) (lf 810731503327019032) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11216124826914795126800) (lf 837769594705231926) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748119) (lf 1044936278686892054) (lf 119311441748119) (lf 119311441748119)) (lf 3277089)) (node (node (lf 120407060603027) (lf 837755299040804892) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 13690994764) (lf 1531963) (lf 1531963)) (node (lf 7181459491) (lf 972891881070067792) (lf 7181459491) (lf 7181459491)) (lf 3277151))) (node (node (node (lf 2483101701) (lf 94566456066059) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 11543756844) (lf 15369281699) (lf 15369281699)) (node (lf 12027664488512300269574) (lf 117655261151318) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1071985919098699946)) (node (node (lf 647199) (lf 1026932871938015243) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 8043699249423435006004) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 936825693675880460) (lf 16040714439) (lf 16040714439)) (lf 3219847)) (node (node (lf 118207768879251) (lf 10201464856) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 954863183003811894) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 828753601907441700) (lf 66526963769431) (lf 66526963769431)) (lf 3211569)) (node (node (lf 2214830093) (lf 10470015004) (lf 2214830093) (lf 2214830093)) (node (lf 483373) (lf 14362083414) (lf 483373) (lf 483373)) (lf 1603338648727093284) (lf 3342697))) (node (node (node (lf 581639) (lf 837769590141796363) (lf 581639) (lf 581639)) (node (lf 10847144912192639614982) (lf 8412697176895033917484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 125351842578528) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411994831)) (node (node (lf 7600842271574581133446) (lf 125351842578443) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 8634040095779488186420) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 909828289194442764) (lf 6107619411) (lf 6107619411)) (lf 3178765)) (node (node (lf 48929945346069) (lf 981868288093667352) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 116560715481146) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564360344) (lf 1044936279760633894) (lf 14564360344) (lf 14564360344)) (lf 3227973)) (node (node (lf 4228112407) (lf 963856088607408156) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 15704342624) (lf 105015911309487) (lf 105015911309487)) (lf 131407277777123) (lf 3506547))) (node (node (node (lf 221195) (lf 12483387450) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 94566456623148) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921869) (lf 8456700016) (lf 44535388921869) (lf 44535388921869)) (lf 974931)) (node (node (lf 10805715081) (lf 702645112269930520) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 1026919678603984948) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 118759604551700) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162391)) (node (node (lf 119307817394313) (lf 774704906270769180) (lf 119307817394313) (lf 119307817394313)) (node (lf 135801968320663) (lf 7896161328929044070458) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620383) (lf 8781623053369664536624) (lf 8523620383) (lf 8523620383)) (lf 3178833)) (node (node (lf 10625756950164884652048) (lf 7527082324569524437036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 983152) (lf 5033730115) (lf 5033730115)) (lf 9076870068535266394278) (lf 10201653272))))))
set_option maxRecDepth 524288 in
private def p30546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3882713c02500661142389c07f0e25115e03384568eab041c26a47518e061d42389c1950e260aca39cc4e90ae11c4e39c87128e5f1e843aa472b85fa01740ed8e9b0e56389a38ac7150e5d0f4e17e81db0752389c1e9872b8e561f843a84a538af2294a3bcc7590ef11c363f8870c9c93389c1558e489dcb01f407382d9008a023a771c06503ce0db40a74ee183ce037a76fc03508713b7609e811e9db701446e84e23861e19b2061c0c30ce6388a12ec05d04b93b6607f807980c201e2377c6ef01853b5e02e835f1ca53b560848ed3896e037a768c32701bd1bee3e686fa9d9f19cc2644ecd8eca1b4a365c05901061b2c7584ecb8e1e1d9a3dcc7dd0f713b2656982009d4710047514e539ca6030a763c2f71c4d3b160848ec09d871d9c3b9c7f30ee53b06044830301bd1ba602c80c30dd21fc4369806f000e38aa72ac1050421162e35b858a8ed3030c72a81368ddb030c37486ed0fe21f84369876900da002421f4eb981861ba437687f10fc21b4c3b48eb9087d3afe1bc83e288f3022c23c4b7d96f22df43288b769d7b019418280de9d7739cc1004eb783b601fc75b4eb9801201ba71ec35f1c793ade089835f1cdd3ad601d80929d6703b425486c29d63128402c840108813abe02c84409d5b03b425785d50d853aae3bf84c89c5f38bc06146f38de6030a754c6b707a53a9e06186e90fe21b4c0374ea580b2058409b4ea38c42118a750c5911bb53a7e36b87828d8701643614e8182c23a0274ec6e90185388e71183209c5738ac12e47dd8fea1f743424e9580b23a5274dc3a9079d3a6636b87409d2f03ac039c05900e53a5601f806a9d27058407582f11c793a4602c87d69d1f0164020806c9d1b16442664e3d80b2398c3d0872f04b600540038e3c9cc7016436d87071cc5394e72982608ea71f343a9473b8f421cea744c1db00fe3a223afc7e10ebd3a2e10e82e68edf1d643b74e89879e06443aa87158f421c52375c6eb01851b1e1d480c30d8e06426edc0c3099a376c3744e879ce607ea742c05901c6023c0368e838dae1b8a157c081055d1d363fa874c9d03016407581d303f604d4569c7030e391ce63e6873893af1e243ac86e6929f082c0e346c98d921e2248ec94f123a2b4c0928990929f253c091812713ad253e4a7812911f9386e26e85491c351b3e367878c9bf71a5c35847998fea1e623f3c7e90fcd1bc637880c28f171fd43c547338e6637ec18d4e7f83da0f8a73ec60d1b8d39ee25c80de93e703dc4f94e7980c607bc1b5814e9cef1fc43994e758fc21caa739c71d0daf1f8436b4e7182c207ea737c05b0186395409d4e358e6a397418e46e18fe61b823d6c5bb0d0a38d43d64e678fe61cd2729ce530e55393e02e8e6693e7021402680a48e4f19144f946cb8ede1b2606186cb0de51af6393872f0d7a1b24369876d1c9d39b637680c28d87030c37486ed0d7a1b0c36987691c9f393c0374e6b8fc21da2734c72f0f421db2733c21904b939962008519088d398e035800502690c7e18f80c29cc3023c18d8e5f8dc239763f9873e9cb7022c72cc4b501bd395e72a80c29ca3394406147038fc21c0a72ac7031ca71f843764e518dde37cc09a431f8de20c7c3a1c6c90e85393e00484408dff1fc437f4e4d80b600fc07581610faf01ac06187d70da5392e3e687129c9337f418d4e399c721c9a723c1d9026939163f887268e1f1fcc38747658fe21d92721c0c30d8f1c3c3f986ea8d7f064c38787130d7e1b1c37587770186003422e4e418e3207f271fc0f11c7d38be71786f09c7f07ec06187d70e3106ae04381aa8e0b1c143e6872c9c7b04d40358e3b8dfe38e63f886d29c6f1c6c37bc7f30ded38d63fc87da9c6703c47124e29811238a2718c04d02e201e2717c25b1c5b1b2439747c38fea1f0a715c72f01861b243784e29861a0b120d7c087035d389e10c825a835f04540d74e258636030c711c73d0faf1fc437446cd8d9a1f5a710c0f700f136f634b86b91b7a1aba70fc24d1c01370604381ae8e971a5c6e046d18da21d2a112c225044e1a4a70ec25706c1386e27d8e198f1a1acc367c6cf0fd9385e0a283868e8f1fd43a34e1586720d5a709c6970d651d263fc8748841308240e34e1189c215542814e0f86760d5a706c11d02361a4a385c6cf0e151e5e3cb87f90fc5382e115830f0585026610680990391382618682c09c0f0c2c16144d788da1252267c4cf019a135a702c01f006610ca701c3b70776022410e830d058514ce20685329c030e5c1aa4dff863a37f63938dfb8fe21cf23a7c7f10e9d37e606680db042137de03384510d4e113a6fac76b1be71f343824df188a237be2f085eb0d2537b619d83549bd7034406b80369bd3087c11086929bcf019c25d844e9bcb1a1c346852e9bc703fc0f381710421378607f8ddf80c205fc03c479b8fe21e6a6eec4c70eca376e3f8877e9bb30c243354533811612ec239452d8a661a242964dcf8116101c6e74dd7896e3756033840508a1374e25b84d49ba3018408180789b9f123425a84729b9b12dc2274dcb8d3a152c3594dc984460b026e3c6b10b7637163f287af8fea1eba6e1c5f91b6137063588dbf8d7236f63f187f78ff21fda6ddc69b0a861aca6dcc11d035136de6db8c270a7630fa6dbc53f0a8a306a6dac69d0d6536ce27284e7006d36c6111830b04e5) (ReplayFast.packedGroup 6 0x3fae32286b88f8b1034228443b8f621f12218c431004610ea7f4c48f099d3f9e02a8491080e10ca7f2c4e30a053f8e3f28e129fc30cec1dd4fdf8f161ebc2dc868109f13f7626d878b09f13f6e27185069fb30e641ad4fd78342072a7eac4290a0d3f4e0a28fd18d5614d27e7c6ab07091dee3bd86289f9b09341ad4fcb89c2140a7e4c4290b953f1e355814507093f1615d83ba8c5319143144fc38b4618da3e0c46d0ad51dee3e0877a9f8305142aa852e9f7f06842b64fbd8b4e00da3f3c75d0f011e9e3f286b28f4b1e943d3878b0fce13ec33f86b29f77169c2d280369f73151427c8417039a12740f884c30b293ede271856a9f6b020c04086289f670aec31c4fb18b46171a7d7c2bb07693eb610e82c29f57020c03e84869f53020c0408fa29f4f0e5c1ad4fa58fce1f12243c4c5090d3e8e2cd862a9f430cdc1e583aa9f3f13742b34e7f861a0ec473f4f9d80ba1db47358e2d1cda004412e4f9b810a03e406f4f99880a113a3dcc7b90bb93e5e02a80a69f2b1b843b34f9388023e462208f8f9d9a01ba7c6c05b0a321fa46fa813a9f1706ec0474f8985e60f3a7c3c0411f0b03b40374f838b5218da7c0c2f31eff1bc439783ce9efb01042208f7b9d9a01b27bcc04d014d3b9e08a8ee69eef13a42b54f7583d604540d34f73811e3cac0fe4f7183aa01aa7b7c39502ad3db60ef835f02693dae07480470906024a7b4c1a7035604742b54e358596085c71a4e2f80fe017417e81db1c5d3d9e287813a9dd316c47744f658bde17d43494f638b9e11527b0c21905ee0ea415987371cea0d7c7634f5f8822103c3494f5d8ede10fa363c08105f21b1a7adce3904b93d6675b84329eaf12dc2284f5589c214027a9c7531de53d462ba81fc9e9f38e412d4f4d86720d527a5c4a50f913d2603181ef01bd3d1e01d848300da3d1674180909e871b743c484cc9e83168c2e24f3f865227ca770c0631dc13cf6071803b00d93cee17d8e6c87b30f6406f4f39820201e279bc66b0cd23cd62d4863c9e67164c2634f3187fa10fa776c1ef00c63bb2797c5cf08a13cb60fe80911e571b8438d4f2986fa0dd43494f278b4618f2792c6f90dc53c8e2d486029e431c141304f1f9ce607f278ec48301213c6e23d84329e331264219401b826e37cc00d4f17896e134278ac40508653c4e01a843495a7163c28781fd15a604da6ffc2f10ba619c46ff825c9e23146409d4e418f923902755c7c91d553c3e18a866a9e1b13dc0964f0b8f421962784c39f03213c1e36b806e9e0b12fc6ea4f038b860a92780c04f00f13bfe01881509dfb0ff42204efb8b32371a77cc4bf01bd38d61778e3505613bde018811706ae0952723c6ff1c8d3bd60e881b3007a01aa771c40508693b5620284368e67020416582170e653b3e71d806c9d6f102c20486929d6b07743e44eb380da38ec7234eaf85e23ab6073804505b23982752c10709a10e261c481509d47148c22a4e9d82c2391a1c4c6ab07050e061c0868b071139a61308e690881392602e8e488d7f020c35f473385de1cca730c07d1cc138ae02e8e2a9ca701747294df180ce37c2749c0f51d9d3a360418eb29d0b0bc475646cb89521b2a35ec05f0d7939360e98e4c87a701741e94e6581de131a3fcc4a51d191fd617983208fe7020c751458b8966162a3f8c2fd1d6d1fa62558e648fc301f474247df80ce3b523edc1d31d491f660e98e928fa3128c75747cf80fa3ad2037c05900dd01c602c807080db0164036419180fe064212dc05d04b5024e03e809285630204158419380fe064a0cac07f0329110e02f84428883017c220408f80fa023a22fc08308bd10fe02f843e888f017c223444580be111212fc05d04bd098e02e826284c30174130413b80b604ea09bc05b026d04e602d8138826b016c09a445d81061172230c08308c1024603e8090812b01f404a4485898a1212159c0810565118e04184628f9b05cc77147b18fd21ec23bec7f50ef91b063f086c08f231f843c847258fc21c9237cc7e10df11f263f88e9c8d771fc435d47ab8fe21f223b8c7f10ee11ea63d587a88f1b1eac3c647c78fb21f1a3ddc7d90f751ece3ec87b28d8b1fe436247c18ff21f023dbc7f90f6d1d663ac87d08f7f1d643df47a38eb21e8a3cac7590f291e263ac87888ec71d643b147a18f421f3a3dec7a10f791e7e3e6879e8f271f343c9471f8f9a1c7a3aec7f30eb91c8e3f987228d0b1f7c34246c58fb61a1200dc6c500351b06360801a8d771aec00d406b81d601640354ef38752076c17c83ce9d8f01747634e478226016c7234e0b8112382a703c0891c0d38260448e089b9b019c6e64ef18206374a239c08b08e502a604280a89b8701946e14475811611d223bc08b08ed09ce0328272858f022416342c181120b02161c08905850b1604482c49b9302246e4445180ce11420a7c063029d0556031815482af018c0ab40a7810a029a052c085014902ae04280aa82a7018c0a9415180c605426dcc0871b7106a604381a8834f021c0d341ad810e06b2229c06708a511560338454889f019c2274de7881a379a777c0511bc136c60328db09ddb0c5473d47338e660ac2718c0f900c638c2775c16d03f93a1e03181e702e6053a035ce8700d53ba62d780369dcf018c0f38171029d397617980f106351cd672e87349d370564710c04d00c2)) (q (ReplayFast.packedGroup 6 0x449287dc04321f53afe0f78ebea15f04548574ff38c163fca80bc313202d3f361cb8fcc8f9f038c3e74e0b8c62382a6e4c30b1b9136ee6dd9155015145660298254a2af05d46fc51558042008c16180dd08e9454e2ec86bca2a306842b75065834215b434883ba9b77032c06682c3006a11d2465c8cb0aea234240cc3c510311b3e83286cf1b75209e1e18826a29f0684895483b878620ea8a6c3410705419609390648ddb1bb400180131ef53e467c8825ea29719ec81286b4a29303b435e514786760eda8a2c3fd0885450e1658e5ca28312f418786330ccd1af67c886bca1270864849513f878a0f1c506513d8d4a1a6c3508c78a27744e45fb864317f944e6325864517e144de4a0860f127544d61dd82dd1c0544ce305861117e940d65f6903517cd1f8601d87e0a26305e4710512f842a0bf412d4f7981ee3de2896c97312ee10644ba512b89c615b2894c5ad006d449e2028dcca24b0ffc23e845ca2470eec1f151218bce429a88fc6332099381e1118e06a23b012c2db841c8ccb086c13946638cc60374332511b85760b926edc2f301ea19d46ed47e780aa029229ec483008e03a425183fd0a7a3cc43b38e6b0eba1e0c20d8547098d14f6241804701d214f42a0841b0fce131a88cc05100f1422634c859921121ac2854c5d92151440e0dd9102a22f070c0535115838606a2889c4dd09f144460de81fca1ef010c87b510f8e3a0802886c5cf0c3e19b2157c2af0e764152885c2f50f91437e35a84dd21bd44260f091078a3204da6e7c48d1b9e44167f28432a2070b64047510189e610ca87fc4f3025943f636d8743063543ee0dd80e5012143e602181b9025943de0dd8f2c9e4b010c0728f24a1eb1a3428350f38baa0bc40788f9d088e004c00c90b4a1e3157c2ae90ef89c2141a876c6d300d943ae16c8092a1d316143d187088d931b2426550e78a161572872c21504b5438e32585daa1c31a443458534a1bf1b3c27c50dda04a37ea86dc2191c55393e17b8e4ea0af1aac82b50d98e461cfa86bce7504b942c60d090b09c7b16842e3460585fa38f2300c6050d0e180286ac03b0fad434e0098446a1a30fac0c14f2583763c92867c6ff02693f562708fd4a19b11b431b4e5786be0bf472b50cb81461272864c2152169431e200845ca09f07648274f2581223c940964f918032001c7c850c5883a1d7436a50c39f2a0242860c12709fd3df61fe8f7c9d333a6418e4d0d82b63222677ccef02c2059c6754cef99de05746864c8b84c61c1409d4c879916056c64350bf8342071a676c16102ce33b285ec06700ca42ee2d08602a1731b643b5843f001201b285bc6330c6a17f27c4c1d51f1142d61788e2a8d7b1af412e50b3858e42c61a083b6a15f07ac856c52302f20542855c21521530bfc12e4f07898e3c1c3c14505804600a401780351b661412853c4bf08a13afe1888ebea14b0334065866ca1471244850c40708e5427e08881b90325427617a80e71cd9426e2b281949d53078c1808ea8a1330764089813aa12f016c0f086f0a12b1054349509385ee098a848c1190a4e055a847c1df027542362328f76929712f4317841508e923e6846894b11f2049c4e9494b824604a44a5508d923226340928acea117018c0a8802b01bd42263f287af0b71421e34c86aea10b1384841c6ab0d2542062cd85b8a0ff13a42b587c50a6941f60f49012a0f71a5c357507988da126a83bc5a3056a18e2295c6ab0a5541c605182e69e6b022c0448f348fab0c6433c47b18f621f52402d0711009417e40280850112417a7adc24506b522267ad806e900b20144444cd785b2335a83ac08b010e15ba402c3bf10091a1634290738f1a13e2402c085010e0f040e58804a0e30ca4837c08501120b9a836c3cb0e9541ae2cd85baa0d3151c26e84faa0cf022c0439062a0cb136c29e84faa0c7138c2b85061810a022417445df8bbe1a4a7c9c4a91f25417e12282e88fdf1a743f746d18da20d8a3f7c3630d661b4636887eea0bb135424c47398116021c39c4895807601b474187ce9117021404381ca9113022c0438895111615bc2bb8888a0b738ec09a505980aa02a282bc14509c214ba115c22904561a4a82ac08105de1bc2829c10909a5414625684010bb2111a827c1130ed141367f68478a097020c25587c8a0930bf40f18e6c8b1316342c4504781f60b7c054504583da0ec40d350438d3e1ae2820c105207f07a406f503d897e115281dc30305ba40e610e82c0a06f18445f950358c1e18345f550338c962ffa818c6110b7e40be6e286b0a043018c810502d89d23efa815c47f08fa32e2814cfa50c4d409e33c90258d9a1faa7bdcf7b087d408e6608165194d4086033852ca03f041c07c8cbe9f1f128c7c78444a03b188471a501b807611fc04850198aca117280bc5f904e5405674f84c89e1b0124786501381120c3406f5011821e044c654476980b61da2807c057006d40362d5900b8d521a4a804c0cd019619a2803c32d01360b9a39ac2ef06361cd4157500585de085c16582b0a00712c42e884409cbf397c18e50018ce60c827ffc5231ffb07ac08a81568f8b12ec3e24e5783a6395c09c4ffb876238227fcc62707920aa41da4ff787aa0d041da4ff581460732514caa5078628a27f9c5990b751eb62cc87ac9fe309141aa4fef87320d5a7f6c4e90ad9) (ReplayFast.packedGroup 6 0x4a2e1e18af6a41b0d04906914ca48f00c49234ae9813e073252fca5f15d129de53b83c316014a2622d8fa295bf15e456f443b845e0d62166c59b0cf20b3416b843b246916f620b85bc987315dc2bc8c3894a715dc52949578aee15e44ab52358b36189a8a3c46924853be60338ef8a0c706848314e1f9ebe115a701c1a11c06451a04cc0991c3e06848a3833b1c07380c1f48dec9b7f36fc3594e1fa46a0cec70f528789d61a4a942c64524514a0e37b8766a5031f943f187c30fee3fe293fd27724fb01540e5469f8d3e2f0a04cd235034202642b75069824e41a293dc3951c2d48f610e923ca4f30e4c7e35251873a063291ad23524a149de0e381cb01f202a293ac4c524e7191433b5271804200d4219500b8b42402a936d26d128140a681486b0a4df0fbc0e3526d8a8e2f8a935cc290a962552934c3c31479499e34c8b06953f2abc54f8aa8a0bb021404580c501a24172930d2430769457e93092669757499c8af8bab1771499e5d78be30a762efa932c44f0c01498e56d8aaea4c3457c4998bb896af1a5c34e869916ad497e8e683d5033205441c0525d8b4e08fc2e5525b8a96243a92cc4c5154d082610490590395495e29f8aaaa4ab16743218626a4a7183c5594adb95b62bbc572c57515c92b6e2bc857715b549465578abb249f15dc556524d87920fe2925c3b7077202249215249810e02241dc49338a9614fc4995247833a4822922c9370a862efa921c347069200da920c5a7045948fe24d80fd09a948f618182c29c6f04b471b81fca477101c23a5235a46a48e61e18a3ea46f13145ea5043898a2fe27fcc59d0ca23fe48215235a43615dc919c3c3146148c61e18a3aa45f1aa413785a10c3617fa916c60921ea1712915c3d506820e2c8a6839302a148a68138dfaa44f192c3078676a44b180c2ff9223897e113a910d14f243f15dc518521d8d22141a90dc3c3146547660c785669b770f547fb86ab23b1026683280991b75476e7fb83d523b511de2038476a4332fe43088be896b31a5c34e8b58a42f0bd47125215878628e261ac5771869484e35485ad0d2531062c08577188148461e38996a41f1a9c2ae520d9c0e0ed2905c09f08561272904c3bb076e0c34161520786824212902c68f0769480e89f8994a403371435751ff8b4e08fc2e351fd8d4e1a4a8fdc4170a0d47e627191d580ae141a8b8c3c314a140be8179080a0e7475430691708f6b41cc3da4977878a25da8fbc20b039947d620c8ba294d30f0c5344a7b96120f0c53d51f38786265a3d3c3330fba1e9a8f8c4191fbd297e1e18a5ea39709bc8e551ef85a23e8a8f6c3c3150147ae1e18a64a3d30aa417451e781f202928f2c1251245261e50083c7130d478e3de876c8f1b1e343da51e1878e26323dbc7b70fc539f62cc86991cf93ef62e685c7085a3ef28efc5451365026623281a120ca15b434686911c060edc2e5830d09220b0c0e48099004e41f28eec12711e9476e703914ca3b3381c1c8914ca3831a648e051d7878625f284ac413212947562ce86510c49474e39282349b7736ec7eb51d1878625d24bbc3c312ed473e25e80dea39b0d041ea83b6a3971aa48a651c980a6029a3c6c78d09fd471e1538f7905d547160c78feca38713c40d2856ca383183435851bf881a12ec23a51bd8d220eda8ddc24905c946e6203917293bf14ec4ef51b7876a07b40d4485581420b9a40cc81910a946d625a84d4a3670f044c151b19b66140a8d7d18b1b7946b63088ab6a35718444dd47978f2e159a61ac57918692fee3088bfaa35310ac28351a787220e028d2c03100660b1c06e8478a34700c46e051a1824e0ccc1a9519f8146459a70dc1271c3546760c781ca9f731f943f6878b0f523ee28cdc54517bd421e3079086a33315145f051978c96183c6de5195870a464e0f5811503511a0e34184faa323184433c518f8fca1ad28b3c32922cd340e1e289be99fb340c3398cfca31b19143288bf2982b15dc2bc8c14920704a40938902a31719143288b02975714fc5d55189806e0d248c3c4ed0d2530f62c08c3ca30b3f7c3f24eab81ea3aaa730c2f31cc1386670c84fe9347151427f4991934626428c1c32905d5460689c8bf8a2ff186c2e3517d8c8a36f23fdc6290c8a1f1c3fd86b8a2f710b48bcc2530b9545de3259042a2eb079406f51738492172a8b8cfa5210d10ee21d85baa2df15144de516d8d2e371a8b5c2490b8d45a63f286aea2cf092417551659f4a18a28b1c22306160b1a8b0caa10782264a8afc5450a722f22479c3bd11e5267e19582ea9317262c1e283bd133d262e54c83c113152a564c383c11529268e1e283bd134545761878668a2b71a5c34e8a8e95c7151429c8ae2a2ab41ec6da8a8e953f151455c4991953e0f044c84f0781de3c1a7b9c0e51ee52b4e0eb8ad28d8f076c3634e6181ce398288fc4bd223d42263069088a20703c488150f781ca43da871c69f21c542e607790b8a13b01f484e50f981ea4002824c05d20913bae0758eea8b1312942c44f8f81de3e3a82bc55520ad3e360f08f8c9d27129c74946cb81de1b2a875c11121f1011602290eaa137077484d4f6783c23d9a81bc60d206d3c760748f1ca0830c1c8204f8b80863e2a7a3c0e91e8d3bd60b38ef48ff303cc3fc47f581e21fd23f9c4a90fe5162e0f1858a8fd3017c3f451258942))) (q (q (ReplayFast.packedGroup 6 0x22c91952659c2e420a617c19f185d420e274908294f729ec932525f92c614aa92dc303061218e2922c303058148e66a38ce305b235e26b8c1eb02a1336e6b88cdb05b2350a78ec0471e3948de0f58115029d48ce2038036a4372d942a28b5e943f0f0c1de8a1e8eaf0efc1de8a0e8cb319643ac8756a42b043c09b520d861a0b1a209c41308e547be1c3838303de0542540c2f907522a028f6c3150cd947ae28c904ea37314dc2968baaa30f11a424a438987120e028b8c4f122ab15ac2b68475033e37aa0cdc19b0ad9451e68e8c9d1af235743ec8d3896532c8c594854516651b4634b86d11c2544a601e806c8d8f044436349339266491285ec38720cf046434950659af2351c1658d6a9fc71aac8c343558b8e1a3c1aa4fd3946615145164a5da22629727e8c33d067e00da70bc3431c2d3a261b3869294df149428f869294cb29bc9068a649c2f0d1401b4dbf9b7e24c42a58bae9b7f15242a2893698771a5c6df4c158af230ea4accc1512b130762ba8c1c977349b45dc4e038d5613b41a2869292bf300c4af8bba9bb31aac70b4c538146126260fc1450701305e348838292c7157c7e9855692bf15145f24959982e160460f495792ae257c2c0895892bb258c2ba895c8ddb017c3764c43829a3f4261ac345070530be278856c96171a646224b058d6237ec9334af5a46e2e722b3c24905d1137e26f856687b339dc38c4029857641941ec82bb0b4618f431c84bd15be00a4345808b014645ec838846b05d2490c6ec90bd0b86135424e43d98576168c31e8639097a46e423943d787ae0f62577c199077100a604583bb076a06640d083d701be00a423983ed20e12b7e04b832d05cd2b761e18ab695b728b42a4890694fb2eb429d8bbc94f71a9c2ff4a598d2246a40d08a5894f31a5c34d8c4694ef184451d4a5f8552297a534c1a10ae1299e16c87e08d9319cc3644a5f88b218aa52dca7904662c1252cc69120ce451c2b84a5788fa3c1a52ac40508a5294e2cd862494a30a94780829e949b0f0c5464a47847a0d52522c645204e41ea50cca7d04662c2a50ac7730f01280e1e18aaa8ac710645ce40998ac602645018a67142a0cec9474a158ac6280c04c8a6725324a3a501c09914060cec2b18a77143240b42b1809914061a447df833b1429280e501902d0ac6026494c8a77143315dc52f4a15986a29da501ca030132158c61a8c430aea314a501c0990ac6380c53b8a03078615e452a4a038af22b72417c6ab0455158e522833b0ac620bc5348af4905f158c90d8a7b0ac6291419d8a0515f60b3494545638ac64854522833b156a158e522834114f6286452b856314063844417854b0786241a417c3c3147e2854417857714c1280e2b18a5714f6280c2a283c314a215dc5234a038ac6295c53d859b148a0d0419d83c3185e280c50ac5771429280e2cd87a7105e298426e8a4c905f1a5c35987e50f863ea43f586cd0c2219142bb917d245219dc2be857f105e0f3456f4563943229ec522833b14b2294c522833b14ae280c52b8a7b148a0d0419d83310ac6296c2bb8aec94b72c342b1c59b0c220b348aa8aef151e1f9434e87c30fba4a4c2b191ee94b329ec522833b14b615145008a5915b1296e52b8a7b148a0d0419d833114b6280e5018577141d296e2cd8a5b0d2e0b345768ad509ba1f747f14a8182223a2252dc59b15de2a3c56c84dd0d3a1f743f28a8122a9295e8168a18929f06844a74a539c22496a50cca7b148a0d0419d86911f7e2b6c1e18a5314ae166c2bb8a5b09be2862529ca5314c930be8b88a5095b7291419d86911f7e2b6a540c611161929ee522833b14f52916522921b15012c3e3538693161316ac8944a81948a2a0494c8af495032a045848a45253228141668af6961329145f24af99b662b9621185069503291494c8af894af14fc5174a45948a15dc91c8a5694b32b54166c6450599295e522857725322c245228577148a4a6452b8dbb15c9295e52b8a8125322964547869d161a138430891fb205d296694c8a450ac22b6a52bca450aee2962522d299148a295c816923295c70bcc56fc0f51c49295e8168aac948b4a64522914f155a294c94c8a45229e47ac5564a45a53229645228adb14a70f0c5294a459502296494c81a107762b7c52b83c31489295e7df84d907862b8c2bc8a5695c70aa40d091cd0b362c3c3d3907b0c22285a56fc1a105522b7c29f8ae315952b7e34b8adf0d662c3e3f287c31f4611642b74a458a7e15145224a81a53229ee9348ab894c747b4587423d847a092c01b4a5994b2298c94c8c2f14f62a045328dbb241b15d452d4a8194f60f0c6dd8ada94f729ec2a2859b150245c653284dd143130be94c8a6314f63efc26c81a1239a29642a2859b14322a061e18aba9433283c3d38a1894c72964531917115b1298e6178fef241a25545a2854b0d3a298c21d929294c718446184a5994b229b494d929494b3497c5408a590aee298a52cd02d150215e452c525fa5360f0c55c52478d5649ea906c33b1fde491c7fb83d5071a381c90686ab24bd4a6e19d9299872e0d5a94bc9d7098d1f4e07a8734859b184416642d18ee21b7a166c2cd0fa61ebc3e1906b05a248d26e2cdc50d690abe17782aea52b0f0c57c47a78d3a1e9a949c6af1b8b3714835529188322e92947c3c315e14a36377879f0b09) (ReplayFast.packedGroup 6 0x4e2e0f38150a7130ff4801443980ae10e244ac0e311294bde23e92f6a3fb0bfc3744f5183b237cc725871f026e3d440c951e581de133474f806c9edf275c2644ecb802e10fa4eac3bb03da0ed2481c8fb13aa049c4c748bb920647944cb487f845e446a423c11b034d1a8627b89308d3f1a8434f482989c247f22b3c567117506160c68f6f0309159e2b38829077e21fc76583c3108d22ee45d88b70c2222aa9c3c4c50b2913ee26d853b09f54e1626e812509f54e0e07a873499e70b4c1678cf2a0bf3b2c82f53818d161a3c2fe4567810a02242b3537f859632ca9beccad0b6e32e27f0c08b011218f2765c089010e3f823f4c7e91d96426a2dec4d90d0216f428350f5885243d47e45201a40242029bdc20b1fe94de692582b724c1492e01b81a5249529660d08a5903920fbc1db53778112022c7935179885e45e29bac2bb22360ba407d80a6a6e71064840537185be27ca787c4bd1e1d4dbe07f8f00a6db043c9b5c1e1026d4da610a825ea6cf1d943c75365834247329b1c0711d9b3b3496b53618a92243a9afc2bb1fed4d7600c825ca6b71d943ad535989263e5a861c0e925ae11fc861535783be48529aac0ef1d1d4d4e23f8f06a6730e5499c5351877a486a4b4c921046625a29a7c9db024e26524b2c5450a9225929a6c14f006209ca968c20b24a1257602492d092af255c4ae8966818703d4061534b8d520e2a9a4c5a90c7140a62ce86430c1e40a23d9c3190f653c4e7ef916880430084789534781fe08429a2c4290a014a9e9538036a2a311b48a8441389d2104a9a1c0ed05de085c01f82cb0636436411a530f81da19d498741ff8b2207fa9a0c05901da0bbc377533f85e63ab299ec035005a009c0109260a67743f474a453189c21aac0a285309c6f043c0e98e36a54301349505339828a0622313c6450c4d4cde044830f25754cd617e8260982f1a2460b53338baa4c12734c5d505fa39a2998c6330585454e2589152a65f038c037532d861e0b1a995c4b708a94ca6137829e9e4719a4791866aa59b09fc98c4f2ba59a19ea101c0e5037643ec7958202a64f0c5433453258226064a991c22b05814c8616782ef06354c7e20084a908814c7634e869b164948ee25a923aa62b007c98a531b94160ef4512531986f20db41fc4ccd810201fc66653178b824bd2061c2f501851cd610b82cb0e691cce6598cad0e6632c298ac03308693d8665b8ca7195232bc7b08cb0a62700d4019834b1d6d3b260e993111d9204d2988c15b19694c3e1778320a61b1d8c37349b1937e26cc2bb89b09ae304546b8530b82aa054c0649309803e01e2983c4bb081a115a3dfc5d321561cc43df8612a60b3e74220930380264c0600c8e2aa2ff16848bf52ff8966197297ec32905c94bee710829c831705140c54efb8d323bea97cc3c513fd3a660768e9900dd3b7e02b8edf04a94bde25084c8a5eb015c12a45ab8b56112c30152f38d1a15b2978c6910d1614ba527ca4f14da151c48552ef8c96183c83647b18cee1ec42dc52ed8c8a40bc529847d0ced4bae18c82a49eff078c2528f7e95c712940f18ae2840f081c974c3dd07f14b9e194911aa5cb09347a652e388e215aa964c39304160fe21c6c38d1c293d361c68f4c8f8f03d42528e248f67166c3d987c7259216ea970c05724653f7629d8fdd1c2545262b28d2289fb0bc48a443518f5e1e2c2df835109f939660f28087020e396296fc1e5034d3a9e02c8ea6a51f00f408881b301d6064c947806ca5bb11f488e52db83c2143c90a52d9895e3cc296bc4a9080210fa96ac11103a2064a969c58f03ae3baa788c1e11e214b461fe84f708354576319915ca59f03f425a848f014e008c23951bd8b4618e2453c06300c2229a467c5a91f6522f60d091bc915b18cc23a48a78416060a06ac0d501af035c453482585ae389206bc8a10af222f206ad0211172210c35388ad0d2a14dc45386b30fc61fdc3f287c3077a0f0c1e286a701ae035433586870d1622f4405887d104a40b47fc8fb30aee233a966d0250d614b2e28c8d56a59348d411782a905c93f767ee87e4a58f019c03280630d5249ec347838aa58b43d42e552c39f660aec90250b3861e08ac85951038086440a85cc4a3217143e617a90f8a583056c9604f8b8146126a022c0e700893e060728f8a9caf017472b4e5180b63942724c1d51f010ab61568e48a583074c90a52bf8e5a1b64036800704b93dee0b090b91be61f6c00b80051ef5413e03f904e864b0cb419280de95172c6c1de8a8aa57b190433b52bb820e39ea8cdd19b17694ae667f8c9d02ba347295bc2eb05d20c9416352b5812e267a959c0d901b619a2757cd791a8e338c7578d5ca563052c29752af82960e1a956c4ab0aca431a955c13d070d4aa6344868b023d4a9e70b8fe2a54b1684951c6a904de4892950c0f701514a7e2d284270b894a762e685c70b4a10ca94cc27d07154a56347868707094a4e133822ca51f1c3c36a528b8bee1a4a943c4b509a149ee3548602a4db138c2738dc0a27b169c12185c6989f07946e04c41868a370260acc41182a313a39cc73922e200da686c037033a492a677c6ab250d2c2e89e8b0a95cf2b348898ae6980b152c6024c8f99de323c6868c84a4d3109c27285069a83021c04483ba99af358c66b8d40a347468c16052679ad635e41678ce2a467)) (q (ReplayFast.packedGroup 6 0x43949f54f67a1323d9c2858cc11bc2008c9115337861e022407f8061266e32fc6e880dea0ab331433984a701ea173c17680dd0a164e64653805b03be098c657830b196241543d086b70cb5098e0ef805b06be322c7368e6f1cea00541314c8b801e0044645539988964e6285ac081043242d2a04c2630e0a4262755c6731d55501e2598cc4a8074fdc1005401994e4ffe1bc8cb6863b02042fc8cbb00be17a466180e1019a032406580c5063a320408180ff27ca32fc6558cb3094619d417782cb03ae0c7a18ec217045e17e465d85e91986173c07080cd007e01bc7c986d30daa1b6c65e8e7727fe1c8c3a18cb305de0b2c8028237063a187c9be8675080e32fc2468474a7ff042465f93ff0946129c65d85f919894ffe0828cab021232fc07080c9007e173c04093ff19763e3c285940105f20bec65b8cc50be217dca0194058a32329aa01c37902ae419e08b9066a803016472687c9194e07440ea8ca9196e0de47fe53ff820a32ac0708059010217e466282fb03ae1f229fec21705ee097271cce3900dd0dce0848cbf094a03840808c81020a32ac9fe8caf02c2074c01f8081019a032ca008cbb27fe09cc1ae806d1c9a1b4c17c86ff196e04e41b9837b0a16387aa00c105195604046408109197e038428c8f7aa7ff00d40668450a7fb05840e9860527f732d49fcc3e5196d4fde0ac8161029e329a9fac2ef05964cea9e9c50b0a324f4a773c1e103ba075c6538ca919563b9c2bd8c80a7e71d949df8dc31b6232ec2e784449d43129475053f187ca32d29f7ccb504ee32b29f6c61f058d4fae9d98caca7d3005412e53e78b9e19aa9f2c0610202037a9f0d3e10a1a4f7c66053e3873e06c40d353e18eca06140ac80e1087e004c0048cb500da0db41b586d7195e412465b539781020be47364185830a4f7c9cb817382e632d29efc17b196906160bc81849d8b0bc417b8cb31d8a32c20c2c17127be061465f53df828a128c2508cbb1bce32f29cbc18d06da32bc640814502b20d74059849f031a0dc41b3836b196e061465f84a3197601cc70f86d30b9e4f820c2c145027a05049cb810303094e5e0a2814100c605641ae9397190206341b6837106ce32bc9ef8cbb1ebe37329f0ce4526694f7e05980c1093e12a42588cbd198a022c06f830f1962086412d8e3900e5403e75b900ea7bb32d41b68ca6a7b70de465753d9a736330a6e8c21505e2128c02f80f5019a12f465e80831ba232ac0eb85910f9239b43bf8e6b0946131c96b902b0a32143488c938d994e05e46604dd18106128c02f8dd10eda39ac7168e6d04b607840ee835d194e3b9c6544dd1880237449a6c4410baa330a2bdc05f196603d401f806f0da61d94722857b195e0bc410a93b704b633141ae84bd197a412c96b81e103ba142c6538ffd195115ee65980f5007e01bc36e87890da61d9424f857b0b9e4e9c66284bd197a020c96b850b0a3214346538cc102ea4d346b88379195232dc0ed938c8af7127c07a8eb1197a12f466286730af613329ebc0ff203e32049eac03f27a14f4e0ab8ca69c5f0e7c1f143f187e232d26e8c40109524b5c2208dd1198a17641438cae9ba3142c9e98519194e079c07f817102a235c40aa908b003e32a41ae8309062a0c3c1898dd1196632dc6588caf197e03d410c8e2ea7a7142c06d850d0a323304653817f02a2007c6f053d181de01ba0bec17d19694f3e2b380ff00c2128c02f93d10026100465e93d3279e12f49ea85d5195e0c4c06f81cf03d232dc2c68ddb27994f56251850d08894f4e66287ab27994f4625193cf0a1a10fa9e7ce6b0f06128c2c693c9279b32cc9e5c29519694f2607a86750999478e165831ca1f30db465a457b89621f44222857b21f1184e2e8937d2006478c30953c788021fcc3ba8e6b20054f160bc8edaa787387c65d53c183ca32aa9dfc36919694ef602e86f31c561de400c8462a1b7020486d53bb84c2394c722800321d94ed69db93b4a77300648544181830232d26fecdfd04c14ede07a82ff22a548ee65c9209891a48ea162c6710ba60bc41d6808100fe00446588ca91bfe09741d8830d05921cc416287590c3e195a1d6c2f100ba38ac378831f042608643d082c91962195c7fd8e090c3e0eb490451fd8ba622248fe53b599024ece1478cb49113000c0088888a763020c25086e8a75f0f9c65a53ada73e32d287cc3fd1972002400982f501ea128c02f86f30f1203d433984cd05ea16343fc8cc119563bbc7538c808f5743e42e882f50ce603d425187410e7a1d1473587ab0f1211149d5c65b0af213329d3ccb305ea03d48a98caf274e4ea613b8cb4a74f32cc17a867301ea32b401f93a580de1b6c3a18320a7470a1465a539fa73e32ac74381151952076c9d0c3e7196d4e7e0e88ca9073a48da9ced0a919754e6e14d8cb4a7330c04253844f08a2142c29185cf19821adc0f1865b0b121e7c3e5539782ee32d29cac5670cde19c465f8cb3060e1f7a2efc5e50bbd39c604b81cc977336fc5dc4d118a4214743494cc98cca0a9a663c0eb1ce12b6e56d82d30596332256dccc7059e3442527cadb149d255645d8954a72714a4349539182860622500c14d12eb1aac2974909921228044ba812712d9280609181251401242648488ef025224129c7c5f9207934169c78d05090232fa9c7c48308fa32f29c6c2f31d4d) (ReplayFast.packedGroup 6 0xbf413193cf8baa4f629e5c65b197e128c0698caf009607940f48c81195232dc07785190fe14f069e58c80a6bb32f42e787c4a3fb12bc8fe8cbaa66344bc65652f7a73632028fec4b30956441e6628cbd081a448271dce3b00e5376e0f481ef19560584653465b81b6032426a45c984560b1a069c1cf0b92196c655825f03ca07a46408ca9196e034c03f8cc5196a09f413b8cb3195a03b4179803f1d4e12bc2558cbb197a17e43e2465ba82217240e7816101a6196c0758ca7198a32d40f781eb050a09dc13e8cb71952330c6568cb305e601fc01f91071bb632fc8fe8cbb095e3a9a8fec5f90a464caa6edc059094a376a883c0db01921644a0545c9a81a172472ec0f101da1bb6655825f190117269e081cf01b232d4141828504ee32046618cad00b24d7436d8743220e32dc179904b197a172465381e71956450c72e907d19620b2466282232661172665a8283220e32dc1798c8126ba1b6c3a18285198647f413b8cad27821bfc2e486ed198a32ac0f29011063644241658cbb1b8632c2883d3c10dfe47f40e781ef03da441c65390111976172409b8cc525ee405a883c1cf03de07b46539011220d4f06369935d282141f617a907ca6bb50340768072a3fb4ea4656940d02fa320401f835d01da01b436986ff21ce32d4142836d1986329c75986ed278232a2873c1e903de07b465593cf194d20969df8cb682c7330432d8c81039e097c6558163194e32d40f58283052a0a3c6548caf196632b403f805d05fa03c44124ea38f3e1daa069c0d30cb73304811816d03ce32aa069c4b301a6330c02c8ea31956079c0f281e9194e32a465b85c9196a32bca098297281e196a751c4b301a6330c65a8ea3050a32ba751c0db02b212cc0b08ca723fa32ec07581cf00b207bc65b830103d632a403f8e6d1cea39ac75190e726ba111a8fec5231f32113c2ad8f63881e141a751c5cf0bb23a8c65d465b86021adc03f81cf01b61bcc3f887590a16146432d8f631975034e0e780db0192034c65782ff0ba647f46538161195607940f48ca9196e01fc1af8e5301de502a8fec2ff039e079c65580eb23f9034e02c8069039e17240698ca703d6079c6548cab00fe03ac8f5c7c9196a1cf48f554158a321112a09c0db01920a5c65986732817135465f45c9a81607a465585c902c250460be8c80a81705f4640941100fe32a40f28cab02c2502aa08cc81196e0c040e78cb504fa09dc6598cad01da00fc2598ea6a81f03b4659540da6fa32caa05c6ed1db34e8c66145c982fa12cc0f68ca900fe073c06d8c8101d6172417a80d31db11bb69be86eca79f3a7465446eda79e331464080eb196e073c06d80d9196650141ae8e630e5e1d0c7c48e5d073e0b246e4866b0cd217e430f8cbb0dda1ccaa02cc81196e0bcc07593a9195a00fc99d82c9059632c41118dc31b620b0c65d85cf0c663e4c65e53cf990203ac65b937d196619c43fa874127521b5c74a8caca6fb09f465a46ed81d6073c28c84af0dda0bcc13a8cb2a3d709f4659907d8ce20c822e4d1eb279e32ea069c0db019203640698609190202c417d830105ea32c465b8cb3044641f40f781ed1956329c654901102c209d4656803f00da3acc369835d0dfe09cc3ed910904fa142c65d81830be63e642e4937d12714f3e03f904f1d22142c0208f9919714dfe17f849f096e12ec32d8cbf197a03bc9d8857f09994cde0778ea6a5ef4cdc2fc92f6a66f142c01a910d25ef146465d510d897e115a1b9c2fb198a0bbc659831d06e53e4606080b105da10047c885cf04e619940188cad007e01bc3698765087e142ca0290d983de055a7c8c0b11f2600fc9f74f678baa3e427b0c1051dc13b666618e69850232ca309ccb907fa184a3dfc27f050e32cc3d58cc28e4709fc1fc425f809605f61418cb480974e6c66180ff195e1efc0258cc102fe3bbc0be8cbb1ece37847808cb1004600e4656937d04321c8a0bec04b19823bbc65c87bf195e4e6c661856701fe01842ea83fd095e11043b68e6b1c5a1e0c7278cb1061e05f465381e71dc24aec25e8cbf197a4f2c65980f50cea4bda0beccaf2736330c2ea804b19823bbc65c83fd095e11043b68e2d1c9e32c43b58df30f7e05f41af8cb5196e0a3c14a81e9195a4cdc659417d84be0054788404b8f7e32bc9cd8cc30ace03fc0308ed91972012c65f84b926fe32ec1fe817d196241f41878cb71dc2329c257835f1cd105f6657939b19864dfc65d85d50f7e012c65f8ed91972159c07f80611ec2036418a8cb702fa43647278ca70e621dbc8a2850b02aa35c41ae872b195143661af8ec70e621dbc28891449ec332bc10c82f7055212e47b092ba80973b643df8caf2736330c2b380ff00c24f3c65d84bf1ece32c417b82190096037c7b0cee103d207946538cb719523d84287835f221a5022025c7bf195e4e6c6618309196603d433a93b304320bdc65c8cad26fa012c16591e321b208da9bfccaf0f7e3d9c65882192736330c76c80ff02fa3c0403c8cad26fa008c01c8723a14e173c72787290e4632d411b829526fd1efe3df8ed982fa014476c47bfa736330c6578cc528164ecc3df540ba736330c33893cc8f7f32b49be87bea7330a5c65a4f219e4204e284cc451080a32e27b3c4bf01fe0184044907d061e32dc06f8ee105fa07946538ca906be40447b387071c5a)))) (q (q (q (ReplayFast.packedGroup 6 0xc4176832d173a331441282730cda329c08b81190be119b601582ed004a012c3368b9d198a00c4196882504e6197c06f85e91986173c7048cbb018204347698f111eda3204884813302c2111465a8cab0ede09dc36e93d719593db612f828304fe040c03b8cab196632fc9888675127d3b4e1768031065a209413985cf1c1232ec06087091d931dbca0a4ec5997e407c0818cab190205840394825865a4df465982f310493826336832d1c1232f47628b9d19893b160198031202e17e431783451d892e765ce832c9c130cb47048825068a19b4196803306020be46628cb10bf218c4762cfe322193afe012802b02063b4a704c4590cda0cb4176803104e6405c7c1466d865a19b46628b9d85ea50323f4d09b19791c5e5ce813a8cdb0cb4176810d006219b425f84bd197632f438b827306ba1fa465385191e222e766fa92d68fd300c419682ed0e2e09cc08a811906fe0de465b90b317391c5e33684bf197612f465e8401065a03040868033003e009401585cf08821d9c3878717073e490c84d85f1023a32a238bc66d0b9e12f465e84bf19760cb4176810d0062012c1638cb105f232dc1f18ebf06ba3e34653466d865a0bb4012802b0062012c06f866d058e32c4333831d27dd19b601582ed004a0cb4019801f248619b433385f18be24a2a336c033073e0cb4176810d023213c408e8ca708f232a465e866d0b9e17e43f48cba865b0bb465782ff198a3b243348caf05ee32c417f8cc50c6632f430f82fd196e0cb41d88ca9073e0bc4659802b1d9200948208cab1d8a32fc06080bd021a00cc2c8856521361c5c3bc87a308c61614200850b244632ea196ccaf05e232cc025802b05da3b2417e8cb7004a037c17b8cb100620cb47044ec9804a32bc7628cbf05ee32c41788cb305fa32dc17f8cc501620bb4086803100963db41f183eb058e0d741a28cab07ca18c42c890bd06fa3b246534f6d85fe331425e8cbd097e32ec200802505ee32c41788cb305fa32dc06080bb016e0434019801f00560e7c92183b11952159484d87110e2e39ac3bc84630c3e44d465682150d8200fc640829926993b1617f8cc5009612e47624e2f9c5e426a76bc4bd0c5e413272bc1e3273e0dac65b475983ae3a82016c5d305fe097439887890eb24dfa013c5ad0b9e190401a8031009609640138ca702ae053c848844d0d4e05641158de9044a29ec6588cad195e0a646408ed727f9009e2e7802704d232ba013c1e104b2084c016802700960bfc72b8081010632c465e8303043a12ec65693e501be32040828cab04ba058476bce450da63a5272bc2ff094e09641098e2a9c770bfc28c85d92811341602d805d27b6329a5cec2f919612b4e0ef805b04b21b4c00787c905fa0bcca068cae8ddb00fc18fc275195906de25383011cd906066578215197642a4398876f0302143428c938c830312c42ec844482c70c2473d414381d605b403640d381020b2c18f404b8cb632fc252865b197e09640a1804b19561bb46408163196e07bc0f68ca71952404472b80d3198206dc56940d38dda32040c086ed19023dec65d865b197e012c655859104b2050c71d80d3195e073c06d80c91e0201e4656802300a20854864844f197238ac65982ff053233146618d051739395e71d865b197e09640698caf039e03240ac93111e020a5465690c91965058e32d8cbf04b2050c3768c811c76012c6558f7b1976034c657805d039e036c06482fd0dde1c7c72b8ca70b2208040ac81630a46113c01180789caf034c657865b197e096471d81cf05fa3b5a71dc65b197e09647bd8cbb01a632bc06d808300fe02dc65e8ca9081a07ac0f68ca7196e098c6edc50b089d1bb60258cab0cb632fc12c80d3195e1bb403f8003001e32a40f581ed194e32dc0b08ecf1ed91bb60258cab0cb632fc12c814301a632bc0e786e905fa32dc0f781ed1bb6329c654901100e61b640db8f508097196c65f82590286034c65781cf009607940f48c81195232dc03f82fd0dd1096607780f30dd9050e2e7825902863202682cf7b197610340698caf05fa0bdc65b8cb103da447a5cec65b197e034c657805d039e036465e8d0507fe131c3c187810efe1d7c3b987c925ba117c17b82f1195a187c6588cb3043a0b74161414384be32ac7bd8cbb0cb632fc0698caf01b6032422884550f8a008c202840f0a1632f424b8079010640ac0ac8143194e395c65b81ed195215cc2b28b9c84b3173c7bd8cbb039e036c12c84510f8a101465e8cb901064c2a12cc0d3195e0bf412c8cb71bb638ec873530b80823a9a7bdc0d3195e3dec65381ef196e0bf432d8cbf03ce32ac079930b1902128c35e85d9198a036c06c93e6a617034c657805d0cb632fc7bd8ca703ce32ac07984a303d632a403f81cf03de32dc17e8e6d1cea39ac06493c102f24cc403c835d00a24c2c65c850b1e614f0632d8cbf1ef6329c0f38cab0b2233049e0850d126e050c5df53c19ef6329c0f78cb70cb632fc25181629ef714647bd533181a632bc0648f0126613dee32d8cbf279632ac07984a301a632bc02e81cf27b232dc0f68ca900fe4f3c7bd8e6d1cd611127bdc0d3195e0bc4659865b197e4f2c65584a301e63dec9e053cf8cb632fc9e58cab094603cc7bd8c8101a64f3c657540f85364c429ecc65b197e4f2c65584a301e63dec64080d3195e) (ReplayFast.packedGroup 6 0x32cc1828caf060632c410c939d03b6037471346e9822a32a40ed85f119660c1c65b830319620ea41828caf043207dc06e832d021a00cc733870f0566065430f86210c5f158423c8cbc8be318bc65d85f1195e076c06e803304da1142317c5f1195e18bc6408059022a32a40ed8311196e0c2c65883a91cba07dc03f832d09621bc43a18e5d0e6a41f4412462f822a32a40ed85f1195e0c4465b830b19620ea472e873504f232b22f8ce5d03ee076c06e8115195201fc01984b30be2320432b8cbb1e5e397431746579cba1764317d0c927d517c60fb805d022a32a403f832d1cda39ac3788e2d009617c465d85d92152394c00c800706ba111c3eb850b02b205522f8c1f7022a32a403f832d03b603743748ea70b9e1186020909883ef04540f9c1dd1951076e08a8ca903ba00ac012804b03e6037c2308cab203e07dc6628f61196619cc25380e103b632dc2f88caf022a32a403f862f075911860fb8cc509661182317c62f197607cc0198f2e88c3045465481d103e618bc65d80331e5e17c4657805d022a32a403f832d0056009402581f301be038437887a10dde392c3178cbb08c232f40fb8cc503b632dc08c8117021a00cc72990db06ba32c41f1839f032a158423c861f0c6a195c34993950a52330c2f584568c5f07dc662802b004a012c0f980df01c217c4657811519520cb42ec84b10c5e32ac0e893048c5f038412f9153190111860fb8cc5095a00ac012804b03e6037c07081db196e17c4657805d022a32a403f832d021a11840a583e3073e0774721909a88c318bc65d81f7198a12b40158025009607cc06f80e103b632dc2f88caf022a32a4196810d0066115c2e784608c5f07dc66285f1195e176438941f783e619ac0258115022e04640ed8cb70ef207dc65e85cf1eca1c4c65d41f78c5e18cc0fb86928ef307cc33447138056009402581f301be03842f88caf022a32a419684a9260a0744655825f0d7a3202230c05d00fe077472986ef06ba392c71743a58c5e1fca0fbc37d224507ce2f88caf03e607dc6588219093e017408a8ca900fe0464196810d074a32ec25d84bf0ae632f466281dd0aca188437987bf0e261de42308fcd077a2baa1d2c5f1195e07cc0fb8cb1093e017408a8ca900fe0cb408689e3198a12f465e81dd0dde392c1d2909a93c7127c08a8ca9065a17640ee90da83e7076c65b85f1022a046412c8589197e12d42b981f3190203b40758cb312c30fac65541f39952096465f84b5197a159425b8cc504be32ac0e280f1196607cc14c860083e7097c65580f1196632bc12c8cbf096e32ec2ec89e303e60a2c4b08181195907de0ed8cb703ee32d41b5939e83ef127c2f88caf00ba0454654807f065a1bbc3788e6d0de6392c7168e6b0ef207dc6628b9d097632ec2ec93b9093e11025cec115195201fc196849f0be232bc02e86ef1c961bcc3bc81f7021a00c465e87bf058e0e7c84d47bf997a127c03f832d00ba1bcc3bc861f1f861594230465d88021102230c49f0066007c231846107fe11ec21a8cb883ef127c0868031097e12f465d8cbd0aca426c2008ed283b717c4657805d022a32a403f8117065a043401883c903b607dc2c4865d1c961efc24f84bf097a1bcc65d8cbd0ef2159484d840107522e7423147bf8cba392c0fb8589022a32a40ed83c90be232bc03f8119022e0cb40188ea30b9e3d9465d8ed719621efc30f8633197a12bc2b293bc9daf076c196810d006608641d490db1c9e065425487290ac232f473384790c3e0aca751c66b03ed1fce2b684788f97443476b93928cbb00cc08b811903ee045465481db00fe0cb42f88caf00ba1624377849f0e5a0f24018865d197612a465e866b0b9e393c65886330f7d19767b290a68b130094015804b01c2096406f84b9197d07de08a8ca903b60f242f88caf022e0cb40868025005600c40258cc50b12038412c80df197e12dc25a8cbb197a176435b85650cba143466081f70f961ddc97f87f3173b187c3df8cb083ef096465f84b5197a15940598e4b0f3e064c2c381b103ee455c655465da0a23a8c2c54589998a045465481db0be232bc02e807f065a197425986ef1cda1e7c7358b9d0a16162465d85d91c134c0422345898a16045465481db0066148c66086b70b123d5c65f4b9d822a32a403f832d03b617c4657805d09661bc43d08033173a17642298cba973b1adc19692ff0c3e2e7232eccc50be232bc02e81150066173c70486a7173a197425384b1197e373465d465d8c3e173c6628ca903b601fc19686f10f421adc32e4b9d822a32a40ed83c90be232bc08b832d00622e72704c5cf198a045465481db079217c46578119022e0cb401886930b522e763df8cb10966436a3dfc3b7058d17c687c85f08bf712c43df8c81274e0a0436185d1198517c608c8117006209cc2f88cbb0be717cc2fd86928be3046408b803104e617c466285cf022a32a41968b9d02fa32047b681dd1c113db6258810d006209640768cbf196612d41408cbd198610042b28441278e1d9c658870f0ee6426c769c463073e4fb2704c5f102fa320466284b10b9e01fc3614b9d8232045c01882730be23314012802b0096037c5ce8c810f7e040c65f4b9d8056009402580df01c2046408b803104e617c466284b10b9e0454654807f065a07743614825998619b613d8cac865b)) (q (ReplayFast.packedGroup 6 0xcb403f805b0bea1bac387810d009642941f18633073e1fa22fac119194e07dc65785e906be32dc1ae8cb307ce1784662818f027632ec019801f004a00ac025849f0952037c65e90a50c6617ce1f19243224517a609d8cbb095e32cc72e8119194e076403f813b19760cb408685191cdd0f9e72e85e1198a07dc6578119194e04ec65d8315061e32dc658835f095e0f9a2f0c1f7195e046465381d9027632ec19685d9096217a42f98cb31cba17841af85f5196d17ce2f4813b197607dc6578119194e0c0c1838cb1196e08641af8e3a8bd304ec65d81f7195e176408c8ca70bd2397414d8cb30bd70d7c9fd45e9827632ec25881f7195e176408c8ca703b201fc02d832d0de21bcc716876f0bc217a465986572152320400c8007088e04cc3eb45e98232329c0fb8caf196a04ec65d84b103b20cb403f805b0de238b42ec8289215632b22f0c13b197612c408c8ca703b20cb403f81f7195e1764729429b827632ec08c8ca7021a0094015804b01c2096406f8cbf096a3e3465e41f7827632ec08c8ca7021a00940158031009607dc14d80e104b2397465f8cb3060a3af40b18273096a33141ae8281197a330c2e88f8c85370a6c08c8ca703b201fc09d8cbb065a17846628cb5050a0a0c6618c810ba21b0a2f0c07f0232329c0ec832d00b607dc14d86ef1be604ec65d810d00620c4c139835d1e210a6e09d84af197507de0c7811902760a6c9d181f6853717a465f818f05360c442f08119194e04ec65d810d004a00ac02584b92576037c6558ec502061b4c64086ff02c244222f4d37d1966063c14d83110bc2046465381d900fe04ec65d805b065a128c2fd86f1198a1d0c2f48321998619d419045e18276046472e858919660a040fb429b85363b621f3c119194e01fc0ec832d00b61bc43978ef28537063c09d8cbb0232329c012802b009618240fb83130b120a6c24f84a301be32fc80f8ec50212040c65586d31966320437f8e9d02c20d74a02429b823204ec0c7860903ee0c4c2c485cf0232329c0ec807f027632ec1968cb505061b0c64041f7a5524e042fe868d023d04ee08c8ca700b60cb40fb8705027632bc2fc85ed198a330c14d8ca900fe07648f581f7027632bc13680250056012c070825901be12dc65f429b823604742f9413b82760464653835f053632dc65a81d3075b0f9c655429b8232329c09d835f196e32d414d82c587ca32ca14dc119194e04ec65a835f196e0a6c64081f70b9e0cb408680331cba0b1425f83e71956058495f8df30dd10b161968e5d0e0a07dc2e78119194e04ec1af8cb70bea33141628cc3075a07dc2f585e1198a04ec1ae8033003e00940158031009619cc65f8dcd23120f8a1d6ce5d075a0c8400890d70e8117d6183830d196632c472e90da853704ec08c8ca70ef21ca402581f70e0a0464653825f1956074c38a8ebf197e09642e78cb5052a0a3c14d8cb3195a330c86482c500fe331465485f50bde383238ac5cf060e09b41868cb3195e32c472e90b48e0b1c14640813b0232329c38a8779996e0d7c394c17d195d1c563828c81093e0094015804b0e2a037c18a94068e2b040c389c4a5197d1c1609d835d0232329c018870502c212cc65a8cab198a405c657835f27411c1638280b300e51c16019849f021a02fc08c8ca70da61bfc374cddb026d07de01981f708a101c66f986d900e1114e1968db11962020475341f782760d7408c8ca7065a043400f803101ba033424f84bb096e09cc65e8cbf195e0784041825906be32dc65a81f70ed2056403c83e71902058465541f78066142c229413b8232329c196810d006604ec24f84bb096e32f465f81e101060964737850b08a604ec08c8ca7093e078425b8cbf04b2043419684bb197a020c737805b0de61e2437887a11c5a12fc66285cf03ee330c2f68261195d07de33793aa82770464653832d0066007c025844f08a2142c2e786e9197e04ec640825f1d7e040c655807903a609b40ac8f21195d04ee0fb8cb30066113c276850b08a20464653810d03c204ec6f9870502c232d41fa8caa8e0b39742e78119194e0cb495f8caf0be617e408d8cc5195212cc82741f78dd232fc012802b009607dc0848163280d1ba612c803308a2173c22784ed0a160464653832d021a07842528e6f00fe322c6548caf023617ca2f8c5f100dd18be7c285f1800e096a1d4c8891ca507de08c8ca7021a00cc0fb8305060e0c0c6578cb71962113c228850b0b9e423c159c705212507de08c8ca7065a0434012802b0096037c9f280e1020a3204655816103a604d47288df300061b6403641dba6fa32ba0cac35f04b50466196810d0066045408b8119195201fc0ed81f70be233141848315061e0c4c6598cb7196232bc72e83a900ba1ba40ca8cbb0f9632f484d84ab1c8506560ed85f1198a0c4c6578195061e32c410c832d061232cc12e85d519860c5465b8cb5022a32a41d48e5d05221cd4656419583b617c46628313195e017408a8ca9062a32dc1878cb1075208641848cb31cba07dc06e807f065a043401987291cea399c3878e6d05660654254861f0c5d1ba60ed85f1198a0c4c657830f196208641848cb31cba0c5465b80dd022a32a408c8117065a173c7b28cbb1dae1c5412e45f183b617c46598303060a32c465786e90e521c4c2e78e4e8e271ba439481db0be2) (ReplayFast.packedGroup 6 0x142c2e78c8b04c60d7473f8cb6874f12f418493e4855f39fc1fc41f789463bf208cccbb195e046465682af198a4edc3d581f682330bc402f8259093e009402593b5198a12f465e808308020e9c98286f10f9239b42ea8e2d0da639ac661843f27a60d742f88118874f009402581d703c232ac653825f07ce320496b876d0ede38b436e80730be2056427e42af85e20c6425e8cbd0106096424f80dd00963744640803f0af63a9c0eb8caa81a70c6466284bd197a1004041821300be096424f80250096095c10d8223195a32c417782cb0cba034c3788e6d055e19d439d8e6b200a10fc220862327a6145c28985190f72329c1d393fe8cbb037402585fd1dcd195e65986751cba12fc25d8cc5197a195c10d8223195a40746584657897632f425f8cc51cba009413985fd0bf650422fec1e103c650022fdc05901060bd424f8eab1d4e40ac01c84051bd517ce1cf8f88856709dc65686db0e8600942f98cb70bf6329c1b687cd0566075465545fb8da617cc65b8277195a1b6c3a186ff019a077c159835d06de0d9409c850b0a224f0a159c0e101960acc6d884a51962407c8a18caa8be709dc65680e106d236c42c5d3f519611626070806e8a4b0bc472e802500961b5c73a80730c5e056481184fd86ba053a23cc4051cba4f242668cc30ce6448466244118b46172a148ccc309720fc46598e5d196a11e465584530196040c6408059050a32bc1788291195a1044660816d09fa01cc33386d30c3e39dc8028cb122820a5465e441182063204656803f05e2032c23c8cab1cba12e4012804b23fa104465d85890b9e01bc333861d0da6187c2d18e770a4a40146538cb11c9a45040418cbc8823179c6ea91210c3a10442e5452582f605440a7851f0a4a3a222c4c21505e23974012804b04ba39143698e9502b205849fb8ca706d6054465b850b03aa0f8a27eccc30bce32ec2e78453020632041f88cb3196a11e41428caf05e232ac72e816d00e64afc27e86db0e3e02fc3a1831b078e07ea23cc10708a712e426a4447880a44821f8d39919850f9e012804b0a1614340a8817519810f4e1f88caa86f30cb46404311804a012c0a8814f0a160d7435b8ea90b160f4c1cf856106210cb60758cab1cba0fc465942b380b236c43328cb1195a020417c803f0fad076673b81d9056632c20ecc4ad1cd2088c04183191cba0cb413d8db106f2341465387c903b232a41758ffa865b1d942e785ed0cba32ea159c621056639a2188cdc119510ace802866c8537012c03286db0e86159c06f8ebd062632cc6628e5d20f90a560eb904a8507163c10041638212058a09dc605195d009609d8cbb095e00920fbd2f7198504661498c80804b0a5465780251cba5032012c1f719520094141835d00620a54657831104e639fc65880810b9e046465381e1027632ec02d832d1d921bca141c295195e00941888119194e078409d8cbb0a3207dc654811d02360cb408680311e221c243b782831cde02040418013196232f422383b10b9e458c139863506f61a4a141c13b197639742c4829b19660f9c6624025852a32bc09d8cbb004a00ac02582830566038412c8e5d197e32cc0b18305198a0a6c1f3c5d10502330a159ccb7056604ec65d810d0232329c1418f110e121dbc3818295195e078428c81f71952046c02d832d006239bc9cb80131962111c18585cf08f209cc6628fcf0d6e2332159c283027632ec0868119194e3c44384876f052a32bc0f08519065a09f4659843f1cba004c7374283852a32bc08c8ca703c204ec65d8519065a0d749be8cb3196a39741418277190232b401f806f0dba114c753876f0b9e434a14ac3e7196604ec65d8295198a17642f9813b19760464653810d06060c1c6588cb706be0acc78845f38232329c2f985eb053517ce09d8cbb052a33142ec8119194e078428c832d07c50a561f38cb30232329c0f0813b19761464196810d0612162423c8e6f052a0d7c65585e187d632da23cc1f7195200cc0188081010632c423c8cbc852b0f9c65983090b12046465381e1027632ec28c832d021a1da40b09311052a32021f3c119194e078409d8cbb0a320cb40868e5d07ce320412f8cab21e6330c2f98cc50bc2503c3b445e1806202040418cb1197a17842fac633265917ce72e8119194e078409d8cbb0a320cb42f4c5d907c517860fb8ca9027632ec08c8ca7021a0e7c1d88cb706be3c443a88f8887cf397408c8ca703c204ec65d851903ee32a4196803300620f8c2ec8cc507ce02040418cb1197a0c3c23cc4bd0c660b1c0d2847887cf0464653832d03c232d409d8cbb0a3204343b48e6f02c20d7c9d08caa87c73e74981844683ef04ec65d8119194e016c196807f03b207dc65783e719660f8c72e85cf0a3212bc379876f1c110f9e2f08cc503ee32bc08c8ca703b201fc09d8cbb065a0434012802b00960c242c483e701be4f940828109190232ac65f8161094632d4728835f27f10f9e2f08cc50232329c0ec807f027632ec02d832d093e12f43798cbd0ede0f9a1f1c5e1198a046465381d900fe04ec65d805b065a32cc72e85f50de61dbc1f184bd197a0f9e2008519087d0f8e6598119194e07dc65785e906be32dc1ae83e7031e00cc00f80250056012c2f98119194e012c2f08cc519660f9c2f4835d03ee32bc1af8cb70056009406f8e5d03b2))) (q (q (ReplayFast.packedGroup 6 0x22408c8cbf000e32ec033802700960864228901301be113c65b830f20a9086602e8c8100b2009c72e80cf195e0bc40038cbb097632f4825873d023232fc25f90011989030e08c8cbf01a6001c65d8027019e32bc178805d1902397402c808121b639b42e786d7042a32e420290a70186331210ac04127a104660038dd31975034e24f84a52815001e012804b01a602fc00381190a1605440c2815681a7033c65780d3197e076c01382f100ba320472e86bc83e705d40a841db8bb2076a08cc00700c607cc2548119197907ce0698cbf004e033c65782f11cba0f8c2f481db8baa0a44662411981a632fc0258e5b01a632fc01380cf195e0bc402e8c811cba454c6628291061e17546588e4f0e6239143b786d3088600247c24007804e033c65782f100ba320472e80070b9e12bc35e4007994e009c0678caf05e201746408e5d00b2046466285d9096217a44578e2b1ca61f24003813321d904660698cbf004e033c657805d19020a442ea88af1d09034e21e8027019e32bc178805d1902397402593b70232128c66280d31962022418780df00c6329c0f087fd03b301643e48e6d1d4e3ae43698e75000e01cc099825a81a7033c657805d1902009c9db8cc5087a04640698cb7062a07640f08ca71e92021c0f941d9819e32bc10c808109460174640802705e2397402c802500961f247368eb90da639d4285807304b6056409981d881a7033c65782190102128c02e8c81004e0bc472e8059004a012c06987c91cda3ae43698e750a1601cc12d815906be07660a88ca681a7128c02e8c81004e033c65782f11cba009402581df194e034c12d87311c8a1b4c7c28073001205640a8850b1eb9034e0ef8ca706ba4eb2067c0270632017464080d3062633140ec8cbf019e4e9c65d40cfa746034c013830b19620bb472e805d1902330c0ed826d195a1f1406741db807e0b2c87e806e83b3034c1858cb1062633140138e5d00ba32049d18cc30ce24ea46568e35042a187c3108741197a1b5c9048f871971033e10d802700ba3204069830b19620c4c66280dd019e01940128cbd0c420a6c7c38cb900ae00dc202840b197618fc2e8826d17e1034e032804b01a632fc72d8cbd03b6076465d41db81a632fc032804b096e037c0178567198617b47ab41d98952020c0698cbf00ca009c72e805d1902076c6618291198a0bd40ec8ea7007e19b20ecc05d1902009402585fd03c6078465b8ca703b2053c369825982b201ca0edc02700ba3204025856701be12e466285d105ea3a340c0c1db1969034e032802706320174640804b2746330c2b380df0302195c65d87ab198a034c25e8273197a0d742fe93dd0a321c5c96b80050ede1b749e8418180ba320466180271cba00940258259197617e425d844d198a32f4137826902ae06042fd42598b9e017464080270cea39743d58cc5097a197c65e8eb10eda1d0c987832319620b24703421585de478a0edce570303078465340279966009c1f84177a7ee32aa05cc58d1e864f42013c1db004e159c02585d30baa331465d802d86123be2013c02700c601946538caf005a02e42f588708173009c02e8c8100ca32bc196835d017232b41448cb481734da401f8e38805b32d401383e500ba32040328caf00c60cb46538609004a012c65b92c703be18149fb83d2804f02e4662856700ba32040258027195e0bfc0168ec101be32c41bc83071c9e32dc3968e450ea61e7c369807302b20c4465381df06be12cc1d4402782ee02e4662856700ba32040258ebd004e32ec13a8cad065a0602013c49f060a159c012804b0fbe12ec224844d197e32f410a80391bd609c401342158106017464083050ace012c3ef8cbf0cde096402c93d10dba1b5c3c487f9099a32ac2c68cc10aba05d465381e1036e17820bbc17703b5060602e8c81007e127c012804b00de1b4c3b28445282a4f749e941778172331402e8c8100960bfc0168ec119620de47278e450da605dc65d84b10d7905de02e8c8108c201ba016c2ff0ace0174640804b01ba127c0bb86bd19761f7c25d8cbf197a19bc9d8802d03ba078c10c8ca9196e32c41d8903b042a32b20bbc05d06f102e62b3805d1902012c0b18309197e037c12c849f097e12f465d8cbd1d62020c3b68e6b0ede38b436e8f93007e32b413a8caf00ba3204012804b20923d9c0398cb706ba4fdc4b0405da79a4ecc9cd8cc302ee33142b3806100ba32fc081804b017212dc06f8cad0e524e6c661867105da397412f8cab0ba6085412e8dff1cea0b2c3a08cb10fea0c3465b4177a736330c2b3806100ba32fc081804b017212dc06f8e5d06320094189830f062a32bc6588cb7276632b414f87330e6a0ab41ae835f194e05dc0a7417d8be6069a05cc05d197e040c9cd8cc30ace097c6558061009632ec05c817d198a12e406f8313061e0c546578cb1196e393c73a874122864faa0beccbb00ba32fc9cd8cc30ce24ecc65686131db605f40c040b982064e6c661856700c2012c2ea85d1195e33141898e7a80bb1ca49cd8cc30cea097c655805d194e02e43a287890ff102e612f8cab004a1fd465b8cb502ee39e202ec2f11cba4e6c661825f1956074c02e8cbb09464cca02ec0b904be32ac0e982f100ba4e6c66186751cba3a8205cc083197a01fc6548081196202e412f8cab03a60bc472e8de70f8a) (ReplayFast.packedGroup 6 0x173c2fb8cbd1efa42dc91d4073809632bc0048ca700ba32040138cab02c2001400380e1004a031c65982ef05e632c465b822300e6030c3698e471951031e0258caf000a00246538007018e32c41b9831e818f031c65b804b195e0024653805d1902009c6558161000e03840128223018632a43768eb2818f001c0848cbf009632bc0048ca700ba32040138cab02c2001406080bd01c21bb403686d315a6433a061d0451ce23fea025ccb5000a0bf465b82f10589009e0028007020a32cc1798cb705de32c417a8cc505e232bc0608009194e004465d80270da614649f94027800e0414659800505e232bc9eb93ee802300141798cb705de32c417a8cc505e232bc9df8dc2800b001c0088005094a407a002c01100ba12ac65e8cab095e32ec0048ca71902031c65780050da61bfc7228de70f8a142c2e793e90fb5001665580c7195e0024653805d1902058406180070216009c00884af19760384036804b000a32e46eb91270b9e142c95f8df30fb5031e9f78009194e01746408161018632cc00380e11d2a162c36d8743018632cc0138011095e32ec00380e11b62370c2f68cc520fa330a061c011000e0424389402780220d740138caf094a0024653800700ba320465f901f021232ac3ec8cb2804f0d742578cbb017e0024653800701c2017464093a9195a129480f8cab02c23a5436986ff0272142c259938f19890046008805d190200246538027196a05841d6402780220024653800701c2017464080271966030c36c86db275e1c7c3a18cab0636074c1e38cc68187001c070805d00e63202013d3f100230024653800701c201746408cb703be004465981051956058409d940d0023001c070805d190201640048ca7196e077c0088e6d1cea1f243698027195e0d7c3174027804e00246538cb703be01746408059000e038400887c90da6012c65c80c3007200fc656821b000e032c06380c500ba320401282730b9e00dc9198405197a3a3465d40c38012329c65b81df00ba320402c800701c200443e486d301a5012e02e8c810082012a008c027196e00246538007018e00940408083000600446588cbd018632b410e92e11972012c3698e45032a4ea4657404b800e038402e8c81004a012c10a806d203e05da061c0270012329c65b8007018632ac0678caf06be44bc72286d327ad033e0038cb7004e030c655901f00ba320400180e1196a0a1466186752749030e02e8c8100fe32a400780030012329c0ef800701c2009402581611ee23a540d886d30db2069c3a786ff0e3e0e7c3ed94030af20f42013ccb7004e32bc06180cf1972001c007800306ba002465380cd01a61b4c37f908f0a163e647888cba81a701746408589000d033e061800f00060d740048ca703be001c070805d1902033c65981051956058482d806c819f030c03f8ca9001e0d740048ca703be001c02e8c81004a012c067901f1956058409a8e810e0e06c4397817c819f001c0708cb5019e1b6c3a182850641033e02e82151901030e1ae8009194e077c00380e100ba320402c87c91cda1b4c38c8703019e030c10a8cb8819f002465381df000e038402e8c8100b200940258cbf203e04246558cb31d3a392465493e3198d030e0048ca703be0174640800701c2031c0628025196a0d941b780b9195a00fc75340b98436403a013c009194e32dc0ef800701c20174640860506ba00246538cb703be001c07080cd00ba32040b08cab203e04146598027017232e47cc8cbb03b2000c0088f4f1f0902e602082151d4e1b4c0088e4504b5009e0038009194e095c65b80e1004a012c28586ab0fe2098c1c58ca90b9e0d0483f8dc08013001c1978027001232ec2918cc100ba320465980b9195e001c07085250e3a1e0c0618cbf094a163426384cd08f24f248158673220e330a061c027001232ec2918cc100ba320400380e1020e32ac0b681d70505002665980b9195e0bc4013850b00121b4c3b28e450186076c12e80190885030e013850b00121b4c3b28cb3017232bc178805d000e39140128cbf0216128c21f801904b60d747438cb480130174640800701c20094025800904b2053a004ccb3017232bc013850b06ba0bc402e8c81000e12bc06181d71956407c9e8862f00123d7439840c3800e038402e8c8100b20f8c0ed80c3197d02e6012804b017243e40a740c39d72000c9e840b99966009c00380e10196031c062805d190200940a280c31976148c2938529198208941399017089617b46628037198612cc01c86710172407c92840c382b2001c070805d1902030c36980728187009c0ac8cb30a16001c070805d190200943b28cb50f9a05ec13b810b25ae33046568cbd1d2a0acc2e78445228a12c465c8cc524120c743198cb0804f009c65d80250096055c0a88159000e038402e8c8100e64f843694027804a012c0a893df004a012c0ab8151030a05641ae800701c2033402e8c81004e32fc80f810919560634659836d06d60dc41b38caf196e387c17881d50b9e4eea013c0250096055c0a8818506ba001c07080cd00ba32040138cb3020a32ac0c6827d06d60dc41b38caf196e387c17e81d50b9e0ea2013c05d098600940258151000e0c640b9810a800f060406980071976009c0678caf05e201746408e5d018632e40208ea71112020c9ae40c3800e32ec20280c31962)) (q (ReplayFast.packedGroup 6 0x2db219ec3991eb63f6402b83991c1e20147f7833f067a1ff443e80368ffb0e647078fd91fde1a4402b8ae514360c2c1e3899a86170e6470a8e1124ee082c0e68ffd06150cf619e8fee8c4b189433b44fb824a13ea3fac47f0f9d1fc624a8f788fd348646368bfb18f51f9e04391748963155c5d58da4886f3f2c71e8436888b12c422247db894211fc26389d701251f666d985068faf33bc953441f8ece1d7420f47d589e213bc01b47cd9b4e19cc6bc44a7894e19cc26646138b46184c18f47cb8d32190c8e087bf1df60dc43f587350d9a03d433b47bf8d3240a23dcc0d3097a3eca3d8c31910fd1eae2d191728f430f041de89948f3f0f1457f478f8b620ae431c478d85760b9a3bcc15d06591da625e88ac8ea313c408f47458b563e547b5473d80fe3ad21d7c1ed075e211a399c5770aea2f2a312c47d0c491ca68438fa524a91c8e7e98a3c8347068c7f6471789d214ba38ac04b0c3a3692303cde70c0d1c4e0bd88ff0252247a387c3bf12f91c2e2538eaa8e0b31e463f860b18e1151e619854718d11bc62d48d108ddb00f4075816700d91ba604082ef1cd9150608484d486d7142c4998be30a8225021afc36b06bd17662ec8ec325ad1b4620c878d03091b0e4998bc88bff1a2c34785fe8d7b12643f384948cdb12f48504667857216c4949466588da3e0a144c2890c0d19769a2868d1f91195e262867a8c7f16842e5462f8a9226b2311c08505c5048e45d895513ba048c56c46218296047a309c6611f05181611d8247006d17f62fe934f024a048c56b45fd92a624040948920862746b455c42fd8a92301217cc2fd05f2353a139cdb104e60c4c8de45c98d161a442e445fba2c20ef41e289a48bf318445b383c1136917de08b90d88be728cc1e18aae8bdb17b42aa85f70aea17ca2fbcbbf0aee2f2a2f9cbbf0b022f922f8c0550a0d17b62aa8de71f6e110a2f5cc1518b506561a28194852307441484271808209c22f4c0e726411786040934088f300c423c45d98952431a2d6c10908a516ae2518f30874f022c1d341f383ce07ca1cdc39b1eb5088611093168b1700ec99745318aaa14c22c4c6a70b5515ee25e915c82bf057c96d45258a1a4b6228bc1b325a9081e1c982068a2701f466641af83d606ba27ec0fd26b113261a290bc88f3007c8b84461803e3bda228c6971615112e1a19212889310147b14443977a2f642bc8bcc888343a490a443d99920a9221dc0f91f2d102e07c911687e30154203849108690f9e18786331f590f960738e5f011d0f8e21d85be87a710642a28f12875b461435a43a98c8248ba1c2c6cd032d0de61e5919686e70ecc42a924286e3409c358436f84de469a0bbc17707010db619491ba86d70dac63a865118f50dae322864b18e50d7e63c8c7f0c8631f2196c07d00b2038c86a43238ad611bc0cd80de864316a42d682c6863f18f431b830f0cd50c761de89fc845b0afc11643159a6a344c0b08c9286230f044b8430ba542060a183c3d506823f1a182c3bd144d0bfe19b87dc85ef128c26442cb808e106c9868090858b184460142b3a5222eda156c1d303f90a6e0b48f0c8523059c94740a58b46033c2089079043a014c17080a485133d7c227428595622a9c20c8aa88507240c14181250252246a141c94d02462b42055c0f9015502fe3229234816715343c787910eca1c7421f80bf016607f213ec4af0b1e143421f93670a9909de3b386d5087e02cc0364271a5a639cc0a1426d89564062134c0530395098e1338dd884bf0e5413583db183d097671191ed0769096e7e8869284b318f417484bd2145089660a8c6883bf18443a541d985760ba20cbc4c50ced06561ea91cd022a0e441c24185883216e20b7c6b502de1c2c3f64181848a3d320bdc17b024a049c4c9417b93b2048c56a41778116019418991ce804b0e040ca81d902ca09fc012819503b205940c2838100ca05ec1fc850303ca06040d48dc1070a070c7fb86a9061645049838e5904f246e40bb4025830a0d141c286a9260e06540ec8165003e00c4045838100ca077c3918197033a46c410681c304fe09ac13c8e5901be12f41758dc9044a09640128177149e33cc66b425982be05da112c1771a2a2b6c527422386023ab20d6c575188d06167e78185035a060210dcc370af2312a10ccc4d187231620efc3810e46076e0f29346832b06540ecc1ad0302077a0d6d29501b607940ec81db035a0d040efcfcf0ab9076e0bd81cd2146141c2af41d9868a3f8c2ae419592ae06160bd897483030d046204165a5720594675816b191105960b2815f190905f64a289470a8a25220bdc6890d220e120bbcce31b3e351c6c88d851b4e35e403e82d900be0c040f187c682e7079410841578c1616643d840b980ca02e209dc2f721b504e6238863682670f2c19b81330a861b4208cd34905ca19043ea410b877e2a62069c2bb0c79033e236863c814b029406580fd09ae0b0a063caf9006d030e347868707050306124917e813f12940f187c880e70c5481f405d81e63d2a025d035206e44cc5ff402780aa48ca008c6630cd612f431e4009810a027c686400789224162002c005009632bc0038cb705e65032003c04b195e4df4039835d009632bc0048ca700ba32040138cab02c20014060800701c232cc08582f505de00446628cb119760a446d88f910c12) (ReplayFast.packedGroup 6 0xb345b783bf073628f2166c2cd11120efc1cd8a7714690e6e1cb8f5a859b0e8c16683bf10d62ee41cd872290d70efc435907b0fca1d344558b21113a2c8c5db8a2d066e0f2c1bc917d1b7a2ecc5938bb4964341ec3f287af0d2e0efc4808fdf082e2c845d68a3b174a16ec5f04bad879636f4320907b0fca3f7c34b89010e9a0efc1bc917d173647d451c85bb17bd2e6e34d83cb066e2e845cf93490af20aa45cd91c507552c865908a13014641e44388b2e915741ec3f2874d11562fac5958a35066e0f2c1bc917d1b7a2f9c5f48b278c824d243c78c2f05521ffc1d5809d233921ae5f78b3518022eec51f867f0d3a2ea435787e50f5e3f7c438841709ae2ff2166cb6716be486c588869d16e22db483d89010fca2d743d78fdf082e135c5b582cd10e2286a26bc4d70f8221ac34684b921990e8e1d188bd07462c9c45ac8890bf222d2593c3a3164e486c1e089ad22de26ca593c3a3164e0f044d84b27874617fc34e86af0fca1e2c5af899b16c60f1c9c28a1b0736249a456cb71078226fa2ffc8ad16210e8e1d1804b11120b1462d8397164e17fc1df8f5b147917fe1e58337077e1a8c1cb86090d6630ec3f186410e9231a41b0861104ae28ec2ff8ff0964f14dc5dc820b18b10e8e1d1856398062f5c2bb8be28747313c3f28c690ac60e8c594895f0796486a1d1c799164e31c41e583bf07462eec5ec8a3f1f3e3f7c8f88459082e3e2c5d44563989e1f8c3a4856316521a7490d833706c604bc29b8bb917564bc47f74563989e31a43f28c71077e31cc5d68a311fbe0ca412288350ac531ce1cb8f5b147e15dc5194c7196e22d8c636c57716c92c9e3cc8b2316222c9c5908fdf077e137420b88b9142531a65f78bcf0aee2f6a62dc87d16550b165f782c5180131660e381af030d313e3588dfb0d3a2cd2590cb23166219fc5904c4b8cbe198406f46078c0e3e0a4b8cf5f1be122f645e8b6e8bdb25c42f64c47956626661e18a36915b0f044cc431d863a22b2599c3c3145d2c9659985431649310670e829c986f105c8184ad389c22b4a619c9bd11ea152c4d9425189864af2120c50706b2139c2728251048200da602c1e702a92fee0cc8324979b3f9428184e708ad2ef65de8bcd08fe11f466e4bcd9b16120c66f4bbd99c2365c2408d8c88af115c0e54b099fca140c28484e709ca10d4584805508ad2e762369062961f07e47124b0b8c2224fc2a58be0961349f421a48ad915a286a57cd257155d2bae844920117e10a8e151829f00a23ce2444c88916dd0a263468691051122ee45d8b6e95b704948ee49fd878a26d24f1c32f13c525c61e283c713f917b64c183c312e1018603085ec8fb301843ec47e780c21f9a3eac0610fa91f5e03087d68c0b0184302432380c20c8a1b9c06106e52b5e0308b0895a70184587425b80c2096a004c06100112b460308e5a804f01840134a9980c2403a534c06125c1058e030816280e7018403940c780c2031a52cc06126f1291e030924a944f018452c4a0780c23eea4f1c0611da127760309260864b018419249d980c2396239cc0610e7126960308d0c932b0184919497b80c249921ebc06107ad25de03091b092eb01847e8496180c2385a4aac0612485254e0308fbc92930184760494780c24102490c0611f35037e03080de806f018401b491b80c236ca438d08120d6105c1178870824b04a4092890e920710644d5486b88da48fc26b456f9ed215ba3dac06101463fd48658f8b1cb2072a2ddc0a30fca3ee43d78fdf09b21a0420b856b0b76432c232822f0a820baa33fc61110d516e6340818487a710641e9867d0cfe1ed42dc4901a3e245a2466c54910d5229e453899a917b0f044de48bb877a2ae245cc0a31f16072c22c91d8916b0f044dd431d877e0c72456c3c3152122a61de91b2914f0f1454848a1877a2ada44dc329106922265b3861116d921fe05182e88f671b343d9867890fb2cc43088b3290e3432c7c58835021246d2435d1f1231d218e1de8ab090870aec90280d2901722f453447ff80c21f5497180368fdf1a4c367c0611dd11b0e1e289ae8a531164242450180c2291a04bc0970f190dae1b586c288af313c0e643578846140206bc5290d52115a06ad06702a1019e1fe841a80c71f1c33b406180c2019c0318357072e035406b835b89c214d21abc06100ce018c45c80d709c20d5c06a853486af141c20b835b045e0e34126886311521a7481888b480c322e4030889b073a0e5c3ff88430d9e22842af902080c3018c03088710312060c2ab820b10161fbc1ab886a90e3018c030855f02ca1ffa435c3c510850d6690e8358900b20141ac47ef80ce018c87041318262078c3f746d18a9204943684855894610fa41ac0a305d502be057806c904b075c0fe470f8c221a741b8469ba19a1a343e046038a86384a2f6c6910faa0eee15f83ba867f25dc8f08a06867b138c6dc430b92f60f14505423d8d260ecc9914065873a3fbc7ec833d104a417c70a8f5b0d221a2c347833f045e14dc2aa830b047a17b4453870f00ca180c34d86af10aa20d234dc69b0d3a21aa42ac7e50f5e47ec2df4835877e20d2301c6090c06012a185cfd904960e747ad8fef0d222b941858311067920967f788058d22140a188c3bf06211ff631b863d061e4c8a387c3c10e1d0cf67f78691067a141a1cccb5d098a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1462787eb02620acc3d989b9078a0cec55a434983ea4e1a159c2c50262061462787eb0d9a0194159834906b20aec80388cf1e6a190432f86611e6e46441eb846b06320ed41b983b88693019415d82c50262061462787eb0d9a0e644678f35023219048c8874b06320f243c683b5077247240298347069203243ff81a8873301940c282c5189e04c4159835986760b364db83c515650ace3f586cd0fca1ebc3258ff30f624642098c185189e1fac36687e50f5e1f8c162869700ca0b34159813107322fe42cd902f20d6105c1178359156e0ccc1cd86c48733063c5f98e7d045e4b9a098c2b3026214dc1cc937b0416140c0e6850909ca0e8e04e8434873314dc19bcfcb126504c61598065030a0b1462787eb0d9a0b3419b818f0fda1ea43f586cd0fca1e641648697073e0ca419d8399074604c41058e11217e09121d1c0a3106a289c1178bd32062371c20b868111710e663f586cd0fca1f0c3d7864520d602fc52293830ced04c634b88b311622f7c5d18ab5127a15f40cb84c5270e0ccc3278f2b026238ca19bc2b300ca06141628c4f0fd61b3416682c90d2e187419b81b1189e1fac366869722722bac33191910e9619dc1e680f5229e0914708831b0e821cfc36b86e1042a3c746528e2119d10cde194906f223608bc123823b2062246c8fd42b3830a313c3f282c500ca0cdc5db9199176e1f0c3d78fdf082e0acc7c580a308b20e645f9818f17f241ac7d1822f23d10e6673e9073045e07645fc4337830a313c3f187f70fd60b1403283371772082c1cc818f0f66466a1cccbb90c3a0ca41ce83f91a760f248bb858f17b90cde0328185058a313c3f586cd059a0e640c787e50fd61b343f187f70d2e0ca419d8337073a082c1fc83c91fd62ed45ef8fdf0aee47d42dd8bd2866f1d1c3d7833710e220d45da8ab5127a08bc8d04337866e2ed45d7927517310cde3e18fdf0cfe47d4142892f1132225c05f8a45066604c41778336831f3cd40c743998c3a0ca41cc91390cc636bc6d4839d0abd0e6615d911b20e208bc73e8bb30cfe2e82166c39f1662218443282cd23221d2c33b82f301ea3dfa162c18500ca0b1451a83c325362ac2162c2c5136a0f14558833b86760e5c7f8418f8576233c56f818e858b2f6c2bb8579179e40b45e0418f8cbe19841eb8aef01bd06160328bef058a0d8455d8c01166a313c3f287af07322fdc3f18799078628fc199869d078a26fc0c28bbb031e08bc194911b17fa166c81786c5082e0e6e26c8506831f30041e18a3f206241ac20b8bfd0a0e1a44271818f17b10e661e18a3f073e3fcc11787cb0652446c5fe4185878628fc0c28bf7073208bc194911b106a2ff45d48419205d0e661e18a3f1b8e40c48358597082e10645fe8fb3175219843da41858b323fcc0c2822f11362ea20c7c8cf057616a47e2865f0cc23cdc414818f08b2137c5e54361a536019219bc3c31bf61fac366864500c61c3a188c15b1c6d0b36320864b0c8a2cb44678b2e84af477c4d64245888615dc2c08bbe80cb01945b78133877e0ef451e839b157101960998065048322a44534065826622b4433869d059a0194120831107820cdc1e589b5235637ec3f1874906c2095c1cb824506630ca497d918284830b3403289270746090409988ad11120b3403289271bf61fb43d487e50f86266c5b68b6716ca15e40fa85770d6e2d849c38b631f6e13845ae84590f82294c5b54241826622b44448867059a01946fd87e30e92266c1e38a1b0d3a0e5c12283291c02460c1988e21188104ce43382cd02660c7412083bd15762ac455b831307320f2c19b83791b7a45f483d8ab30c822ad43f293490e9a0aa41d58aaf031e15dc8958aac848304cc18e8867059a2d9c5b8888904810e6629b83988747152c5b243999612028c5e642419bf61f943be869d18da2d8c2718b6d0a0e105c818822f16ca0ca48c18835011a2d741cc848a82670b34433869d074604cc12083bf07c614dc402850916122f341178417014640c451d43e387c60e6c51d43e387960cdc445834d0c2241ec6de917d0fca193c3d7874d0a5217fc271912b1f6e141c0c78407082e0eac2df83e3042e0ac44ba87370072474a2ffc39b146114a62bb839b146509061668867074604cc34e8b6d1112090429b907b18da1f945b187af09c6141c20b85fe84832014284822f186d04ce4458beb16ce0efc1e58065146a24e41208133082e4bbc5e08fcb0a6e2f6c6da8c3b0fca190432285770e9a1df45f48bcf173614a47db43a3859a222c433869d16e22fbc60083bf147e090420b83a32061219e1668b11077e0ef45098a8500ca249443385371f962c92433c8670482105c59a8b2b10fa41ec3f287af0bff16fc1d1c22f1f4d0b3616688bb059a0e8c1de8abb15522ac455b8a850d2e0c4c1e58a9f12020de46de917d0bfe2a9c5598641156a199455645ff8aee2aba1d1c2cd063a2d9c5af8b6d16222a445b888890d460f146fd899b0fca0e8c5b1921b0f8624047ef8b5d082e028c7c5907908b22dac3228a5287471e6426e8351082e106445c8b5c859b0b3445e82cd116a0b3445685ff074621ac1e089ad137626d48ef83cb0d4641ec1bc890122fa36f43f289b90c821d345cd486b915a2d9c5af8b6d1336486c33f83c720f62d7450d87e50fd63f7c20b84d716d61ece32287b2859b) (ReplayFast.packedGroup 6 0x35627685fe80ef0a7c03b81810c124b9406a82cda4a62ada14fc58909f60a7c307834d00ee06043048353084e4a945e1845117ee180c3f187f7059a16ec2d1916b133116ee5fb8bf11fd616041e48bd1216216f22c4c4fb053e183c03b81810c120d4c21392a512760d341e183bd10c113ee14f860f00ee06042b3858906b22fdc877842f0852109c4b085bb09f62f442bb8bdc8b770f144db429f830218243e5829e87370d341e1830a853f0e6c14f866300ee06042b385bb17f230043288683085e10a42138ba512c20f144dd84fb17aa11dc22d83911b391a0e87780768b770a7c5f944fba106169c39c43cd89ce1c3a1cdc39b18010d4e03b922d030108fe127823f0fb10a7e03b81810c1203562d08589253e4a8a03bc0d5053e1ff40c0835303024b9414f80d50ffa060403b880486a70e443048f410b461aa413790bb09921014341429f83021fa406ac0770302182414f860f079a03542d18fb122d608bc27d845106a60f0c52544fb8302182436280d5879a0a7c307807701aa13ec6168c190af2309227dc1590b76114435987e30fee1f943c58e1b077a114489d8bc317ee2f445b486b909f60f2485889b681ab03541e6c29f0c1e01dc0c08609078621942d1916b146e18242d183cd1e8121961de83c30c1e0d340c08805226e21861ca82cd146e2da4105832907aa0fe2402c6090d521684137922f01824894959831d006648aa1a9c1270a920d4a14fc1810c120a7c3e5c5a322d648c2362cf410b4601dc1e6c6a904de42ec20292a2853f01dc53c81810c120a7c1e686c50a920ef41e28e1b0f962e4c4f8936518a91b1603b8c31183615e461343cd853e03560ac80770302182435485a104de48bc85d92b3097e0354993836e853f0a7c33180771b6e300449f855717f246341ca8da6858b1f542b5429f80ee06042b386090d521684137922f2176402495984bf01be0c2414f86c506820f3214fc6090d5209bc85d85a10ace0e54162829f0b8b171438747fd8c1e06049728ab28fd34b9455b47cd86823fe23e5c6990d661f943c5812721820d4c20b822f0b991ed650483bf078e2a7404c898e8f630f0c1de83c5144202644bc479f81321d461df8aa08e8f0f1c4c943ab92ca309c2a5895083470f0c1de830b0132289203bc18106b201dc2c486630ace18242af8bb903461a342d285ff0e1e254c26787471e9a0eaa3a3c60f22762f745d084c51b590eae5dc855f0cc624fc5db8ab718022fe4093918d1a11068e0c085890c1245ac1d5824d03450eae0c0860922d616247a681a286b31aac2b386090b463ec47a083e122d647fc3878a69153210241a087fc80ef060403b8249049a16240d1c3590c1e311a03bc395028a060430485c7252a0f242c48de50a6e169434785cd23fe1aac2b387511eb200dc03b874717c20eac6004077830218242e3868f248e09ac1ca8145252a159c84681a301be01dc1f682a68ea3182403a90d1054d1d1e307913b18762fda2c4c6090b4209bc2c48e030d051c3e127823f006d1a0e2b3860922fe47fc127803686a71acc3f2878b0e8e1a0c1a946c58d524acc99380d526950b8e21282e28d03168430485c686cb0d941bb818887c3168c701414182820f841c0466187260f740a083808cbf277c4e845ff8d564ac22e2c4050b8917e68e482e68be7159c30485cd0b8e10bc50345bf884a17122dec3bd16d116ee2dd8c190a8625322ddc5490a76256a294c3c513411406274819a828f051c845432189c61a4a186c30d0641137e1c1838707be3d2226dc69106ee14d226bc405244510ae281891b08561422230c4611226150c56544618a76152448a431388b23eda0c0c04b08c206041c6831288c3063c1de888887c70d041ea919523990f361de892c87970e4419783f8876b0f14580438f876a26341de89a0858b0d1495541818302317c3078c5d071a2bc40c783bd171906061c681808497067c3a841818096060457f818f058906061c6818110c622220c0c18107aa42c4307818f18d615dc628418f87aa0e448e54181849627ac0c78181078e29ca0c7c18f049726d41e5860f079a0e3c0c0824b078e29c21e6c3cb0c1e0f541c891cb078a2bf2125cded049606041a085670c121aa4137838708c2140456b8f5f24f50f2e4da85f907822e421dac3c1078a2a6a1b0c4c923dd0b8e4b087d6858b0ef45c8418f8f3e27aa098c131058a019494d83130c2248c40988c5b058a01940c2929b0626184419d861106c22edc194804b031e0b8c1058e11217e2f1c2c08bd485c71fa42cd861117c224fc5858dcb0f4e1f943d787c309b216f4283822f106a2e941da809d05c63f5c154928917a90ed60109315132a418c1d5c57717a90e6e5f08579178d0d86308804b23320f144dd818f0fd2166c3d384db09ba2f1c8168bd486770f144dd4131826201941b0835906760e6604c85ec86b32b7451d433b86c2061462787eb0d9a1f943be8131058a019419d85ed06b22e742f992210786493a1acc69706b20f0c55385f3032e1314320864b1e56311c16d848708b23e0a1acd2210be50cee3f285f306e60cec1ac87e5145a3f7c2bb841709ae28c21b9cfd307862a7a1acc3c315523f7c20b84d7249d0cee19d83c3154e19fc554433b945a19fc51542b38f9a367a098c06502620acc4dd83c506762ada159c065030a)) (q (ReplayFast.packedGroup 6 0x38149388925019603741938613000e265402881cd13e30fd414e49ed88224ddc0d0927d00c23efa4f3d17912ed278604e86ad262600da4efc3c3263527762d1822d22fe09924e8ca6b14c215dc53f45d58baa303a4e7c7e50f16273c2428b7522262dca4e7cb8722262e0245dcb8b22262e12280c5a7140e027495b43258a024ad445d8323064a0ad4172492b890a24ac52049c794ba292217fcad515da2a8458184dd05fd0e6e1cd8ad4934327fc1df8a92933f2c342bc8577133d042e0858a04890b1fac36687e50efa12124cfc02926ee2b845768aa1064641b432090769337456c54786af204a49d2435c7ed0f521f943c5854510d6268a27fc7ed0f521f943c5877d09fe06f40e08999158249642ca49998676122a4c7d0c110e1190e55e9113157d0cee92c8aae863f150c18f833b156d0c7e48291831ef20ca4060836d1b620a741ce82a90a8625b418f898f0c860f1461946438552263c1648b57078a26cc32189c90f7e271a321c6b50fda1ea43f586cd0fca1df42628fab032e4e1c79584b305ea190c0eb80f1102e38924c7cab50f7e2aca18fc905230603041b6808d0a8625b42d184110576105c7cb80cd131e2d5c18f86b108b21f943be83c5077a12244ce498f882e2a9c18f8b0508b21f943be848886f32b245438a9306f22b124c3c2cd0a920d4e1a98986930709cc4c249058a8617b2166c905078a0b32482c905078e23c2139c3c725f109962d18db104e609940084981878a283a2b7c46d01a60c7c06d856e92f3015405385eb027125d69ba805503b125be456894d01ba08a400846d188da433418f85eb09721af2242c485032e116436848bd8a8a22f2368c6411f8519f636885490cfa24024b6c6091f620932220c1e10881181e8de8fc3058203748504259857209622d4c5a90c0d25ae134927692cf133c6cf462f8c5e23d24b2cb1b162e2c4c4308b1892b7279c4ed853913c1254e8898c0c92a3015495b494d924a0374456493b84ce09ac492492f8d1a16bc496c4350a0d18ee6768c868043008475b85b28bab444c60543b78baa0eda09cc63b01121b3c09c80369257444c52149038f8a3c1431b4805935a240c4da4571a4ee115c05480c91b8111c60d084ef08e215c22f5c0cb019a19aa10dc21b0bd51c167bc8804893b1274382443d8c3a10f2494c10105d5127624e860f0c2231aa492c2c1002124560b68d3a92273f843eb48ef84f63692467c46b0c7922f62a489668a8f151c4b548bb88de3dda45cc3f70391058664f8d3b02c2347a45aca75078e27b210dc21b18ae15d462245eb8436318a112cc15044a17ac2ba8c489163198c4584543871a150a459c8ab1b4122c62e98da8915b428418f48298b5220a2455cbff174e13145f1489b927e24bc26289368e4f47341ea85d59ae20e022e9c727113517462e885d30baa36522e8cd570ba2358231cc411132a3c9a008c0110c7118ee31c863b01161b3a454cbbd174d229e69f8cd505a6353a06cc0cb01b20842399c2dd2479150625b8540888726f41e38a3c848b0914221873317c9227601e803b00091c9e89d8726843303ac10041ad835a0862393d18d1801190e3218726843330fc6338581043106b661c81ad043121961af8864913746045fe48999a42346c3398d16912f46645db488b940e258484247b78f6e1ac2444c55d1fc921f61de8ab48b73155c6ae43518b720d42438c4c5032e4e1c33d84b305ea075c71f46b38d66444a3fec59b205e1ff4835486b837a4e1a2cec425230d0bfe2ce82fe90cf0304124879e8f8f1914522917d15c619da389c2f30f8d05ee389817b12a121963318da690c3190c0cb4735877a1cd2402cdb1053904960928adb13051ff611784170e8d1e7e17282eb1b624bea26dc68b09b50f4e2a283d2894f03d425343a58d1a0e9223cc0f30f3d07fe07981fe806700cc23c45bf8b4a16fa2fbc3750bed1fa62728ae484b3096431c411382263d42385c2f50e150c8e274832280bb075c02e4415a4da140a1d2c41507491f2e9248a468f4b03b499d479f89463cca0ffc1d703fd1d5e9248a588ea349244ee474790fe297c7c5465f8cbe151429f89ce8e730a747bc91828a874a6c7e680648a77150c29d85491255150e494854316fd0a2634482888e1f026c4cf46b3882e22e224ecc6f0c1a31da232c49d092a028404d84650d651b160fa87a5270d1ace1eb8a588d032d4c2a28b428ca32bc42a28ace8437086c2bb8c3c8be730ac2a28c60872f1d5c5144387870e0efc1de89f886d30f0c55a435596aa15145a24353878a4742166c3c311dd09361b482cd00961824126839706a90b361b480770ace18241a98131059a0e6489e8249253e17342f9842f0d021a0c1de86508d07067493789a48d030da434083c505990d4e1b480770c120e6409882cd04920f14340832906a517e62fc82e486a720d41a982ea8d0326dc30789ba8ca32db43078b688c0703e417345ff81320c72189c3130c5116f65268a168b772a341de8b1c8b131d44505436986d203041cc8369049a1a021ccc3990639068e0d1879f14150e6e8898aec86170c2c1cd874689f713ec1df83c1077a25b227dc4fb13f60f144b744fb878e0f0c4c0438795060f0c508436980ee04c2147c279051e0e1a1a9c09d25390a8602981cc853f168485d84052449060615383690541) (ReplayFast.packedGroup 6 0x69c1c0803107b6249209ccabb077a2dc2003c5a30822009c8bf8903000e2ee45d581452371001e2088e0524e2009c1c8917f0b463ec409c8007115a033406d816506520a044a6905906820f548fb838882cb168c013813922fe104400388ad01b603344818e050722105c2a1896d059a460c88d809d1fce10cc7e184090c82258c29584510d5e0e6c17f83c9259244640a8816512ad0bfe6de83bd139e2e5a166c411004e04e400384170a8625b430986b4800f4ddc2088e0524e2001c8c1809d0ffd001e9b2917f0b4624ec0034139882245fc9388417004e150c4b682cd02720ca42d1925b124a0d04841845105fe26cc4df8579135d0bfe357830b06a60f1427f42cda2fe168c20882cd23063e5c06688ac859b104470292710b4622b44a680db05fd04e62088e0524e245fc09c8979230504e62088e0524e2009c1c88fb1059a0a1c028863902720c3c16083d5234e378c1fc42cd804e10442d1917f064a155c2a192710722105c4b6829d04d60ccc49291cd1ae20594166433383120d941bf869308a2136435787e50f1613e41a94325920613a492f418b8a6e2ee45d5820b03150c7e29b8bb926722eaa17fc1a92399062e1c9818a855f0f547fb82bf0f95099610292e884130db4194886704160abc0e341c995f238444874027863e150c4b6802703920994104833b151616ec54283bd16262c5c58f90dd24e90826013820904cb0c7c0e4896d0a86009c2088265082e2cc417f83bd16210bfe8ad86b1150e12145444265882210bc2139377005225544ee85888393009c5948543004e07244b68265151616ec18f81b10d6a0bfc19287eb077a105c366863f12c90c9635a87e50fd61fb43c586cd0f520bfc1de8b1510ba2c4c58b885f131d0bfe543899b151109960138b29004e072418f82ff04ca0c941cf81b10a8625b435a87e50fd61fb43c587c30d9a1ea41998355250a45f4322831905e6078c7da867705ca0f3c07a84a505521d4c31486ef10d2116c436435596aa2d145478b3d10f621e45a7906910e10cce55a8873168221d459d8b5916962d4470d8870864b2d4c5ad857716990bfe0e4802704130c7c2a18099070d0726013831f0a8625b420884170392082401482ff16521ad41cd83bd139d0bfe5a1868121be2d32104c543004e104420b81c90b7a25b41048dfb1652184a0e4c31f004e0724208841726ee150c4b68387064a4c7435882ff04120ccc2428b3f1fba2d1a199cb371fba2ce217fcb4316b63f745a4420986aa2d5459e84850d6907262088029034249fa013c54312da1a740e48209004e0ccc17f86b10fca1df4060836d23060aa404692c5082e0de41b987bf0baa2b141de8b7686e72ad41b983bd16f10de61bc8501077a2c348c5906c8a032e2c5c78577172d0de655a83bd17290bfe199802704120724164869d0a8625b4060836d23060aa404686b10fca1f0c17f83790b96165c28087bf0c4e18ac2ff845b18ad140655a919b077a1e9c5c184dd17110de606082c912da105c3f2878b0efa190c1bc42ff92da1a7435887e50182150c5b683bd05fe2ad21b1c2c724e24972199c31f03920ccc19dd061258a109c2178033056e0b941f6875086670cec4b6869d063e072410480270d621f8c3a4854301820db48c182a901120adc04e85010b961a3434785a5140e26940ce83c9023e04bc1b18333156a2a7c8d787bf160d14068c1808d06da0aa4060896d0d3a1ac43f2878b0efa0b2420b85010c871efc2ea85ff915e1fac36688c11826304460385450f8d1756244845b17a1140620b9183011a0de68cd837312a630221b9c48b20862f7a19dc96d0d3a0c7c0e48209004e1ac43f2878b0efa0db48c18089056e023404e833b0b9616943418a068677105c44b85d50912122c19d845b15ea313219dd04318c900ce3418036804f072418f82090d3a150c4b6803320c21ac43f2877d04ca14042e58417004e45e421384e3006e0cec060836d23060aa4115808d0d5a3f947bb853708b212241bc83bd16f21ca45bb433b81820db48c1822b011a1ab47bb845909122b1c1de8b7a804f0724104831f0066418413285010b9649c495b8027013a0b12132c1a125e6172c93e912b086610242b64209839225b42a1831f0052104420b869d04121ac406093770b46099412c89e70a6e1f943be92b52306023419d8373077a26641bc437396ba12145b2433b80522db41de899f15ed099610484e303920c7c20884270b4645e49bb832501820db435682b9064200dc08d856c8413104420b831f039200a434e854312da099435887e50f1608241de921b139e22ea132c31f0392104401493770a860c948c180c124e238144f0410b82160ef41e18a1f0f62288c4308a1c82172ad408589a110c21ed20e4c543039217fc18f4209953e0e6a0e4c31f0822168c19d837322fe0994456896f129a037406680db2482468c82c8209039222e488c89f086e70cec4b6869d0a860c7c3588411082e168c9bb917f115a037400882bf0b120dcc309c7e50f160e6c30983c31256271a309c3c313a10e6e3f2878b15ce190c242839a8b1310bc2138037033a49fa19dc96d0a860c7c20889ed22fe0994003833b0a6e3f9219dc69d0d62105c19d83c3077a277c50f848514390cee34e86b10fd61b342c48379090a0cec579922715f5001e8bf85a30822))) (q (q (ReplayFast.packedGroup 6 0x182419f82858652471a12bc1df023205642a1800704ae19441cd85f284af077c2a1800704ae0f1419f8389138a27bc194911b20f640941aa425783be150c0038af116022bfc561898d159e41ec142886a83bf0d2412b81df075a095e12b8349849a184427242578a86095c54f86970a860dfc83d83a10fca1fac1a987af0f861b34164832922362ad41bd8fa910921f1a12bcafb15b20f4c56441df878a095a08cc1df023201dc280411983be0e442a180070692001c2a181df00ee122427c84e90d2e37ec1b987eb02321ecc55a43498ca223e42af8cfe83bf150c00381df06920934272861109cd0d260ef8543000e0f1422d862f06521ad43f586cd06920e241a889c522360d521a4c48503bf150c003915b03be0d24578865115fe2464561898d11f21b1456743498c220eac0bd8ad508322b1a0efc54322b6001c24486b10fda1ea40ef8af10ca2246456183491319077e003854308b60b2424484e903be0d92280c3c5136618bc2a180070d6a1f943c5848511f2274c40289a2890b0f1431783ad800e0f144d6880507590d961b28ab486a712141a944ffa6c22aa227cc4f906a60f141e18987225a0eb227cc4e9130e37ec3f2835323e2260a274cad91592265c33e892289cf0cfc97383888833106470c437386e60e8654a890106c5077e2cd854322b6139c3588dc70c8a4a143f287eb03be1f0c36686270cee0e8410b87d289cf248c56c88cd159113962a1830b0652446c2fd448995fe2b544c98ac70cfa247a242c67f13050dce1b985491529116e4c3830b06a60cfc33f83ad04e644b41e18984874b12f41d2444d8b5e233a1abc4e506ad1056079875887c341d43ff43d787ae0f0c90843d7930225fa1c2c7eb070a0d8a1bfc37f158d0f3e26286b522961fac3f686cd0f5221c40cb93870c92191c0eb8b0e876f0f141de89a8876b446c0ec92b5010a02741c383d70f721a3c367819d1f89034e15d937512ea007c0118fdb01a61a3c8db8fc481a7034c3dc8472873737ec3f687a90fd61b341e289e5102620544e289eb13a6151443843378f5e0cda1cac3c511e50e261de8528870f0aec42183b9258612f45fd401185763ecc4ea8c4b00210de63d78ab52102166c3e18379156d0dee9b9837f24ea2b321b2c37b023337ec3f586cd0d2e446c15d831906ca446c18c82bb1bf61fac366869706fe0dc408c86570c962bca1bfcaf707a62b521bdc363152a0f4c4c543798c8a18921b9c8f1078224321b2cac702320dc43258ac486c726141e08a9286270aa4189435593ca27ac93a89e886a30ed44f7433788320d42192c2f50d910b164ca82c4863f03a43ed4259a6ee10441f0822c83170ef45b6410b872a3692013c6ab076d001e0038329021614dc0038259004e0c7c5dc8bab03160e4c13f83ed183d096612c8006845b10bc213888a800f042c29b8027000e08b419282e505d60cec044809d12ee0cdc49984e1105d0cde103820b082a071a192c10b0a6e009c18fc3370726082c8fb92a1031908b61168006859b0e4c16642ab97ca14fc5e540078216001c01382ab05ca0c7c5dc835525910c7e155810b004e0bac7bc831e8557042c0038027120a466c5dc87230132486c0c5839325920aac9508e2919ad068e00f84568217068c19481a3000e009c08586a90c3609bc31f8363053d042e192800702150d8e354861b04de48bc19390bb089a19a2192c25903450abe1a083d51fee381c1db41a3804e068c15782ff8c364ca20d1c007004e150c4b681a305fe0c94172833b05d6458c04692c5082e0e4414e8e211c22081c964820b08a2071c1e4920d0d5e49b401887e5027237043be8dbd0ad611642448b7d077a46bc55a4325800e042c17fc1a3045b001c013832505d63de4172822d22c60bfa116c2eb07aa0e441fc843b2589068e0038027045a068c17282eb07220d5496483f91c42070c14e91cd22c50d561ed83d506c5068e003822d0217150c4b680990d6a1fac366810b034508b60038027045a155c19282c905ca0bac7bc8391053a198c8b183d5239a0fe407c81e5042205642e98d7f1b56328c6a682f30f490cce1ea920c864b08b400380270a860abc18e834107aa3fdc70383b7059b0b3414e42af8722009a116c007004e08b415782e505d6458c7bc82ff87220a72157c027000e150c18e822d86820f548e68dbb05d60e447e383f902e703e40b9416587220a7498c8182800f3ec4208822d0532001c01385a3084e4ddc2178961210a0594499853725a208b412cc543065217b2116d17f004e168c0038411084e10bc9bb896102ca14dc8428933040e0abc17f850312ee139c133822d04b215c217fc0270b46001c2088427085e4ddc4b081650a6e42144998207055e150c45680cd1f2e460c2f642cd87260fe40b891a6855f138c15784150ad9059601385a3000e10442139377085e25848428245004e168c0038411084e4ddc21789611f62138c157900b02ca0bfc166832f07ee0c8682c81cc85ff138c2d1842726ee10bc4b0908506da0ae401b89e7033e3b742ae42cd804e3ec49bb84110b46001c217842712c20abc271900b02ca06c41c8908512760a7495091f70aba3aba0b2c3910642138c84282cd06520a040b2866111110b361c882cd23063de421d829d06f60fe2166c39112760a740b280c9040e44620b2c56d1eea) (ReplayFast.packedGroup 6 0x99a135c61b04cf099c11287c110c9048e09d8123050e09e47d8827f072238848b382af1c0e09ac2ad915f1b4a419403b8305141909ae1c88fb122ce0abc13583a085af48e4730426b800e10a42e642679156259a091c13b07220d5c2ad915f193a33fc13580771b4a0a0413d8d79000e351c0768123106a0d849b28dc91ad61cd49a14123827609bc03b83911b4a09ec003828104ce0b5c8b380a102460d843ea8da70f82198a16bcd471af20b5c484426ba2be156c137826b04ce0e442fe836110ca4d942d18925233e0f4a1abc13b072215741b583571fca089403b88ef000d0d9667f853b077a11821b0c95724c6049c4ac8c23183a30a219dcd5d06ba0e046c28d711a5e1cac77a8d6b1a7249140f38efe864f25a448542d38d120eb2141c0d3075509666c38d7b193e364c6728d1f1a020bcc25781e30ef107d61ae8d871ada34045408d3083a312bc6ab417b86ba324c64b8c8d0e56325209dc3910aba0dac0fa81b102f60f741ea87150b9e1aa41378365050604ec71081cc82770e4469c81d11aba327412c80eb065249144f18d6b093e04ea0e8c1d303a234746b88d2e84b30d7412c914685070e446ae83d507b60d741f58d7905e2098473a8741050638849b78eae850735746bc82f1193a0a74076831b059240e48ac926682f70e440bd41f586d615741c8835d05063884671832707b60f741ea93471a72039419d85cf0d5209bc1b28d5d03ea0b241948d7905e20dfa0fac39106ba0b046b590931cea1d042f48d7905160a646a38da505a601dc0fa433b8aba0dac38a432787220dac2ae817b82f61c52141c36b0aba0e441418714861b01dc3a5428387221aa4137818f06ca05ec1ed82831ad60c3416383610b521a441d786330ae60912141c17b07ba0e441378d5d193a0d747638e751c8a1d0436982831a721bb467f42839caa084407c8d790bd2338a0bdc39104de35743548365031e173c1ae8d8506de0e1499a8d71065249143968d2f1ea635aa091c17b0246192c14142e3877a2d9a131d1190a0d097e15b924084b335c40e3422d8d1a45e448d41958c0617e20a2c23b0b461eac8bd82e281ab0304355836d22ce0c9c06a814504c6097c1839057058e168c3d5890300aa10cc275853481ab0c9c124836d22ce133c455833104ce09ac0ca809d045a157c06a8389140e0ddc3eb422d84b20cec163419584920cc41358267032a2ee42fe855f1a0d06561b682490d5609640ca82c7045a3f6c1f14327a2ce0db4050832704c6097c1838423058d0c9e8b380a104920ca441a80c10662099c7ea8bb90bfa157c19384238b460b8c3d543cf8d560f3a20cc835000d06561b68195058d0f4e124800706da459c1988225013a099c135936506a60b1a1cac34507290f36983932b14aa1252193c35f0cc6342217fc05323cd0a7e23483d2847f10a411f90f4829b1aa430d85a1245e09bc93d84bf05fe0c9c4f18669029a0a7c7a042ff84de1684354861b099249ec2e282fe86af0d5c32e83cd26890f7e2d190cc87a713bc2b5432ba27e475a0a6c3dd029a0e0204bc51f1e5100461a08faf1f8a0f7c1e980110656025a1e9c5af033a1b3c302809d03b10abe8ed86ab055d0f3e1a292ae83eb29b448581f512f908ee1a1823a878349f428343b79ae215b21d6c68d0d220d821d5c7a115460f144d343a1874228341df8aa287430f0c182439d84162ba211dc23b0ccd092e09e824a839307242a58aae8737464c0c442638686098a1cac4ed0c410e2635580d50a5e13ac01b4387856e4cf21c2c26f0d520fe41b78c3527150dfe6fe831a86f71134211846b05c2126a1bcc3d522990dce044862286cb00c41a1826723dd095e9058257084611ac24a436388d600da1aace830b150d4e61783e086a322f4935434988ce12e424a433f896a1d52185c1dd03c2342a17ec3870f1900262d885af00120732142ca4f078613fa0bec2fd02f9095e4d282bf0ea107e61db899707822a920efc4e30f81065e2da8130823309bc2d440d3800e034c4fe85431561034e0698077000e04c2069c0d31a06034c2a18aba81a7034c4828329000e04641ce813104de1ce208cc19704ae152c0fc83c511e9034e48280d3073a001c30e828481a7065c12b854b03f2034c1e288f681a724140cb82570a9607e408c83c5072a23fc47d80d303be23f212bc1f9078a26ca0fcc197023207e42a580070a8614dc12b8af920ae04c212bc5771fca245a0fcc543155d077e322859b1bf642243f287eb0f861b343124197869204640cb81df078a0f0c1db89b313ee273440e881f12fe034c1e789f483bf150c55d8197823241ec3f586cd03be0ef41e283c3136607e40cb89cb1022203c4ce87c701a627220cbc3c5078607e41de830b137641ec3f687a90fd61b343f2877d24ea3eac2be93870cae065c40b825686170ca483d87ed0f521fac36687e50efa139488d8fab0afa4e1c32b81971012095e0eb82f51c6507e683d87ed0f521fac36685430616200440189730afa21c49c38657032e07e40eb921683bf41ec3f586cd0232150c0ef89831092212c563836305921f1c0698ab483bf41ec3f687a90fd61b343f2877d0a862414164832906f2187c272911b2306262c1c2808d270e195c262857d0c9e121c24580f10aee0c6c1ff84630ee61cfa08cc543000e04641ce81df04ae)) (q (ReplayFast.packedGroup 6 0xfe405c817d1f8605344558da10502089493c802682fb0f549af818f01564d9401c83cb017208941ea839107f2150c1a0935f24f23f3c01392cd050209d464f8d3b1a920c9c0b38d00817318241908f41009500e68e680ab033a06c40128391068235040c7854307aa082c0e1813b004e1aac01c80b902470d6402540b9899e05f409180b91151048e4558d83024633820bec281116500e6267803882c30d7418c82810cf6361c20c8da8807301dc1c880ab0416009c8e681c303620f5401c8d8319c2368413d82810247351499f8d7680730d041c883d50a863504055820b02763f3c7fb82bd239a08343f38025031e4d7c0b08e0b210a157c2a183411a8202ac105813b26be3fdc1ea82bf031e0e4401291cd0386009c15e820d0fce3f3c03b81611c1642140d8812307ee244c01c82851b0a338c16b8d7882c33f0c26085270a461c542818dbe8283361c6d48ce51af6088c6a441238a8609ec10d817d1b4902ae1a080250722063c7fb82bd057e4d7c8e683d5028208240b0812301a601dc1c883f9015607942a1814d0bd619ac108849f02b249e41078d831aee33846d081e305e60a4c1968c9a841f086c10783d684372ef497a85c31b3611fc672420f84e6270c2bc89c0841300941c8818f1fee0af49af82090247048c31b4209829a17ac35e4141804a0e448e683d5028209d41c08c170ad6464a0b0c54326be08220a0c32f004a0e440c78ff7057a4d7c0918637029a1af4069844282471a34343856b07c500961c8818f1fee4d7c8e683d5073e18d42bd824f004a048c1fb8141050205847d88d4b1a92350c35b849c8283048c0128391068235048e683d5028105862a1835d050209fc7d8820f00ee034c6d48d871a76327c36881e31d5203ac8c9872f02c2398c68f420f94c6083c69e8ca11b5200fc075806f0db61ef410d8a190c31086e45a860b14b5083e25986b71a6e361c64b81d7007e03ac03786db0f7a083c75388e111d2182c457420f8c9e195430b4123804a093c8e683411a820e442a18ff7057a0f541fc83b7234e3f3c091820f0fce119c23780d30449009612791cd068235047fb857b0c6a0e442a182bd26be0f541cf861f26ca086c96483f9027600944ec81c3210a29bc12c8351149e336c35b8d4b1afa0b64673425986ba369c15984191b09086e9b283410722063c2a1935f07aa0c6412c86090502009c1bc92790d2a06b4112926304360dc41e1864b14c909668e68ff70682350431a9365049e063c1ea8fb10722150c12c813b210a09e4537802484b349e4122424f9fee0afc9af91cd04b20674534824f07ee0a341508f4104a9093e7fb82bf239a09649b2863507220d046a0818f0a860f54964813b004a42144898a6f049e09e65dc871484b30d041c8818f0a864d7c1ea845b07f20bfc1db91a71f9e09ec13c930704b201dc10443b79fee18d41a082bd239a464c841856908de0edc10787e688b70e441a08d41239a0f5413a8141804e0e040a0919308de278a20cc30109663aa435b8658804f0f541a0802706f10cae126874a84130cac90141c981820db48b3832904920824382418b83922a7a008c01117fe01dc098824d08c226ec2a18ab7078628ec20c845a8023300423089bb17fe150c0c580110261062e2a18ab7077a2db423089bb08d2150c55b818b077a2db423089bb04920262234c0292461062e2a18ab703162ffc0038461137611ec6fd87eb0f761f943e1878b0d2e2f8423485970b42168c5f985d317f202642ed85770af221fc2ec82a90c5911a623089bb17fe001c5f08543156e3f242e58bb7112e105c4d18127222624fc4a78bd488c30f142a18ab688b700a45b644198a862282008cc01156e1a5c1e180770d6228ec3f287e30f861fdc20c8bf300222fe41de87cd16d9004645b83bd00222db220ccab7077a063c5b64119a0662fd2031c1190d86018c5e08bc9078628bc119c32904921062031c46104662f1403181971791018e0318bcb0d3e2f0c1a08bc90c1a4a0435842339792065c1e1935f145d04662a18aaa80c7116c5e58bc7178208cc16481190c82228c44f8bc90d2e1844914874b0d620bcc0f187eb0d9a018a230c3bd16c1116e0608233945e150c50141198a862aac59980c1179208cc09886a9023108ce2a18aab179208cc22d8bc101822cca22dcbc50b3611345e54233979209345e28543155608bc8bf8bc104662f2c5178dfb0fd61ecc5e3444d849a45b2214c6b714c9090e1298243006d108e44e806c87bb1a1c347929925290f6e32f895a86a30d442a343d382a225ec0a743cd80be020c2548e6c85e30bc487243ad80ae25421d0c2db07c9095610e854304a90e2606085a3019e4334236856f056a0534629438586ca2854892437f890637740fb436b8bce40f2073c0e70dd10d96250847d1cc90d863b8912486af1bfc3b28519095e3b2c88442e9856a0ba219dccf119220574687430580b2017c64c426799fa33e20a6c4b90cd504ee0a680770722048c393813b0aba0dac6d282671c420a6414991671d5e06c427d4267872204ec091814d04ce1c9c182800704920c72182c391060a0924198430588f60dac1c8855d193a01dc6d2861b0b6a0c1414e8d790b86363c02083cd1b220ff48628f84860b1c9c1f6833b06c9099e4448244829b0e4409d812305a615741b58391029a) (ReplayFast.packedGroup 6 0x1b8c3c184c708f611fc2418d591aaa101c3b48d4f05aa06fc047401381fa356c25280e11ac2004c6a88105020234d464980351ab211fc0cc84c6806b35840098d510202324c0828d3500be03f46ad803502ce1fe40ccc0410f05059e0098d51020a34d40eb8101192603f46ad84a501c20334326864f06fe355402087830f3a131c2c3847b0ac24282020c6d703a900d66498d3500fa03f46ad805d0da60752009c07d00be03f46ad84a501c2033406482f50ce6129c20a87830f021dfc69a86d70dc21f2404f873d01fe04240f08d531a46324c0068d1300763cf46ac81150332056423d8483029e35c46aa837d082637a4534400380de355c02f80fd1ab603ec07c8d511a6a000c6ac80830026358417a86730829004e6ac80f7192603f46ad80350026355201ac4a50082295a009cd5901f234d40eb80fb1aa203dc64980fd1ab6004c6a782ef006a1b2a009c0551ab203ec07b8c9301fa356c009810905c2059678182548213324c9ea8d3e802703f46ad86d30eca00d4758400381f234d40eb80fb1aa2017c07e8d5b094a038400186d30dba1b5c3b287890dd2042426384a71a9e0fec23d87691ac1000e07c8d3503ae03ec6a8805f01fa356c25280e10006131c9e484a708f6357c6b081611a9e0bbc37480131cd604220b0c7692282179484a401381f6354402f80e1019a004c1fe86eb1aaa399c02a8102821303f46ad80fb1aa2129c6b080f719261f4401ac5cf0bd5000e07c8d3501ee324c02f80fd1ab6129407087830efe39ac01a805d00061cf40098159062a348c21f850b1ae100d607d8d5101ee324c07e8d5b019a0bd41778d611a9e18cc0848475006a0fec2fa87d10b9e0972084c0f7192603f40b38d5a80df03f46ad84a5021205846ac840d02ca335407b80fb1926354417a82ef00de35846a787830ed21b5c0b3c491041d059607e8d5b094a059437186e70dae1e240378d51020a04041044165821205846ac840d02ce324c08080ff1aa234d417a82ef1ac2353c0b2876882cf02f407e8d5b094a038411d8d51020a34d467a816703763c7c79e423b80de1e0c0dac6d70b1505b60da8d2282c303f46ad84a502da1e0c3c086d70dc203f46ad823b19aa11fc2c58c9301fe058469a423b81ee03e4649817d1a69083e10a8d5482db03f46ad80e1098e11fc23e8cd51aaa03ec6a882f5041d042607e8d5b094a000466a80f701f603e46a8806f1926016469a80fd1ab61294070877f00061cf40ac816d062a348c6ae85231ae1000e02c87830efe1b5c02e800300d901be07e8d5b094e4f246b081091abd000607e8d5b094a0384066807d0002344c02d81e10f921bcc3bf87a3098e11ec241847f1aaa356429985610b0a142c7cc400181fa356c25280e1019a032c06280011a6a03fc7b08c931aa200ec0378f070dba120c3c48d55094e083e9e48d61088e357a006cc93007603f46ad84a526a5000603e80fd1ab61294065820f0a1608ec3b8805d00b200040068c93020235446f38d5908fe0c7c22f82c905b20b3c30f8d3f1f5a353a11dc0fd1ab603843bf84c708fe08b66f38d58841f075c03e80fd1ab6129407088a50f924a343bf8561098e11ec23f85331ab1041e0bc8d128207101c3b48475086a353c30f85c3200a34fa07ec0fd02063354649820f020e3cf2111c2551a9d086e44a804505920b3c69f83e71a9d04262f385ea820f041c69a80fd19aa04246a88cf50daa1b8416d8f80841f040c08381448413324c69a81d582823cf20d6c3b11a9d06660498091059e06c48228d4e82fb1bb467a416588f6058687d8cf4828b34d4649814182ce33d209ed151013102968e180a50b46033c15f842d07c1048e26a8c52823f0f144de40d58dca0f0c7c040b987fe120413682d1012102ae0408f3a80d7002404c403f9756155c38a40398a864ddc01c803f027500e601c824926ee0e442a180d5028a001a01fc0390f56168c060890322ce01548b5824904764ddc1c8803f006e1024212842712c6001c5d5826a807f00e4194820702b21eac2d180c112060db415a916704924ddc1c8800906ba043409e803f08f6467c1c4823f0e1e12440d58bab0aae037c6cc830b1b2234bc68e849f0aca100422e81351be61dda01fc13d068a00e43d5916700aa0ca4124823b26ee3814116803f023e092c2058f7902c900fe00382248073150c004831c804b18740258d0080130d046a0818f0a863fdc15f83d5015600e40048609024604ec1ce89a50b7e012a004c0ab007247340ce81b1004a0e441a08d41031e150c7fb82bd057e0f5400492c907f204ec0e186ab0932126c0a68a991f8618740a04009815600e48e68199068235047fb82bf07aa278c01f83f700122ba4489403f807202ac0128391068235040c785431fee0af415f83d50276082c1ce8009134a18dc0a6834904ae109430e84b0807302ac9b280250722063c2a1935f07aa00e41e583f9063202e40be803f08a21ac43f586cd00d60a0406186370c8219e40d6406b9b0e06b49318371078610a201fd35f068235047fb82bd031e0e4401280ab239a06641ea803907960fe41cf80df017205f40d8861f24f23f3c01392cd050209d464f8d871a76352401f81d500d6245435a8da50fd629bc29186cd1c16058426184c082fb0d041ea8ff726be0af40c78391004a02ac9b280390796)))) (q (q (q (ReplayFast.packedGroup 6 0x348a033c1f31a250116241804702b20a646a880450dc61b9c735875f0f123a4c6b091211aae14f403385ab1aba13cc28585588127056400080788033006409382388007000c0628d12806b120c16540038282324c0ac8003006a357c04a8d5b0126000488c8d551ae2142c85782930532355c7108d3f1aa2335416c8744812b00d46af8003010e0504649815900020a4c71082991a7e33d466a8d5102d201f407281bb267e3b946ae8d530dbe42bc7768d5703a2358402f81d7221500d60ac80031ae2142c91b81eb010e050464980010c1201dc04990af223200d46ab8d5503a2356c798876d1e0229443de8d3f02c616dc2e88614812735740b48cf4806b03cc6b8850b03d6000485791191aae35540e885ab0b2239ac3c193c90ff2131c6a8866f08fa004e6b083a71ab1000e0a08c9302b2000467a816900063572006c00100074c2467a8001223235540248d23036607c47808e2100f2150c69f8cd5038a008c07280b91ab2000c6af82991aa24cfc7728d530dbe07bc0a78151215a025c6ab81d1074a017c39e82f51ac1000e69f8d550b6e000c0a8815301b60b4c3f984111369000e024850b0a46355c0e883fd1e62049420f40018006000466a80f7028a000466a80f71926000c69a81d701fa356c2c880e11d763a5a000ccf501fa356c0018d350b2212940708043037608246aa8001252e0242000c00101fa356c066847b08fe42846ac40038006033406480cb1242041466a8d5119ea0034388801305920b3c0b08d4f1a46077411482c1037204447844013801a1b8c06480cb019a248466a80ff192600ec00080fd1ab603847b587f5012635546ac847b2141003667a80c9019603344908cd501fe324c0018e6b0dae3cf40ae816b1a26357408b81f3017a142c6ab803525ae004a000c0030d2215842b68001036203f46ad84a50006032408d83af034e354c1d981e31a9e003466a80f701f603e46498d511a6a17842c8871f028a0862006c003000206c408d80c9034e0ecc6a78081075e354c17c81e3001a324c07f8094801b03f46ad84a500764cda000c0fd1ab6000c0848cd5037e34d407f8c930002163401a8d5d1aae003405e8d1302024c940738d22820306d438840e7820a354407f8c9302c204043f040bd822e148c0f9400d806a355c07e8d5b0b1a357400181dd03c2078c6918d131aa60dd47ff4001837e34d407f810919aa039c05e8001001a355c009c0131ab1039e07080fd1ab612940848cd5037e34d407f8c93020a35440ff82091aaa000c2c2850b02da344c2fb8d5305e6039a0ffc1b50f3906fe0848cd501fa356c252800301c203242c881d703fe354c0df8d13041235540b685850f3a1c0c9608cf482db0334285851902d9082624192971e3907fe07e8d5b021233540ff81d701fa356c2c8807d094a038438c87210f361e242c384c70d6e11fc6b090091ab218cc17c80010f92075602f8d56821303f46ad84a50006038406480fb01f234d42c88109037e49346a941bf822e075c2fb83750a16053c2c281590f461c840fe410981fa356c07c8d350b2203dc0708d13062a0ab438e86d70211025604a8d348333101c6ac416d9f32355a0b3c2911a4505960808d1282c3000c347868b0d22032c16482cf047a353a084ce971925040e649810182ba33d2073cc93007601f40708ea6818b056c67a4095837633d2037c50b0b55010633a8010800703f46ad80cd0192032c25280030b22163469a8d5d01fe24840828c9319aa354401a8d57008201bc04a836b08aa0a246f740958a4214744b8406f81fa356c0708d5f0b1619d480a4041800600d46ab80c90196033407e8d5b0b2234d44908cd50b1a357423d847f090635646aa91bf1f321bc43e240358192032c06680fd1ab6164469a892119aa03fc649803b020a354401a8d5900de13140208d6105ea3a646ad84831aaa354416482d9059e34fc6a7805702c901be01a8d590192032c06680fd1ab6164469a892119aa01f407f8c9300b204146a884a500de0b2416c82cf1a7e353c1f38fad1ac2187c17a86730e163a4c2bf8f0b0f0d01be06480cb019a03f46ad85911a6a248466a80ff19260d543e7403581fa356c2c88d35020a354406480cb019a248466a80ff19261294200847f006a1fd437186df1cd61dc496b857508b900d607e8d5b08fe032c16482d9059e34fc6a78fad0c3e117c0da8774800701bc6ab800319aa00d469a80ff002600346ac401381fe324c01d801301fa356c2528f07008304146a880ff192601f402f80fd1ab6129407080cd0192031423d848302ce252c6aa8d4f080e428417784750c3e010439b8e670e761b5c37590971e7a04240ee8d1302b2015c691811507a5010616782ef00be0ac480282131a7e29a40da80e703ba078469181151a2500d6009807d00be03f46ad84a501c203340eb8035082a017473686eb0efe010473384c7192611ec23f8483020235646aa8d5100a219d40818d5e806b004c07e8d5b094a00d464981011aa20bcc1778d531a9e05843c187811cd61dcc37080951ab2100423f92d704da117428c8d230ac2344c1d881ae812b03f46ad80e1019618cc0b380451a7e08747d685f505920ec40b6809482cf11ec2418769080e35520b0c0fd1ab6038426393c908f611fc6af81611ab100d600980fd1ab61294070803b0082) (ReplayFast.packedGroup 6 0x5c0868d5b01d2010c04680030002229c4a4806d0da61b543b286e12036356425d8d5710aa027c285850d1a6a07cc6ae404599ea010c00180451926016c79e405f88f6004406284311bce131402b850b000e1542022cd5b006a011402f805100de379c3e280111f963b5430d917f1abe0a2c33a8d50818b101c882853280df356c0228d5d19ea010c0018d5700de04b437e87950a1a16342a6409187de354a037c05f006a101c037847b00a24402037cd5b1aae128c01a80451aba017c0748cf50086000c04886e30dce1be43c4812d098e13cc29c80c500c5017e0228d5b01d233d402180031ab211fc04886e30df204b401a800319ea010c6ad8d5d1ab211fc0658c9300a213cc07480910dce1e24250808d098e14e48618d57080a3c62022c0451926356c0748cf500860234001842300b704243f040458a6e00d420b8d5b01d233d4001800100a23bbc88c8d3502f2344c0228d5700b63564203805f03a6010c87b831108f6440202fc5911ab5016e251805b01d2010c03e847f0802024479286e30dbe1be438186c10ee204ac960833508be145428d859f0d09011601a8eef1a6a000488c81791a26074c6ad8cf5000604dc6f385911ab211fc87b40359ab6355478e86df0ee21b8c37c8e6b00063d1c649848319ea010c046813b1aba00d427a806f025601146ab81371bce018c6ac8497224a15d45cf40459e3a1b8c3af8e6b0dbe120c03e805f008a0ff42d581f7083a1aec35282310c160cd43d6406f99ea043c0888d131a4605e48578d7100de355a01acf1d0dc61be40748043006a005c096413b9e3a1b8c37c80e909ee3c3400b8034808b128c022413781d233d402180030a46344c093810f0e021b8437b8f1d012204b46aa847b09e6014478a404589060112093ccf50006142c291936d1a2504966498d3f0006299c6a840bd824a12440018fe70aaa3fa405e4073880e142c67a8003000201cc2918d1303c248543808df30dc21b6479e8c9300a23bbc88c8d350aaa3c6c87d407380e6356c066c48d009d01ce0008073192603142aa911880e703a46ab84a319ea010c2858003217201b437d8e4b0da61b543b286e1087e005c04f8d3500e6348c0ee81b921d6427c04887e1032213cc2b0847b05920e7c23b9271086219b4303409f99ea06ec2c880cc80e7142c6ab80e9000633d4021806d09461b4c3b2843f002e049c68981eb00be01f4045800102ea04dc25e80df00e60bb404f8d52826f355c251800319ea010c074806d0da6017c03e8d61026e354c180809e826f000c67a804301d201b436e87890dae0fac6a884a7213a15fc4a14127800642e46f99108824b3f2c7f340c59fce33542038d570946142c67a800100a201e4219847b018a357429681711a6a43ec4eb8478818b33d40018eef02f234d468990fb03a6031436f411799ea348c0dc8c93000635547a38d5b096a3a92084c6d50dee041e1e1812a820b33d40dd80430006344c08781d301aa142c08286f9025a13cc083847b21ee14e42dc41079a260354081c0010205041606a8cf500021b8c87d847b02073c5c96540d599ea043c0dd804300064b043808df30dee0354095410180021352078c003061203c46a840fd880e01446e740f181e207ea07dc52525063c3207bc50b0a32039c6b88d1281cf143428c81071ab9038623d847f0866015466a402d8ace000426693c90cde35440168d6081b7472406940d1a6aa3a7c1b240cd81c6000c79e86d90e3e2092065cf3d01c63d12064c2ed01bd03163b286ff087e005c09b40bd9136356a04bc00326aa1b743c486d90f2615341b2850b0459010614580411aa1024e2c98d34809f000494340279d9a3cf200cc5651269000e0018d350002056400c8d5b017a000c69a80191ab61d540018d35012e324c67a815d1a26079c04980191ab6056406884b5009e3ddc0e581151b82009c91b40978032356c0ac8edb21e2025a05ec65b0421025e00c8d5b02b23b6c6ae85091771024e0ac80970032356c05e848f1ab211ec0018d350126070c6918cf5022206c40ee83ef07ee354c6a884ab0aca0bcc07686be817b00642678d5a812f38846494093800634d40ac800104223a6c64980031a6a079c0b24019812e024c6ab805f0032000c69a8159000208440e781e503d2348c6a9807f017a27cc79f82c90e26354205ec0031a6a00040ac80970422079c0818d12812f024c6ab84a30032000c69a81c319ea348c04b8c93007a0774649807f07de0fdc6a98d5105e64cda04bce9b0031024e00c81591c4233d464980931aaa000c69a815902ba05ac6898d5d03ce148c04b40b9928e0a9204bcd711a4605541698de700c635642b9856517b215e41c24093800634d40ac8cf502ba05ac6898d5d03ce148c05e81551ae20b4c6f38a551a4615cc6ac8def0aca357c03b8bd6805700ac027c1550a8604ea023c309097a3b8200cc019000600ee1fb8d34803300646aa81590002446401d404581d23dbc048403b80323554152829d0b86015c6498cd5000634d40ac800119ea057468981e7007611ec23f8199086900ee01d93d10daa1b8407480910362084200cccd50032324c24182150daa1b8478e83c70f9d006666a80930046013c69f8cf5008a357c2db8483008e025c392875f223a00642104097800634d40ac86e31e3a02560d881b903b6)) (q (ReplayFast.packedGroup 6 0x23401d8d550016000c64980e300ba049c6f986d91d1d0176649850b007635540018d5708461b4c3b281d11e61015e005803b19ea015c69181b900b6324c6aa80490006032c23d811680b705fc2ae4057807635540058cf500060104689810f1bce355c0e88042808f379c6ab4043a2121464384876f1e6100ee0058cf5000600ec66a80731bce355c0668d5b002603a40dd81b91a6a348c7778c9308461b4c02083571a25010608a81f280770004248905907e2092402780071156356a005c04319aa00ec02680410016355424880c48017011c0d88041081a12ec0058d2303ba33d4088804319aa3574001841709ee3c3428486f50dfa1c343ca81930ac211cc2478d5b0b1a15342c08c28808f010c66a803b009a002c6918d5d19ea000c00080a7091e12442848d5b1aaa163427b80470a9a142c2878d1307b6378c0d98d34808f1634252804d0002029c23d87910f06131c07a8f3f1aa101060218cd5007601346ae8cf50002355c2868041014e11ec24784911ab635542d5935b12b901066ae8d570a1a33d40058d230222010c66a8003036203ec6aa80bd00c500ee0218cd508b200040208d5b096a123c269400b808e356c0218cd51aba116467a80030b1a010401d806f038634d40eb805b01e607f438e87190e421c0c3c8878902be344c0f581150016355424887f900ba12ec0ea805680bb022c00080df00be11d2005c0f30b1a000c0eb81fd0e421e2438e87910df21c64045845919ea000414d87f90016003c02b80c900b901be01d804319aa11640238d5b0082357467a8f790922355428484f7135900ee0218cd508b2011c6ad8041009a35742c684a5011633d4001800103623de423d84911aaa012427b803b098e1e0c73587030ebe1e44292815f083610842a98d571a260fec0cb84bb1eea035c4b084de8077011c6ad80f301ea00ea020cc9301de0102023c04319aa1164247804703623de4649804101da03ac01dc03b1aa1011e0238569008633542478d5d00de066c0f28f7909fa34d464982711aa901be0238fe50002010c66a848f1aba33d4568806f09fa47246aa80d309ee276a037c0470086335424784b51aba022c22c81c3185e34d40eb805b08ea017c64980eb0081017e30f82ed009a4a8401b82c9056a084c3c78d4f05620f64078405b8b1e33d400183fb080e10346aa8d5709ee143405940478086335424784b51aba33d400192cf214614cc23981c31aaa355c1fd8d3509ee09f2021c047008634d2023c45900b6011c02f804719ea004c0d881b91a4607946f1840d0976379c6fb806f0e2e06a2037c40d097637dc6f3811d0a5d011e0378d5501fa011a037cd571aba023c689806f19e9023e6ae8cf5000600040f3817100f2007c02881511aaa3d54350406f82be37d4292404799ea0704009404388b2016c67a80431aba000c00080e503ae06ec2c78f2d002607f423d80fd0e3a35547358525008e355a02fc0010976135202dcc9301c60102023c4bb09a101066ae8d5919ea324c01e8059000601046ad858d094a01b48f286d30db21d943c98057008e355427b8525012e355a02bc79b0eca12942c68d59000612ec25e8d571ac2143433784450bae192c42a85510c9a1ac42c184030e7a1e5a023cd5d0082356c2c68c93094a000c67a803d00da1b743c484c708f61b4c37f815f1a261b643c9808b00b2000485085611fca011406f82ed0e7a348c08a843124e2017c5348d57000e14342a8404599ea079c0f581671a6901066ae8c93000212d426884b519ea00f4001800108f6123c66a806d01961b4c36a81b1037606e43a786ff0dc234d4691815f0fce344c17683f707de3dd46a88d53073e086c0f183d10d6e358201acecd00d9005e69f82d91aa2004c67a80430006005c6af8299099e324c23d80ca802f33d402180151a7e358400b8d510026023430485410c0217441fb81cd136d005e16c82f50ce20f9200accf500860054649828b1aa2005c6b082f50ce20e8200bc0130972040400940158c12004c67a8043000601a40658f3d0fc211ec36986d505921d9438686f725d6354400a8d23022243ac09584f3069a088476f803519ea0444000804120761ccc181839f0c6e2b440e78190802b354402b856719ea000c00a80351ac201047718d5720060fec00b90ff087101066b086090b8246f49048d590082355c20284b714f6375a020c401200500d625c9052802b3544164805719ea000c12a8733043a17040838cf5021a043c4ca8d130c6e07ac0b14013802a010415280411aa2005464980350026015c00185c30fc20b2416782228083005464980350026015c67a80450222348c043810f1a26002c0868d5b01d2010c001800101963cf423f86d71ab2265410e8d4f094a027c69a804707d635846a981e3015500560098d5b052601046af401399ea01140878d130222348c0f580351ab634fc02d806f002a0b646a88d5f19ea000c151817902e2357469a85930022080c337847f002500560378d5f00b634fc67a8045021e344c00a80351ab603a40218003011e1b8c3928791046a08dc09082a302f23574008861102e2024c2a9406f80b634fc67a8045021e344c01a8d5b0086000c0008299223235440bc817105b2357469a859303ae3dca02dc05b1926000c3f0405b824a324c67a8045021e344c0888d2303d6) (ReplayFast.packedGroup 6 0x378c649803d01de00d2013c023001a34d400a81e7001635646ab840119ea000c0008de30422324c0ba803d1aba009c66a92d704ee13f43b5875d1aaa1e4c4ae84f708f6036c2a740239aae008c2868d5c8057003469a800b1ab233d4001803d01de03440368d550dba1e24263847b08fe10ec66a40238a16003469a801503ce07cc0ba802a8037070c66a40159aae344c00a801b0a1614446ae800d00b634d200dcd13001635646ab801b25ad007e1d8920c803733d40068d3500061dac6f99357012100566898d570016356467a8003192600f400d801525ad006e9658d12802b1dac3b78df30dba02bc90a400d800600040eb80151ab6007c079859119aa006c6aa802308f63e5c0d881fd0e3a00340eb80151ab6164400180f3003e335400d8d550002008c23d8f97036207f438e870300aa02a404281f10016356467a840501c210d47db81c70066344c960850b01822952019c1af022a2554019824304bd008e00a8d5b0b22229400a8d5b0b2203cc0058d590956075c0418cf50006008c0de8e408047005400f8cd50036355402a808500020bb40118d13007600340228d6105ea010c6a8400d9aae002c6ac84010dae39ac00a8d5b01e633d40018855001a44a46494045880a3c1422384bf24461a9c2f780df0a46149c12d86931402052421b8955043e0d2a01dc0151ab6164407981d70006443a011c0151ab6164407981d719ea000c0118d510086358401d87030e3a444201dccf5021e006c6aa80030075010e18083ed1aa5008e67a810f0036355400a8d5b0b2203cc0058d590956075c0418003064a358401184cb0f061c0c01dd2c12212142c26b8d56804733d4087801b1aaa00546ad859101e6075c00186751abe0804223871d1aae1c0c884401b802a007c66a8d5b0b22002c6ac84ab03ae000c23e80d11926105c07984c70f0a1c7c0fe801783621fc200ac0170016356400a8d5519ea01240eb80030046355c00d83cd1cd61b5c03692d7001a324a011c0011ba5006e00d80151aaa002c6ac84ab19ea000c07280eb19aa324c8988d13021e010a00dc0151aaa33d46ae84f70a1235742c78bae802f00546aa800b1ab233d400082ed002e142c00d8c93001a355c25b8dcd005e103c06f80231aba00ec28284f703d6348c2b9856514fa3082011c01b1926005c000850b001a355c6e682ed096e00bc06f80231a4607b46a982f30602013c6a840238036324c00b80010a1600346ab8dcd004601e40bc8d130162002c6ac80151aaa0ffc67a80030366044c3bb826d08f6040a006c50d01ee1464073800d1ab9006e00a8069008e005c28582ed1aaa07c400080451aae12dc6e6802f01be006c0c184d10fd21562022c00301620bb40058d5909563df42e7814d1ac21934008401b801635640f591490089005e0588cf5002a3554024800b1ab2000c00d8d13002e324c023804d006a355a026c52300c5011e6aa81f119ea000c6ae818d09ee142449840178036344c0058cf5008e044469181eb002e06bc7bb8062808f006c68980471aa201346a782fb009f16b46b0404d8036344c0238d5105da00546aa800b1ab233d400180890b5a35841808d5303de1f7c6ab804d01f635748988cd5053212046af90fb1f2a4e22026ccf5036206ec9b88cd4808f000417982ef05ea354c6a78d6101123bb200dc0bb05da002c6ac80151aaa0ffc67a80490956075c0418003021e4b0400d87010ee6011c64980d519aa01340278d50809b0134109800b1ab20a2c69f82171a9e0b7c82382c308f6187c22f404f80020bd42298d60808f37cc36c817c802f021c00082ed01be12e46b0830105f606b46a94015808e00546ae804f1a46021c00b81eb00ae4f1464940578016356425581d719ea000c0008059007a03ac03686d30db21d943b882950e3e0bb40fe80df097212dc6b08d5708024b5c98f85750ca6118a00bc105002d013e00a8d5d0016356467a800302221594148851719261c4476d870302f2344c88492c11aae142c8934015808e075c001858f002a07f40728017802e335200ac71b0dc2005400bc493099d00560f8853719ea075c023858f009e324c76d818719aa26cc0e2808703d6005c14980151abd005e67a8f81008e34fc00b910302c63542027c03d028639cc775404799ea06c40dd84fd19a900ee67a8d5d09ee07c40058d590006344c0c3810f1c4200ec66a404189263c5a01dc4811e49007e67a81bb0025002e0058cd5003e34d467a81bb002612d4080400b803e34d40eb803b091e356c00f8d350b22002c0798003040100ee00f8d35009e356c0798cf50006075c2c8911100171c6402f80470e32000c01d8d550e3a1b5c9aa8c931cd6007c69a800b0b5603dc0738357001b0034689401f80ae335400f84b5091e3a9200fcd5b00ba011c001803b1aaa01bc64993550dba1e2436987650dae03bc02c805d00ae335400581f700ce344c0f9804103ce007c691807f03ba128c04580011cda0bb406f84bd1ac202ac32682f51a9e0bdc6a8847b208d019e005805d00ce000c01d8d5500de324c9aa86d30dfe4422033ccf5021a043c033406f80ae33540058001009a377a02ec03b1aaa002c001805f0da64d54649817f00b9017e285803b1aaa002c3b286ff0b56049c6ab405d80ae388466a4057801633d402b817f067e0254009405780ae))) (q (q (ReplayFast.packedGroup 6 0x360469486c71ac9016e077800105da0c5c33185cf04c21cc473a876f0e821f4418d8d7280b30d746b48d2d0e56360a028c2e1066100b60458362804b00b4123802d09c2150c8d4802506820a0c00ec01d013a068c8fc92b505d20c8a016c025068a0d0c1a0868f09c20144830803721de2654202863d0a6201540168f7708ae0b7c02b81c707ea136c14e4057868a0d046218dc0805b00941a1834500a2418401b90ef080a14c434789950c6e1fa401640559c4224a403c402d805a460c2f58f9680a300943478fe100a200941a2834306821a3c270912b00aa141c22b899505c218f202ac02506860d1401b84e100aa14dc28284050a5501560128343068a00dc1bd80512256415c1a0868f0a861aac02a837706ea0d9c8778995080a18dc31e82b505ba0fe40f88df91e4618241d586b50fda07e43d4898b0aee2bd42ca4055804a0d0c1a280370d561384224853480a300941a2834309c2021c01b8051188610142834051804a0d0c1a28341034e0d4c6e040258d5613847e08829210a168c028802502960e4419491831f9e388430e8180804b052c355828f07220f3c13d804b004a347c64f815d002d014684285af00a20ca4837860480a31aac27090610fde17c48c1404f87da0f72026c3870131006603b86b0802f005c4a0804d127a006401a83bd002a249a026c0171282187c1e183bd120e249c00c80351286166c0cb844d004f08bc013401992820f0c4838233003223d2024c009055d011e1c98306808b168c497404386a64552020d075058900fe0148034807701dc6fd403597da00fc5d880351656150c5588bef0d2e01045e78e1b12720e4c01d8b67060e0912020c54315620b8c01a8b2b0a862ac49b289fc807f00d45958bef002231a45f6869700ee1ac43f287c300762d9c0048ff706262fa201dc54310c500d61ae813117d900ce01c8ab4805b0e441378330805711b4332825118a5009e1948373223647347fb818f07aa0e4415b83f92306070c07c81e5004e084418382cd0056034c1268391060e063c8e68557175600fc0858013050e0e6a015c1592236198c164835f044a352c6be8d89034a0bcc3d28ca100ea0a1c01f8a070b8d009e0e18663004e034c26788ab06be368a013c0a121ea10ac30e8de1054d008e325860f2451006e7e480068033150c1e2890e802f150c48740158012065a009c3d500260a7c3ab401384a602848c1400da33e04f2005c4dd0d65000e34c87b70bb9000600c8cf50026324c01e80150006000403881268003005c6aa801500163564000800d08f611f478b8d5a801b006400180171eaa33d46aa8d5d09ee24c40098189027e4e440058d5909560ffc649803d001a34d420d875b0ec61dc436e845d04da3cf42b08d23222a335200cc0191ab6006c08040198016356400b8d550026324c00180188037005c6aa8013192600540058d59000612dc6ad8019a6aa034403186d30aea0d8200bc013192600540068d350006101400b850b224e113c6ad849f003235742c6802b041624da00cc015080a005c285844f2446003469a800b1ab2000c00d81751ae230141698d230ae6006200dc0150026324c28591271ab603bc6b0849f19ea00f40058d590106000c68981e10036354417a8e908037344c0f08013192603bc6b08059001a34d40058d590106006c36b81b707d6354a00dc013192603bc67a803d000601b200bccf50026324c01e80150006006c6ad80ef00c6008c00b80630036356c0058d59002a10140018d5d0b1a2e7c49b8e1101c1005e03180131926006c6ad80ef0016356400a8017088e35842568cf5007a000c23d80271aba01b436e87890b1a131a013c0131926356c0778cf5007a005400180239d9e049a00dc0011ba6005200bc0150002005c6ad801b1a26010466a8cf5021e004c64980031e7a1b4c37f936a803700546eb84b71abe159c2028cf50026324c01e800d1a6a002c6ac8083000600040f38ee105da12ac00d8d5303c6008c0b18d5101da3a42011cd531ac229ec35b85a101860614601401b802a12dc6af85670026003405c8d34802f357c67a8013192600f400a800d1a6a002c6ac8003094203bc03680630dba1e2400b8d1303ce148c016858d1ab9005e0018013192633d401e80ef00da1b4c37f936c802700540068d350016356400080231ab6004c6ae801700a2101403c81711a26143c031801b1f96038200dc017002635740068d350002014403c81711a26143c0318543001635640118d5b094233d4001858d02be2abc22087091f9615943c48795175e348c2638551025203a400d91de802f33d46aa8049001635641ff80231ab611f40098d5d09ee106c3b086fb001a34d4001802712622e640b884971a26043c00b8f0c804f1424009c023001a34d40058cf5000600040bf8eef1c4233545de84970a86004c48881b1037204a4691894503ca0cf413140239de200560068d35002a009c011808f02e23b6c8784023992633d401e8023001635646ab800326c5009e013800d1a6a06c40098cd51ab6005401980ef1c62324a019c00b1ab2008c6ab92d70ede1b740068d351ab6005467a8003000244a46498171006611f488c8d548067003469a800b1ab2008c6ab92d7004e06c40098cd50ece1dcc0e192ad1a45009e01180151aae003469a800b1ab233d400180271ab6) (ReplayFast.packedGroup 6 0x238c2a1885b11b6121c463919f078a207a004c7e500121f0c04080830c52150c41f83c310b5002600488390a860da2004c07f0042065c3f287990106002441b85a30026150c003801b104220b41de83c51f3e208c401800d1061004e0098831107e15dc41940138fca1df4009882b1f5620ca009c5a307be033c1879039001a0292004c3c30a861f943be808300fa0f1c1df880710822abc243884b22a2216c2bb8850800b0084009801f0fca1f0c0098fa90f3201fc041802f000a0094004936511a23e7c464801d1196235a012c7e500260e343e18fa9004201dc3be808300fa009401683bd00620074449888516ca1604243888703be2202018c3bd00421e643be807f010601f44418f9f110e2d94243854500622202016c7e50f86004c7d4838d004a008403b802d010601fc3cc884d1f3e21443be802100fa2abc2438545109600c67ef80a308da105c24d402d871a007442d884f001f15e455740058fca004c3e18fa9071a00e41c887e500261f0c7d4802f071a008403f800f002e001401b803100660b7c170803d005a034a01ec07f010634ac7ba8d18806701fc0408d251eea3452016c017000a123c248809b014200dc03d80330af61f6444c891d056a18d4233802d1c06051a01bc0210106020467b8cfb05be0b842bd80d3091e099a018c12f02ba00c40b98e21191900c67108c8e800b01fc03e8005199e3dd4665815d02b6320c66980ff26124b7a007c7e500261f0c7d4802f071a0d743f586cd015a003c05a80b700fa056401b8f750062332c09a87070e860ca418d8cd880630ca401b802100ee020c04082070356069c2788031009201143398d75007a358a024cfe90ad500c60d38031035613c4423802100ee020c04080491ace366c6ce82e10bbe4cb406986310add01260d381ab09e2211c7ba802100ee020401e8d6d1ade177c2f58f0f02ed00f601082e10af600f2022c021010219dc6b4864105c200f6069869b004900de03f808300fa02046958d25199e15ec01b40398012206201bcd3305be3fa469386731a5900ce15c82b7004900be0108839002a208c1de838d1041004e2a187e5005e00dc01987e5005e0ef401e803900120f0c41c88d700121df4041807d090e15dc461801311a100e61de80388083467c4408fab16c900f601e80398072223a01ec00911cd00de3e1802101021efc7da83a9115d00be2a18853077a223400488dd11c60084041808122ca00ea012c87d111d0086476802111b215dc46940218a862164010803711ca009440d88d911da02649b288770d4623a40d088ed00fe020c03e80810c8a00bc3fd88c50792028c40583b90af6334201bc54310b2009440d807b006e11c40d083c3107a0aec1da8fc50a26014c4aa40378a86008442c402f810601f4040877b090d00961e2854310b100861de8890803f00841e382c9032e150c00f83c3155e0efc012806b0af22a5a012c5791311007e2a18197078e0b2400f806b23e5007e2a1801e8043150c0cb82c9004213ec0238391009100860cb82c900d60c7200fc2c9072d007600e81cb0146000401081c9003a071c102801f0d4e072c0518e1109c2141c000804b262a11240a7835a804300741fa81c6803f00740e383f5003a072c0518001039200bc00e8e11038e00041fb83f50f3e00740e580a3038e0fd427085070782011400082e10c7a07241f8401d89c2141c00e8405084e1fa420b85030002007c7089237241e0d6a00fc035002204c460181191156055c5fa401d89c2141c7088001003e0ca400e84350492133c91b82eb000e01540e188ab002e18ec19d401d800200742708507085e019200fc3291fea138428191a91bc2028c00e8087003e00dc0cf811b233e028c00f9071041a0fd401082c7234a0374091402180020ad4414843c803b021c270819d003a46a40518ff5018e0fdc00f401d804200a400e4021833a021c2708021013a012c01b8243056e01341f682e480430ca40ce80870c0a0baa00ec4e10a0e10d4025801d23aa076200fce8b05d5000601e802500020e440174001803e091c13780010d5600840a58041079d0086010800120ba2b4a010c4e10002403401e892c803f38442708507003e008413783910545007e00f92fc80970e8c283401fa0c2008400090850bc613842258025003e2b4c02583330d560a5c1c1404b89c217c4175401f8d56052c1ca801f0715008601e8001004a1aac27080210fd242142d9822b044e0b941f983ed0185008601e8001004a1aac27090850042141a020c3e9071500f61c884e1007a10bc283403d800242142d2824920c2222c0a58fcf004a013c12485a706660b92000d0ef00020d141a1868f09c200f40208085006e1014194839107f23ca487040419f960d0c1a08001039a14dc01292b7045e09241a0833907560d0419c8077071e37144c8403d86860d0401283ac800300941a0834300020eb4877402f809618744584001800225841fb906e80030d040128e1107ee00043f480d90b920652000c3ef07ee00bc70883fb07ea07c41a0802509c206c410685070a061fa4934844900020e048b182e505ce102c1b7827b009607d2000c079060a133c29b826503620d141a1834106ba142c164812f06ee0004020845700ae0144528817b0c120164455889b01de05bc02d861d007a037c2e78f8f093e)) (q (ReplayFast.packedGroup 5 0x6c00983c31466487c00b80090a86001418e8015006a45440d0896b000d004e00b8543063a00240028015006a4ddc00f9151034211c4003826900260184021401f8036150c9278aae8037150c00b8009000a2aec09c83c3002a00fc51f40178a86001400485ed04820aec00a836d006900262a1801b002e002455a83c51371002600285430036005c1208009032e3fdc15480010fca1f0c05f801080370014004819700021f943d78543049a2aec5fe8139078641ac0138a3e802f0014004819700021f943e187af049a005c2cd908120d6105c117802100361d1c04c401b803600142a18009032e00043f287c3002e093434b87eb0d9a007a010c01b001200140cb80010fca1ebc12680170d2e1fac36687c30a860c743fe801f954e4bb4008401b801200140cb80010fca1ebc12680172102105c835859b0d2e1f0c2a183bd069e1f7426c801b063a1ff4283800c8037002400b80050786065c00087e30fee1f943e183411ff2006c0c78a3680370014004819700021f9400b87af049a009c8354017800a1a5c00481970a862ad41de83c316d628e49b28bd30b02018c00e8047176a386c00b40098a8600245ef8ab5077a0f145b589b917fa15e40318577205a2f4a004c543003600244df83c51575002601a80050a860e6400d8011048209346fd92850c8a1fac18c832b0d9a41bc1e49273098600841e28aaf001215dc00f8aac804300444d989b124ea26ac00fc59d08ca10b43ab401b800a150c1cc8019846600d2004c009155d00162a18ab9023e04cc5b78be30ac640b40024013868e0eea002c0630af2300a001c64b0c1616641ae80010006008c73e830d0fd60bc43dd86cd1cea438c91384a301ea0012000c00100ee37ec15586b48003006c00080771bf6004c00c801b0002168490385430639006603b80190d3237ec5fb401b80ee1ad46fd895e802700d400f8a3e800b0014824400d96ba0cdc5af4009a4b22ada002c0090042001400688df032e00ec475400d80120084002800d1bf623aa006c54310ae00844b68249107500260108005001200640988021000a0024358860f115e150c42280c1104d002601086970012150c42d400980421a5c34e887b077a008434c88af031e008434b8892800b004400287e50012003401081970fc61fdc3be874d00f6020c03e801310de2374471869d0052223415d802500360f2417e80a311aa121c45f401b8d7245dc00d402980fe02047d04025902a150c1e28852803719049a488ae8027150c42280090fca00343be808300fa0ef4009919f008200a446b84871185004e1e2880c801b00840cb87c30efa020c03e80810c52) (q (ReplayFast.packedGroup 2 0x62a005c7eb0d9a1f943cc878b000a18440078007002e002400983bd001a2d7c5b4800b00562d8a009c7eb0d9a0014308800f000e150c00d8697002e00245578aa915662404553857700562ab2007c007002e007403185430036003c00b8009000a0ef40098b65002a00fa009c017003a018c2bc801a800f) (ReplayFast.packedGroup 0 0x1c00280170032003c00d80090022150c0028197002a000c000800b26a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30546 : (runProg 6 (evenMask 217) (s30546,get4 s30546 0) p30546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h47 h64 h74 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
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
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s30546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4053,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z783 u32 32),Z5198,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5706 u36 36) u100 100) u120 120) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2662⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4379,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z5312 u124 124) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1931,(R Z6713 u74 74),Z1931,Z1931⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z366 71),(R Z4749 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5407 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z7135 u28 28) u74 74),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3424⟩,⟨⟨Z592,Z4938,Z592,Z592⟩,⟨Z1388,(R Z5544 u112 112),Z1388,Z1388⟩,⟨(R u47 Z2413 47),(R Z7734 u28 28),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4191,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z5230,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1738 u36 36),(R Z5766 u124 124),(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2735⟩,⟨⟨Z292,(R (R Z4478 u36 36) u100 100),Z292,Z292⟩,⟨(R u84 Z1019 84),(R Z5337 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1981 7),(R Z6847 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3030 57)⟩,⟨⟨Z450,(R Z4797 u124 124),Z450,Z450⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5443 u36 36) u100 100),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2223,(R Z7256 u28 28),Z2223,Z2223⟩,Z3475⟩,⟨⟨Z635,Z4973,Z635,Z635⟩,⟨(R u30 Z1449 30),(R (R Z5658 u36 36) u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u121 Z2535 121),(R Z7761 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4259,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,Z5258,Z895,Z895⟩,⟨(R Z1788 u36 36),(R (R Z5800 u112 112) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2825⟩,⟨⟨(R u7 Z316 7),Z4533,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1070,(R Z5366 u112 112),Z1070,Z1070⟩,⟨(R Z2024 u111 111),(R Z6897 u74 74),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3321⟩,⟨⟨Z525,(R (R (R Z4847 u36 36) u100 100) u124 124),Z525,Z525⟩,⟨(R u121 Z1274 121),Z5469,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2249,(R Z7502 u28 28),Z2249,Z2249⟩,Z3547⟩,⟨⟨(R u30 Z669 30),Z5003,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5674 u36 36) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2596,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4321 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),(R Z5289 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1895,(R (R Z5842 u112 112) u127 127),Z1895,Z1895⟩,Z2864⟩,⟨⟨Z334,(R Z4687 u124 124),Z334,Z334⟩,⟨Z1108,(R Z5387 u120 120),Z1108,Z1108⟩,⟨(R u121 Z2112 121),(R Z6996 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3373⟩,⟨⟨Z551,Z4878,Z551,Z551⟩,⟨(R Z1363 u28 28),(R (R Z5523 u36 36) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R Z7596 u28 28),Z2295,Z2295⟩,Z3637⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5027 u124 124),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1591,(R (R (R (R Z5690 u36 36) u100 100) u112 112) u120 120),Z1591,Z1591⟩,Z2642,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4065,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z795,Z5203,Z795,Z795⟩,⟨(R u65 Z1694 65),Z5713,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2666⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4392,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5320 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6754 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z370 71),Z4774,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z5414 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R Z7169 u74 74),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,Z3430⟩,⟨⟨(R Z596 u74 74),Z4943,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1392,Z5562,Z1392,Z1392⟩,⟨(R u47 Z2426 47),(R Z7740 u28 28),(R u47 Z2426 47),(R u47 Z2426 47)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4208 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5234 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,(R (R Z5773 u112 112) u127 127),Z1755,Z1755⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z296,(R (R Z4490 u36 36) u100 100),Z296,Z296⟩,⟨Z1023,(R (R Z5353 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z6885 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z459,Z4816,Z459,Z459⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R (R Z5447 u36 36) u100 100) u112 112),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2235,(R Z7355 u28 28),Z2235,Z2235⟩,Z3500⟩,⟨⟨Z647,(R Z4978 u127 127),Z647,Z647⟩,⟨Z1461,(R (R (R Z5662 u36 36) u100 100) u127 127),Z1461,Z1461⟩,⟨(R u121 Z2544 121),(R Z7768 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4269,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),(R Z5270 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1803,(R (R Z5816 u124 124) u127 127),Z1803,Z1803⟩,Z2829⟩,⟨⟨(R u71 Z320 71),Z4575,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5372 u127 127),Z1076,Z1076⟩,⟨(R Z2053 u36 36),Z6906,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3326⟩,⟨⟨Z532,(R Z4857 u124 124),Z532,Z532⟩,⟨(R u121 Z1280 121),(R Z5478 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R Z7529 u28 28),Z2258,Z2258⟩,Z3572⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5008,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1553,(R (R (R Z5678 u36 36) u100 100) u124 124),Z1553,Z1553⟩,(R Z2610 u122 122),Z3818⟩⟩,⟨⟨⟨Z141,Z4325,Z141,Z141⟩,⟨(R u84 Z947 84),(R Z5294 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,(R (R (R Z5852 u112 112) u124 124) u127 127),Z1902,Z1902⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u7 Z338 7),(R (R Z4723 u120 120) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5391,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),Z7036,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3382⟩,⟨⟨Z559,(R Z4892 u124 124),Z559,Z559⟩,⟨Z1372,(R (R Z5527 u36 36) u100 100),Z1372,Z1372⟩,⟨Z2339,(R Z7647 u28 28),Z2339,Z2339⟩,Z3645⟩,⟨⟨(R u71 Z739 71),Z5043,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5694 u36 36) u100 100),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,Z2646,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4079,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u112 112),Z5208,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u65 Z1701 65),(R Z5733 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2677⟩,⟨⟨Z269,(R Z4415 u124 124),Z269,Z269⟩,⟨(R u84 Z1011 84),(R (R Z5328 u36 36) u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1957,Z6788,Z1957,Z1957⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z392 1),Z4788,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R (R Z5419 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z7204,Z2198,Z2198⟩,Z3445⟩,⟨⟨Z620,Z4948,Z620,Z620⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5574 u120 120),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u47 Z2463 47),(R Z7750 u28 28),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4223,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R (R Z5250 u36 36) u100 100),Z873,Z873⟩,⟨(R Z1759 u100 100),(R (R Z5787 u120 120) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2758⟩,⟨⟨(R u7 Z305 7),(R (R Z4497 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,(R (R Z5357 u36 36) u100 100),Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z6889 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z499,(R (R Z4839 u36 36) u100 100),Z499,Z499⟩,⟨Z1235,(R (R (R Z5451 u36 36) u100 100) u120 120),Z1235,Z1235⟩,⟨Z2239,(R Z7360 u28 28),Z2239,Z2239⟩,Z3506⟩,⟨⟨Z652,(R (R Z4994 u36 36) u100 100),Z652,Z652⟩,⟨Z1487,(R (R Z5666 u36 36) u100 100),Z1487,Z1487⟩,(R u121 Z2551 121),Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4283,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R Z5276 u127 127),Z907,Z907⟩,⟨(R Z1814 u100 100),Z5823,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2836⟩,⟨⟨(R u71 Z326 71),Z4635,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 Z1081 30),Z5377,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6931,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3339⟩,⟨⟨Z541,(R Z4865 u120 120),Z541,Z541⟩,⟨(R u30 Z1305 30),(R Z5490 u112 112),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2267 u36 36),(R Z7578 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3609⟩,⟨⟨(R u7 Z707 7),(R Z5014 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1577 u32 32),(R (R Z5682 u36 36) u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,Z2619,Z3825⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4350,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z958,Z5298,Z958,Z958⟩,⟨Z1914,(R (R Z5862 u124 124) u127 127),Z1914,Z1914⟩,Z2885⟩,⟨⟨(R u7 Z342 7),Z4735,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5397 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z7077 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩,⟨⟨Z577,(R (R Z4925 u36 36) u100 100),Z577,Z577⟩,⟨Z1377,(R (R (R Z5531 u36 36) u100 100) u127 127),Z1377,Z1377⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7688 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3661⟩,⟨⟨Z758,(R Z5048 u120 120),Z758,Z758⟩,⟨(R u96 Z1649 96),(R (R Z5698 u36 36) u100 100),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2652,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4107,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5221 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z5756,Z1729,Z1729⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨Z288,(R (R Z4471 u36 36) u100 100),Z288,Z288⟩,⟨(R u84 Z1015 84),(R Z5333 u112 112),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6841 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),Z4793,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z5426,Z1182,Z1182⟩,⟨(R u47 Z2207 47),(R Z7251 u28 28),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3469⟩,⟨⟨Z628,(R (R Z4954 u36 36) u100 100),Z628,Z628⟩,⟨(R u96 Z1432 96),(R (R Z5653 u36 36) u100 100),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u57 Z2509 57),(R Z7755 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735⟩⟩,⟨⟨⟨Z35,Z4239,Z35,Z35⟩,⟨(R Z888 u20 20),(R (R Z5254 u36 36) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1763,(R Z5793 u120 120),Z1763,Z1763⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4506 u36 36) u100 100) u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1056,(R (R (R Z5361 u36 36) u100 100) u124 124),Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R Z6893 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z518,(R (R Z4843 u36 36) u100 100),Z518,Z518⟩,⟨(R u121 Z1265 121),Z5455,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,(R Z7449 u28 28),Z2243,Z2243⟩,Z3522⟩,⟨⟨Z657,(R (R Z4998 u36 36) u100 100),Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5670 u36 36) u100 100) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2581 u54 54) u58 58),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4307 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R Z5283 u124 124),Z935,Z935⟩,⟨Z1871,(R (R Z5836 u120 120) u127 127),Z1871,Z1871⟩,Z2849⟩,⟨⟨(R u71 Z330 71),(R (R Z4667 u112 112) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,(R Z5381 u127 127),Z1088,Z1088⟩,⟨Z2083,(R Z6982 u28 28),Z2083,Z2083⟩,Z3355⟩,⟨⟨Z546,(R Z4869 u112 112),Z546,Z546⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z5505 u127 127),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z7591 u28 28),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3613⟩,⟨⟨(R u7 Z716 7),(R Z5018 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1582 96),(R (R (R Z5686 u36 36) u100 100) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2632,Z3830⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4365 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z999 84),(R Z5305 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1923,(R (R Z5868 u124 124) u127 127),Z1923,Z1923⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4745,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R (R Z5401 u112 112) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7118 u28 28) u74 74),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3415⟩,⟨⟨Z581,Z4932,Z581,Z581⟩,⟨Z1384,Z5538,Z1384,Z1384⟩,⟨(R u47 Z2407 47),(R Z7693 u28 28),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3670⟩,⟨⟨Z776,Z5193,Z776,Z776⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5702 u36 36) u100 100) u120 120),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,Z2658,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4055,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z784 u32 32),Z5200,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1674 1),(R (R (R (R Z5707 u36 36) u100 100) u124 124) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2663⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4383,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1004 84),Z5313,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1937,(R Z6721 u28 28),Z1937,Z1937⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z367 71),(R Z4750 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R Z5409 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R Z7136 u28 28) u74 74),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,Z3425⟩,⟨⟨(R Z593 u74 74),(R (R Z4940 u36 36) u100 100),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1389,Z5547,Z1389,Z1389⟩,⟨(R u47 Z2422 47),(R Z7736 u28 28),(R u47 Z2422 47),(R u47 Z2422 47)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4199,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z5231,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,(R Z5767 u127 127),Z1743,Z1743⟩,Z2738⟩,⟨⟨Z293,(R (R Z4479 u36 36) u100 100),Z293,Z293⟩,⟨(R u84 Z1020 84),(R Z5338 u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1984 7),Z6880,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z452,(R Z4798 u127 127),Z452,Z452⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5444 u36 36) u100 100),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2224,(R Z7322 u28 28),Z2224,Z2224⟩,Z3489⟩,⟨⟨Z638,Z4975,Z638,Z638⟩,⟨(R u30 Z1450 30),(R (R Z5659 u36 36) u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 Z2538 121),(R Z7762 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4266 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z5260,Z897,Z897⟩,⟨(R Z1789 u36 36),(R Z5806 u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2826⟩,⟨⟨(R u7 Z317 7),Z4539,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1072,Z5367,Z1072,Z1072⟩,⟨Z2030,(R Z6899 u74 74),Z2030,Z2030⟩,Z3322⟩,⟨⟨Z526,(R (R (R Z4848 u36 36) u100 100) u127 127),Z526,Z526⟩,⟨(R u121 Z1276 121),(R Z5470 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2252,(R Z7522 u28 28),Z2252,Z2252⟩,Z3550⟩,⟨⟨Z680,(R Z5005 u112 112),Z680,Z680⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5675 u36 36) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2602,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4322 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z5290 u124 124),Z943,Z943⟩,⟨Z1897,(R (R Z5846 u112 112) u127 127),Z1897,Z1897⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u7 Z335 7),(R Z4691 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),(R Z5388 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6997 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3375⟩,⟨⟨Z553,(R Z4882 u127 127),Z553,Z553⟩,⟨(R Z1364 u28 28),(R (R Z5524 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u47 Z2306 47),(R Z7633 u28 28),(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3641⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5031,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R Z1605 u127 127),(R (R (R (R Z5691 u36 36) u100 100) u112 112) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2643,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4074 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z796 96),(R Z5205 u120 120),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u65 Z1695 65),(R Z5714 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2667⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4396 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),Z5323,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6759,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨Z386,(R Z4782 u124 124),Z386,Z386⟩,⟨(R u71 Z1167 71),(R (R Z5415 u120 120) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R Z7178 u28 28),Z2189,Z2189⟩,Z3437⟩,⟨⟨Z597,(R Z4945 u112 112),Z597,Z597⟩,⟨Z1393,(R Z5563 u120 120),Z1393,Z1393⟩,⟨(R u47 Z2427 47),(R Z7742 u28 28),(R u47 Z2427 47),(R u47 Z2427 47)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4211,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z5247 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,(R Z5778 u127 127),Z1756,Z1756⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z297,(R (R Z4492 u36 36) u100 100),Z297,Z297⟩,⟨Z1032,(R (R Z5354 u36 36) u100 100),Z1032,Z1032⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z6886 u74 74),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,(R u121 Z3060 121)⟩,⟨⟨Z461,Z4817,Z461,Z461⟩,⟨(R u84 Z1220 84),(R (R Z5448 u36 36) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2236 u111 111),(R Z7356 u28 28),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3501⟩,⟨⟨Z649,(R (R Z4991 u36 36) u100 100),Z649,Z649⟩,⟨(R Z1473 u61 61),(R (R Z5663 u36 36) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2547 121),Z7793,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4271,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z5272,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1805,(R Z5818 u112 112),Z1805,Z1805⟩,Z2830⟩,⟨⟨(R u71 Z321 71),Z4607,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5373,Z1077,Z1077⟩,⟨Z2054,(R Z6907 u28 28),Z2054,Z2054⟩,Z3328⟩,⟨⟨Z535,Z4862,Z535,Z535⟩,⟨Z1282,Z5484,Z1282,Z1282⟩,⟨Z2261,(R Z7530 u28 28),Z2261,Z2261⟩,Z3579⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z5009 u120 120),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1566,(R (R (R Z5679 u36 36) u100 100) u127 127),Z1566,Z1566⟩,(R (R Z2611 u118 118) u122 122),Z3822⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4334,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),(R (R Z5295 u112 112) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1903,(R Z5856 u127 127),Z1903,Z1903⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z4727 u120 120) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5393,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),(R (R Z7043 u28 28) u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3384⟩,⟨⟨Z561,(R (R Z4903 u124 124) u127 127),Z561,Z561⟩,⟨Z1373,(R (R Z5528 u36 36) u100 100),Z1373,Z1373⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z7648 u28 28),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3647⟩,⟨⟨(R u71 Z742 71),(R Z5044 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1640 96),(R (R (R Z5695 u36 36) u100 100) u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2647,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4097,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R Z5210 u36 36) u100 100),Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z5746 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨Z270,(R Z4419 u127 127),Z270,Z270⟩,⟨(R u84 Z1012 84),Z5329,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1963,(R Z6808 u28 28),Z1963,Z1963⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4789,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5420,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u47 Z2200 47),(R Z7217 u28 28),(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3446⟩,⟨⟨Z621,(R Z4949 u120 120),Z621,Z621⟩,⟨(R u96 Z1426 96),(R Z5578 u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2472,(R Z7752 u28 28),Z2472,Z2472⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4227 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R (R (R Z5251 u36 36) u100 100) u112 112),Z882,Z882⟩,⟨(R Z1760 u100 100),(R (R Z5788 u124 124) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2761⟩,⟨⟨(R u7 Z306 7),(R (R Z4499 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1049,(R (R Z5358 u36 36) u100 100),Z1049,Z1049⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z6890 u74 74),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z503,(R (R Z4840 u36 36) u100 100),Z503,Z503⟩,⟨(R u57 Z1239 57),(R (R (R Z5452 u36 36) u100 100) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2240 u111 111),(R Z7361 u28 28),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3517⟩,⟨⟨Z653,(R (R (R Z4995 u36 36) u100 100) u112 112),Z653,Z653⟩,⟨Z1490,(R (R Z5667 u36 36) u100 100),Z1490,Z1490⟩,Z2556,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4291,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z5277,Z909,Z909⟩,⟨(R Z1815 u100 100),(R Z5827 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2838⟩,⟨⟨(R u71 Z327 71),(R Z4643 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z5378,Z1082,Z1082⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6936 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3351⟩,⟨⟨Z543,(R Z4866 u124 124),Z543,Z543⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5491 u112 112) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2268 u36 36),(R Z7588 u28 28),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3610⟩,⟨⟨(R u7 Z710 7),Z5015,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1579,(R (R Z5683 u36 36) u100 100),Z1579,Z1579⟩,Z2620,Z3827⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4353,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z969,(R Z5300 u120 120),Z969,Z969⟩,⟨Z1919,(R Z5864 u124 124),Z1919,Z1919⟩,Z2888⟩,⟨⟨(R u7 Z343 7),Z4737,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z5398 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z7084 u74 74),Z2136,Z2136⟩,Z3390⟩,⟨⟨Z578,Z4926,Z578,Z578⟩,⟨Z1378,Z5532,Z1378,Z1378⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7690 u28 28),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3663⟩,⟨⟨Z769,(R Z5050 u127 127),Z769,Z769⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z5699 u36 36) u100 100) u120 120),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,Z2655,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4115 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z5223 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u36 36),(R Z5758 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u84 Z2696 84)⟩,⟨⟨Z289,(R (R Z4474 u36 36) u100 100),Z289,Z289⟩,⟨(R u84 Z1016 84),Z5334,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6843 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z430 65),Z4794,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5427,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2209,(R Z7252 u28 28),Z2209,Z2209⟩,Z3470⟩,⟨⟨Z629,(R (R Z4967 u36 36) u100 100),Z629,Z629⟩,⟨(R u84 Z1434 84),(R (R Z5654 u36 36) u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2512 57),(R Z7757 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4243 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R (R (R Z5255 u36 36) u100 100) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1764 u100 100),(R Z5794 u124 124),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4508 u36 36) u100 100) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1058,(R (R (R Z5362 u36 36) u100 100) u127 127),Z1058,Z1058⟩,⟨(R u71 Z2016 71),(R Z6894 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3317⟩,⟨⟨Z519,(R (R Z4844 u36 36) u100 100),Z519,Z519⟩,⟨(R u121 Z1268 121),Z5460,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,(R Z7451 u28 28),Z2245,Z2245⟩,Z3524⟩,⟨⟨Z663,(R (R (R Z4999 u36 36) u100 100) u120 120),Z663,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5671 u36 36) u100 100) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2582 u54 54) u58 58),Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4311 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),(R Z5284 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1879,(R (R Z5837 u124 124) u127 127),Z1879,Z1879⟩,Z2850⟩,⟨⟨(R u71 Z331 71),(R (R Z4671 u112 112) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1090 30),Z5382,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2086 57),(R Z6992 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357⟩,⟨⟨Z547,Z4871,Z547,Z547⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z5507 u120 120) u127 127),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7592 u28 28),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3632⟩,⟨⟨(R u7 Z719 7),(R Z5019 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1584 96),(R (R (R Z5687 u36 36) u100 100) u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2634,Z3833⟩⟩,⟨⟨⟨Z194,(R Z4367 u127 127),Z194,Z194⟩,⟨(R u84 Z1000 84),(R Z5309 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1924,(R (R Z5869 u120 120) u124 124),Z1924,Z1924⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4746,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R (R Z5402 u112 112) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7131 u28 28) u74 74),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3417⟩,⟨⟨Z582,(R Z4934 u120 120),Z582,Z582⟩,⟨Z1385,(R Z5539 u120 120),Z1385,Z1385⟩,⟨(R u47 Z2408 47),(R Z7695 u28 28),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3671⟩,⟨⟨(R Z779 u32 32),Z5194,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1659,(R (R (R Z5703 u36 36) u100 100) u124 124),Z1659,Z1659⟩,Z2659,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z787 96),(R Z5201 u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1689 65),(R Z5710 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2664⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4387,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1005 84),(R (R Z5315 u36 36) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6738 u28 28) u74 74),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z368 71),Z4768,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5410 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z7158 u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,Z3427⟩,⟨⟨(R Z594 u74 74),Z4941,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1390,(R Z5548 u120 120),Z1390,Z1390⟩,⟨(R u47 Z2423 47),(R Z7737 u28 28),(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4206 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z5232 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R Z5769 u112 112),Z1744,Z1744⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z294,(R (R (R Z4485 u36 36) u100 100) u112 112),Z294,Z294⟩,⟨(R u84 Z1021 84),(R Z5339 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u47 (R u7 Z1986 7) 47),Z6883,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,(R u57 Z3032 57)⟩,⟨⟨Z453,(R (R Z4801 u36 36) u100 100),Z453,Z453⟩,⟨(R u96 Z1210 96),(R (R Z5445 u36 36) u100 100),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2225,(R Z7333 u28 28),Z2225,Z2225⟩,Z3491⟩,⟨⟨Z644,(R Z4976 u120 120),Z644,Z644⟩,⟨(R u30 Z1455 30),(R (R (R Z5660 u36 36) u100 100) u120 120),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u121 Z2541 121),(R Z7764 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4267 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z5268,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1790 u36 36),(R Z5810 u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2827⟩,⟨⟨(R u71 Z318 71),(R Z4547 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1073,Z5368,Z1073,Z1073⟩,⟨Z2044,(R Z6900 u74 74),Z2044,Z2044⟩,Z3323⟩,⟨⟨Z529,Z4849,Z529,Z529⟩,⟨(R u121 Z1277 121),(R Z5472 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R Z7526 u28 28),Z2254,Z2254⟩,Z3551⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5006,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5676 u36 36) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2607 u118 118) u122 122),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4323 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z944 84),(R Z5291 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1899,(R (R Z5847 u112 112) u120 120),Z1899,Z1899⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u7 Z336 7),(R Z4715 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5389 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z6999 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3376⟩,⟨⟨Z555,(R (R Z4886 u112 112) u120 120),Z555,Z555⟩,⟨Z1369,(R (R (R Z5525 u36 36) u100 100) u112 112),Z1369,Z1369⟩,⟨(R u47 Z2310 47),(R Z7645 u28 28),(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3642⟩,⟨⟨(R u71 Z733 71),(R Z5036 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1637 96),(R (R (R (R Z5692 u36 36) u100 100) u112 112) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2644,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4075 u36 36) u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 Z798 96),(R Z5206 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1698 65),Z5728,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2668⟩,⟨⟨Z247,Z4399,Z247,Z247⟩,⟨(R u84 Z1009 84),(R Z5324 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1951,(R Z6769 u28 28),Z1951,Z1951⟩,(R u121 Z2961 121)⟩,⟨⟨Z387,Z4785,Z387,Z387⟩,⟨(R u71 Z1169 71),(R (R Z5416 u120 120) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u47 Z2194 47),(R Z7192 u28 28),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3441⟩,⟨⟨(R Z598 u74 74),Z4946,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R u96 Z1421 96),(R Z5566 u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u47 Z2459 47),(R Z7743 u28 28),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4215,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R (R Z5248 u36 36) u100 100),Z859,Z859⟩,⟨Z1757,(R Z5782 u127 127),Z1757,Z1757⟩,(R Z2745 u61 61)⟩,⟨⟨(R u7 Z302 7),(R (R Z4494 u36 36) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1038,(R (R Z5355 u36 36) u100 100),Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R Z6887 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z462,(R Z4823 u120 120),Z462,Z462⟩,⟨(R u96 Z1222 96),(R (R Z5449 u36 36) u100 100),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2237 u111 111),(R Z7357 u28 28),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3503⟩,⟨⟨Z650,(R (R Z4992 u36 36) u100 100),Z650,Z650⟩,⟨Z1484,(R (R Z5664 u36 36) u100 100),Z1484,Z1484⟩,⟨(R u121 Z2548 121),Z7845,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4275,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),(R Z5274 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1808,(R (R Z5820 u112 112) u120 120),Z1808,Z1808⟩,Z2832⟩,⟨⟨(R u71 Z322 71),(R Z4619 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1078 30),(R Z5375 u112 112),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2055 u36 36),Z6920,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3335⟩,⟨⟨Z538,Z4863,Z538,Z538⟩,⟨Z1288,(R Z5485 u120 120),Z1288,Z1288⟩,⟨(R Z2264 u36 36),Z7563,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3591⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z5011 u127 127),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1571,(R (R (R Z5680 u36 36) u100 100) u112 112),Z1571,Z1571⟩,(R (R Z2612 u118 118) u122 122),Z3823⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4337,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z950 84),(R (R Z5296 u112 112) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1905,(R Z5858 u124 124),Z1905,Z1905⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z340 7),(R (R Z4731 u124 124) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R Z5394 u120 120),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R Z7048 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3385⟩,⟨⟨Z564,Z4921,Z564,Z564⟩,⟨Z1375,(R (R (R Z5529 u36 36) u100 100) u120 120),Z1375,Z1375⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z7650 u28 28),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3649⟩,⟨⟨(R u71 Z745 71),(R Z5045 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5696 u36 36) u100 100) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,Z2649,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4099,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z5214,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5753,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2690 u20 20) u36 36)⟩,⟨⟨Z271,(R Z4420 u127 127),Z271,Z271⟩,⟨(R u84 Z1013 84),Z5330,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6819 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3018⟩,⟨⟨(R u65 Z424 65),Z4790,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5421,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,(R Z7228 u28 28),Z2204,Z2204⟩,Z3447⟩,⟨⟨Z625,(R Z4950 u124 124),Z625,Z625⟩,⟨(R u84 Z1428 84),(R Z5581 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7753 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4230,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R (R Z5252 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1761 u100 100),Z5790,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2764⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4502 u36 36) u100 100) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1053,(R (R Z5359 u36 36) u100 100),Z1053,Z1053⟩,⟨(R u71 Z2007 71),(R (R Z6891 u28 28) u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z514,(R (R Z4841 u36 36) u100 100),Z514,Z514⟩,⟨(R u57 Z1244 57),(R (R (R Z5453 u36 36) u100 100) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2241 u111 111),(R Z7413 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3519⟩,⟨⟨Z654,(R (R Z4996 u36 36) u100 100),Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5668 u36 36) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2560,Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4299,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,Z5279,Z915,Z915⟩,⟨(R Z1816 u100 100),(R Z5829 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2843⟩,⟨⟨(R u71 Z328 71),(R Z4651 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1084 30),(R Z5379 u120 120),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6961 u28 28),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3352⟩,⟨⟨Z544,(R Z4867 u127 127),Z544,Z544⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5493 u112 112) u127 127),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2272,(R Z7589 u28 28),Z2272,Z2272⟩,Z3611⟩,⟨⟨(R u7 Z713 7),Z5016,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1580 96),(R (R (R Z5684 u36 36) u100 100) u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2623,Z3828⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4355,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),(R Z5301 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1920,(R (R Z5866 u120 120) u124 124),Z1920,Z1920⟩,Z2897⟩,⟨⟨(R u7 Z344 7),(R (R Z4739 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5399 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R (R Z7097 u28 28) u74 74),Z2145,Z2145⟩,Z3412⟩,⟨⟨Z579,Z4927,Z579,Z579⟩,⟨Z1379,Z5534,Z1379,Z1379⟩,⟨(R u47 Z2402 47),(R Z7691 u28 28),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3665⟩,⟨⟨Z771,(R Z5053 u127 127),Z771,Z771⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5700 u36 36) u100 100) u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,Z2656,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4117 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z5224,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u36 36),(R Z5760 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨⟨Z290,(R (R Z4476 u36 36) u100 100),Z290,Z290⟩,⟨(R u84 Z1017 84),Z5335,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6844 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),Z4795,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),(R Z5428 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2217,(R Z7253 u28 28),Z2217,Z2217⟩,Z3471⟩,⟨⟨Z631,Z4968,Z631,Z631⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R Z5655 u36 36) u100 100),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u57 Z2518 57),(R Z7758 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4247 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R (R (R Z5256 u36 36) u100 100) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,(R Z5797 u112 112),Z1765,Z1765⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4510 u36 36) u100 100) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1064,Z5363,Z1064,Z1064⟩,⟨(R u71 Z2019 71),(R Z6895 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3318⟩,⟨⟨Z522,(R (R Z4845 u36 36) u100 100),Z522,Z522⟩,⟨(R u121 Z1270 121),(R Z5463 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2246,(R Z7452 u28 28),Z2246,Z2246⟩,Z3545⟩,⟨⟨(R u30 Z664 30),(R (R (R Z5000 u36 36) u100 100) u124 124),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5672 u36 36) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R (R Z2585 u54 54) u58 58),Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4313,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),(R Z5285 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R Z5838 u112 112),Z1893,Z1893⟩,Z2851⟩,⟨⟨(R u71 Z332 71),Z4679,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,Z5384,Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z6993 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359⟩,⟨⟨Z548,(R Z4875 u127 127),Z548,Z548⟩,⟨Z1341,(R (R Z5521 u36 36) u100 100),Z1341,Z1341⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z7593 u28 28),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3633⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z5020 u127 127),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u96 Z1585 96),(R (R (R Z5688 u36 36) u100 100) u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2635,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4374 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5310 u120 120) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1925,(R (R Z5871 u124 124) u127 127),Z1925,Z1925⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z364 71),Z4747,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5403,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7132 u28 28) u74 74),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3420⟩,⟨⟨Z589,(R Z4935 u124 124),Z589,Z589⟩,⟨Z1386,(R Z5541 u127 127),Z1386,Z1386⟩,⟨(R u47 Z2409 47),(R Z7696 u28 28),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3672⟩,⟨⟨Z780,(R (R Z5196 u36 36) u100 100),Z780,Z780⟩,⟨(R u1 Z1663 1),(R (R (R Z5704 u36 36) u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2660,(R (R Z3927 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4059,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z790 96),Z5202,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1692 65),Z5712,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2665⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4391,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1006 84),Z5316,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6743 u74 74),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z4772 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R Z5411 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R Z7163 u74 74),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,Z3428⟩,⟨⟨(R Z595 u74 74),Z4942,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1391,(R Z5559 u112 112),Z1391,Z1391⟩,⟨(R u47 Z2425 47),(R Z7739 u28 28),(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4207 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z5233 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,(R (R Z5771 u112 112) u120 120),Z1746,Z1746⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z295,(R (R (R Z4486 u36 36) u100 100) u112 112),Z295,Z295⟩,⟨(R u84 Z1022 84),(R (R Z5352 u36 36) u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1987 7),(R Z6884 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3058 121)⟩,⟨⟨Z456,(R (R Z4814 u36 36) u100 100),Z456,Z456⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z5446 u36 36) u100 100),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2230,(R Z7343 u28 28),Z2230,Z2230⟩,Z3498⟩,⟨⟨Z646,(R Z4977 u124 124),Z646,Z646⟩,⟨Z1458,(R (R (R Z5661 u36 36) u100 100) u124 124),Z1458,Z1458⟩,⟨(R u121 Z2542 121),(R Z7765 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4268 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z5269,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1791,(R (R Z5815 u120 120) u127 127),Z1791,Z1791⟩,Z2828⟩,⟨⟨(R u71 Z319 71),(R Z4551 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1075,(R Z5370 u120 120),Z1075,Z1075⟩,⟨(R Z2052 u36 36),Z6903,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3324⟩,⟨⟨Z531,(R Z4852 u112 112),Z531,Z531⟩,⟨(R u121 Z1279 121),(R Z5474 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z7527 u28 28),Z2255,Z2255⟩,Z3564⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5007,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5677 u36 36) u100 100) u120 120),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R Z2608 u118 118) u122 122),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4324 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R Z5292 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1900,(R (R (R Z5851 u112 112) u120 120) u127 127),Z1900,Z1900⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z337 7),(R Z4719 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5390 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z7000 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380⟩,⟨⟨Z557,(R (R Z4888 u112 112) u127 127),Z557,Z557⟩,⟨Z1370,(R (R Z5526 u36 36) u100 100),Z1370,Z1370⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7646 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3644⟩,⟨⟨(R u71 Z736 71),(R (R Z5040 u112 112) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1638 96),(R (R Z5693 u36 36) u100 100),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2645,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4077,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z801 96),(R Z5207 u127 127),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u65 Z1700 65),(R Z5729 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2671⟩,⟨⟨Z268,Z4407,Z268,Z268⟩,⟨(R u84 Z1010 84),(R Z5326 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1954,(R Z6783 u28 28),Z1954,Z1954⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4787 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R (R Z5417 u124 124) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u47 Z2196 47),Z7197,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3443⟩,⟨⟨Z599,Z4947,Z599,Z599⟩,⟨(R u84 Z1422 84),(R (R Z5569 u112 112) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u47 Z2461 47),(R Z7744 u28 28),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4221,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5249 u36 36) u100 100),Z864,Z864⟩,⟨Z1758,(R Z5785 u127 127),Z1758,Z1758⟩,Z2757⟩,⟨⟨(R u7 Z304 7),(R (R Z4495 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,(R (R (R Z5356 u36 36) u100 100) u112 112),Z1044,Z1044⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z6888 u74 74),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z493,(R (R Z4838 u36 36) u100 100),Z493,Z493⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z5450 u36 36) u100 100),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R Z2238 u111 111),(R Z7358 u28 28),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3505⟩,⟨⟨Z651,(R (R Z4993 u36 36) u100 100),Z651,Z651⟩,⟨Z1485,(R (R (R Z5665 u36 36) u100 100) u112 112),Z1485,Z1485⟩,⟨(R u121 Z2550 121),Z7851,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4279,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),(R Z5275 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1813 u100 100),(R (R Z5821 u112 112) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2834⟩,⟨⟨(R u71 Z325 71),Z4634,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,Z5376,Z1079,Z1079⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6922 u28 28),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3337⟩,⟨⟨Z540,Z4864,Z540,Z540⟩,⟨(R u30 Z1293 30),(R Z5487 u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2266 u36 36),(R Z7568 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3606⟩,⟨⟨Z705,Z5012,Z705,Z705⟩,⟨(R Z1574 u32 32),(R (R Z5681 u36 36) u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2613,Z3824⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4347,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R (R Z5297 u112 112) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1911,(R (R Z5861 u120 120) u127 127),Z1911,Z1911⟩,Z2884⟩,⟨⟨(R u7 Z341 7),Z4734,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5396 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R (R Z7072 u28 28) u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩,⟨⟨(R Z569 u28 28),Z4923,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1376,(R (R (R Z5530 u36 36) u100 100) u124 124),Z1376,Z1376⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z7651 u28 28),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3651⟩,⟨⟨(R u71 Z748 71),(R Z5046 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z5697 u36 36) u100 100) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,Z2651,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4105,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z5219 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5754 u112 112),Z1712,Z1712⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨Z287,(R (R Z4469 u36 36) u100 100),Z287,Z287⟩,⟨(R u84 Z1014 84),Z5331,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1973 u118 118),(R Z6839 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z427 65),Z4791,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1177,(R Z5424 u112 112),Z1177,Z1177⟩,⟨(R u47 Z2206 47),(R Z7238 u28 28),(R u47 Z2206 47),(R u47 Z2206 47)⟩,Z3449⟩,⟨⟨Z626,(R Z4951 u127 127),Z626,Z626⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5585 u120 120) u127 127),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2507,(R Z7754 u28 28),Z2507,Z2507⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4231,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R (R Z5253 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1762 u100 100),Z5791,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4504 u36 36) u100 100) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,(R (R (R Z5360 u36 36) u100 100) u120 120),Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R Z6892 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u47 Z3231 47)⟩,⟨⟨Z515,(R (R (R Z4842 u36 36) u100 100) u112 112),Z515,Z515⟩,⟨(R u57 Z1248 57),Z5454,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z7444 u28 28),Z2242,Z2242⟩,Z3521⟩,⟨⟨(R u30 Z655 30),(R (R Z4997 u36 36) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5669 u36 36) u100 100) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2576,Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4303 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z5281,Z917,Z917⟩,⟨Z1817,(R Z5831 u127 127),Z1817,Z1817⟩,Z2848⟩,⟨⟨(R u71 Z329 71),(R Z4659 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1087 30),(R Z5380 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6972 u28 28),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3353⟩,⟨⟨Z545,Z4868,Z545,Z545⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z5502 u127 127),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z7590 u28 28),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3612⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z5017,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u96 Z1581 96),(R (R (R Z5685 u36 36) u100 100) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2630,Z3829⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4363 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z998 84),(R Z5302 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1922,(R (R Z5867 u120 120) u127 127),Z1922,Z1922⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4740,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R (R Z5400 u112 112) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R (R Z7108 u28 28) u74 74),Z2151,Z2151⟩,Z3413⟩,⟨⟨Z580,Z4931,Z580,Z580⟩,⟨Z1381,Z5537,Z1381,Z1381⟩,⟨(R u47 Z2404 47),(R Z7692 u28 28),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3666⟩,⟨⟨Z773,(R (R Z5055 u120 120) u127 127),Z773,Z773⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5701 u36 36) u100 100) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,Z2657,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4119 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z5228 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1736 u36 36),(R Z5761 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2719⟩,⟨⟨Z291,(R (R Z4477 u36 36) u100 100),Z291,Z291⟩,⟨(R u84 Z1018 84),Z5336,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1977,(R Z6846 u28 28),Z1977,Z1977⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z436 u74 74),(R Z4796 u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1206 u32 32),(R Z5430 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2219,(R Z7255 u28 28),Z2219,Z2219⟩,Z3472⟩,⟨⟨Z632,(R Z4972 u112 112),Z632,Z632⟩,⟨Z1447,(R (R (R Z5656 u36 36) u100 100) u112 112),Z1447,Z1447⟩,⟨(R u57 Z2525 57),(R Z7759 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4251 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R (R (R Z5257 u36 36) u100 100) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1787 u36 36),(R (R Z5799 u112 112) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z315 7),Z4531,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1067,Z5365,Z1067,Z1067⟩,⟨(R u71 Z2022 71),(R Z6896 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3320⟩,⟨⟨Z523,(R (R (R Z4846 u36 36) u100 100) u120 120),Z523,Z523⟩,⟨(R u121 Z1271 121),(R Z5466 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R Z7491 u28 28),Z2248,Z2248⟩,Z3546⟩,⟨⟨(R u30 Z666 30),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5673 u36 36) u100 100) u112 112),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R (R Z2586 u54 54) u58 58),Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4315,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u20 20),Z5286,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,(R (R Z5840 u112 112) u120 120),Z1894,Z1894⟩,Z2863⟩,⟨⟨(R u71 Z333 71),(R Z4683 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1105,Z5386,Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z6995 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3372⟩,⟨⟨Z550,(R Z4876 u112 112),Z550,Z550⟩,⟨Z1358,(R (R Z5522 u36 36) u100 100),Z1358,Z1358⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z7595 u28 28),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3635⟩,⟨⟨(R u7 Z722 7),(R Z5022 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,(R (R (R Z5689 u36 36) u100 100) u112 112),Z1590,Z1590⟩,Z2640,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4376 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5311 u120 120) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1928,(R (R (R Z5872 u120 120) u124 124) u127 127),Z1928,Z1928⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z365 71),(R Z4748 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5405 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7133 u28 28) u74 74),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3422⟩,⟨⟨Z590,(R Z4936 u127 127),Z590,Z590⟩,⟨Z1387,Z5542,Z1387,Z1387⟩,⟨(R u47 Z2411 47),Z7729,(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3689⟩,⟨⟨(R Z782 u32 32),Z5197,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5705 u36 36) u100 100) u120 120) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2661,(R (R Z4002 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30546 ok30546)
